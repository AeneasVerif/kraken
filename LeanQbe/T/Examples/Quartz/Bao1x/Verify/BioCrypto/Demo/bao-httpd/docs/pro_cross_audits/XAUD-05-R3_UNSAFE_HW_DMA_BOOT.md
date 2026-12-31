# XAUD-05-R3: Wave 3 Final Convergence Audit of ALL `unsafe` Rust — Part 1 (HW / DMA / Boot / USB / BIO / Telemetry / Sv32)

**Auditor:** XAUD-05-R3 (Rust Soundness & Embedded Hardware Security Auditor)
**Mode:** Strictly Read-Only Final Convergence Audit (post-Wave 2 fixes)
**Scope (6 Crates + 3 Linker Scripts):**
1. `crates/bao1x-boot-rt/src/` + `link/{bao1x.x, bao1x_sram.x}`
2. `crates/bao1x-usb-hs/src/`
3. `crates/bao1x-usb-ncm/src/`
4. `crates/bao1x-bio-loader/src/`
5. `crates/bao1x-telemetry/src/`
6. `crates/bao1x-sv32-vault/src/` + `link/bao1x_sv32_vault.x`

---

## Final Convergence Verdict

> **STATUS: CONVERGED (0 CRITICAL / 0 HIGH / 0 MEDIUM / 0 LOW)**
>
> All **4/4** Wave 2 findings (`XAUD-05-R2-01` through `XAUD-05-R2-04`) are **VERIFIED FIXED** with dedicated regression tests, all **14/14** Wave 1 findings (`XAUD-05-01` through `XAUD-05-14`) remain intact with zero regressions, all 6 Part-1 crates pass both host unit/integration tests and `riscv32imac-unknown-none-elf --all-features` cross-checks cleanly, and an exhaustive re-sweep of every `unsafe` block, inline `asm!` / `global_asm!`, MMIO/DMA boundary, and silicon anti-brick invariant uncovered **0 remaining CRITICAL, HIGH, MEDIUM, or LOW findings**.

| Severity | Wave 1 (`XAUD-05`) | Wave 2 (`XAUD-05-R2`) | Wave 3 Remaining (`XAUD-05-R3`) | Status |
|---|---:|---:|---:|---|
| **CRITICAL** | 2 (2/2 fixed) | 0 | **0** | **CONVERGED** |
| **HIGH** | 4 (4/4 fixed) | 0 | **0** | **CONVERGED** |
| **MEDIUM** | 5 (5/5 fixed) | 1 (1/1 fixed) | **0** | **CONVERGED** |
| **LOW** | 3 (3/3 fixed) | 3 (3/3 fixed) | **0** | **CONVERGED** |
| **INFO** | 0 | 0 | **1** (non-security symmetry note) | Informational only |

---

## Section 1: Wave 2 Fix Verification Matrix (`XAUD-05-R2-01` .. `XAUD-05-R2-04`)

| ID | Wave 2 Severity | Verification Status | Exact Code Evidence Verified |
|---|---|---|---|
| `XAUD-05-R2-01` | **MEDIUM** | **VERIFIED FIXED** | `crates/bao1x-usb-ncm/src/ncm.rs`: `EpRingState::advance_enq` (`291-295`) guards `self.base_addr == 0 \|\| self.trb_count < 2` with `debug_assert!` + early return; all 5 `ep0_*` methods (`ep0_set_address:736`, `ep0_send:757`, `ep0_ack_no_data:805`, `ep0_receive_bounded:825`, `ep0_stall:864`) guard `!self.initialized \|\| !self.ep_rings[0].enabled`; `ep_enable:891`, `ep_disable:959`, `ep_halt:988`, `ep_unhalt:1010`, `submit_intr_in:1044`, `submit_bulk_out:1082`, `submit_bulk_in:1118`, `pop_event:1227`, `commit_erdp_and_check_more:1395`, `finish_event_drain:1419`, and `hw_ep_regs:1425` all enforce `self.initialized`; `teardown_for_reboot` (`691-697`) resets `self.ep_rings = [EpRingState::empty(); PEI_COUNT]`, `rx_dma_owned`, `tx_dma_owned`, `initialized`, and `irq_enabled`. Covered by new regression test `corigine_hw_backend_pre_bringup_and_post_teardown_guard` (`ncm.rs:2602-2654`). |
| `XAUD-05-R2-02` | **LOW** | **VERIFIED FIXED** | `crates/bao1x-sv32-vault/src/trap.rs:290-296`: `csrc mstatus, {mprv}` in `silicon_soft_reboot_boot1()` now uses `options(nostack, preserves_flags)` (removed `nomem`), preventing compiler reordering of subsequent physical MMIO accesses across the `MPRV` translation-mode transition. |
| `XAUD-05-R2-03` | **LOW** | **VERIFIED FIXED** | `crates/bao1x-telemetry/src/adc.rs:124-140, 222-263`: `HardwareAdcBus` adds `_not_sync: PhantomData<*const ()>` (`!Sync`) with sound `unsafe impl Send for HardwareAdcBus {}`, tracks `saddr_configured: Cell<bool>` and `size_configured: Cell<bool>`, blocks `ADC_RX_CFG` with `RX_CFG_EN` unless both valid `ADC_RX_SADDR == self.dma_buf_phys` and `ADC_RX_SIZE <= 4` were written, resets both flags on `RX_CFG_EN \| RX_CFG_CLR`, and on `riscv32` performs a defense-in-depth hardware readback check of `ADC_RX_SADDR` and `ADC_RX_SIZE` before writing `ADC_RX_CFG` (`adc.rs:236-245`). Covered by new unit test `hardware_adc_bus_is_not_sync_and_enforces_dma_arm_sequence` (`adc.rs:392-444`). |
| `XAUD-05-R2-04` | **LOW** | **VERIFIED FIXED** | `crates/bao1x-sv32-vault/src/rram.rs:363-432` replaces the two 4 KiB `scratch_a`/`scratch_b` buffers in `nv_load_cert` / `nv_store_cert` with `validate_cert_slot_streaming` (`CERT_STREAM_CHUNK = 256` bytes), eliminating 8 KiB of concurrent M-mode stack usage. `crates/bao1x-sv32-vault/src/ecall.rs:731-826` splits `dispatch_sign_acme_jws` (2 KiB), `dispatch_nv_store_cert` (4 KiB), and `dispatch_nv_load` (4 KiB) into `#[inline(never)]` helpers so their buffers never coexist on the 16 KiB `SRAM_M` stack even in unoptimized debug builds (peak stack `< 5 KiB`). |

---

## Section 2: Exhaustive Crate-by-Crate `unsafe` Re-Sweep (All 6 Crates)

Every `unsafe` block, `asm!`, `global_asm!`, `StaticSlot`/`StaticBuf`, MMIO accessor, and DMA helper across all 6 crates was re-audited:

1. **`bao1x-boot-rt`**:
   - `start.rs`: Instruction-#1 WDT arming (`0x4004_1000`, `25 s` reload `0x4131_4CF0`, `fence iorw, iorw`) executes before touching RAM/stack/`gp`; `la gp, __global_pointer$` guarded by `.option norelax`; `.bss`/`.data` init + `fence iorw, iorw` + `fence.i` + `.word 0x500F`; `_trap_entry` uses dedicated `_trap_stack_top`, never feeds WDT, calls `soft_reboot_to_boot1()`.
   - `static_slot.rs`: `StaticSlot<T>` and `StaticBuf<T>` use atomic `AtomicBool::swap(true, Ordering::AcqRel)` (native RV32IMAC `A` extension), `unsafe impl<T: Send> Sync`, `&'static self` receivers handing out `&'static mut T` at most once. Sound.
   - `lib.rs`, `wdt.rs`, `se0.rs`, `sram_trim.rs`, `timer.rs`, `clocks.rs`, `duart.rs`: All safe host MMIO wrappers are `#[cfg(target_arch = "riscv32")]`-gated; `heap_region()` uses `addr_of_mut!(_sheap)` + `with_exposed_provenance_mut`; `ICLKGR_UDC_BIT = 1 << 4` (`0x10`) verified. Zero `wfi` instructions; zero `RRC` reads.

2. **`bao1x-usb-hs`**:
   - `udc.rs`, `trb.rs`, `regs.rs`, `se0.rs`: All TRB/EventTrb/EpContext/ErstEntry/doorbell/buffer operations use volatile raw-pointer access (`addr_of!` / `addr_of_mut!`, `dma_write_bytes` / `dma_read_bytes`) bracketed by `dma_fence()` (`compiler_fence(SeqCst)` + `fence iorw, iorw`). Checked specifically for the `XAUD-05-R2-01` pattern: all `ep0_*` methods on `CorigineUdc` are private and only reachable after `init_ep0()` / `self.initialized == true`; `arm_rx_pipeline()` / `pump_tx()` check `self.is_configured() && self.ep_rings[pei].enabled`. No NULL-deref or integer underflow UB exists. (See informational symmetry note `XAUD-05-R3-I1` below.)

3. **`bao1x-usb-ncm`**:
   - `ncm.rs`, `trb.rs`, `regs.rs`, `se0.rs`: `XAUD-05-R2-01` completely closed across all `UdcBackend` methods and `teardown_for_reboot()`. `rx_dma_owned` / `tx_dma_owned` prevent aliasing borrows of DMA-armed IFRAM1 slots; `rx_slot_read` uses volatile `dma_read_bytes`; every mutating MMIO/IFRAM operation requires `&mut self` (so `CorigineHwBackend` has no `&self` data race).

4. **`bao1x-bio-loader`**:
   - `regs.rs`, `mailbox.rs`, `scheduler.rs`, `filter.rs`: `MmioBioBus` is non-`Copy`/non-`Clone`, enforces `BLEP-002` (`FORBIDDEN_FILTER_DISABLE_MASK == 0` on `SFR_CONFIG`) and `BLEP-003` (panics on read of any write-only DMA filter SFR), and requires `&mut self` for all writes. `IframMailboxHandle` holds `*mut IframMailbox` (`!Send`, `!Sync`), uses exclusively `addr_of!`/`addr_of_mut!` + volatile loads/stores + `io_fence()` (`fence iorw, iorw`), and validates DMA ranges against `DmaFilterShadow` with checked multiplication.

5. **`bao1x-telemetry`**:
   - `bus.rs`, `adc.rs`, `regs.rs`: `HardwareBus` is strictly read-only, enforcing both `!is_mmio_forbidden(addr)` and `is_mmio_whitelisted(addr)` and a verified VexRiscv CSR whitelist. `HardwareAdcBus` (`XAUD-05-R2-03` fixed) is `!Sync + Send`, validates IFRAM0/IFRAM1 word bounds on construction, restricts `HW_UDMA_CTRL_CG` RMW to `UDMA_CG_ADC_BIT`, and enforces both SW-tracked and HW-readback `ADC_RX_SADDR` / `ADC_RX_SIZE <= 4` before `RX_CFG_EN`.

6. **`bao1x-sv32-vault`**:
   - `sv32.rs`, `audit.rs`, `bao1x_sv32_vault.x`: Compact 32 KiB (8-table) layout; `BIO_BDMA` unconditionally rejected in S-mode; `pt_sram` mapped `MAP_RO` in `mprv_root` and unmapped in `app_root`; `validate_s_mode_buffer` strictly confined to S-mode RAM (`s_main_stack`, `s_trap_stack`, `s_data`), verified page-by-page with `PA == VA`.
   - `trap.rs`: `_m_vault_trap_entry` atomically clears `MPRV`, routes nested M-mode traps (`MPP == 3`) to `_m_vault_nested_m_trap` (`sp = _m_vault_stack_top - 256`, preserving live `TrapFrame`) -> `silicon_soft_reboot_boot1()`; reloads `gp = __global_pointer$` under `.option norelax`; `with_mprv_satp` saves/clears `MIE` via `csrrci` and restores via `MprvRestoreGuard`; `silicon_wdt_feed` and `silicon_soft_reboot_boot1` are `pub unsafe fn` with proper `fence iorw, iorw` and no `nomem` on `MPRV` transitions (`XAUD-05-R2-02` fixed).
   - `rram.rs`, `ecall.rs`, `sha256.rs`: `Bao1xRram` never reads `RRC_CR` (`0x4000_0000`), enforces `[0x603B_0000, 0x603D_9000)` + 32 B alignment, derives `commit_commands` pointers from a single `scratch.as_mut_ptr()`, flushes with `fence iorw, iorw` + `fence.i` + `.word 0x500F`; `SiliconSModeMemory` adds SRAM range check; `zeroize_bytes` uses `#[inline(never)]` + `write_volatile` + `compiler_fence(SeqCst)` (matching BoringSSL `OPENSSL_cleanse` in `crypto/mem.cc`); streaming cert validation + `#[inline(never)]` ecall handlers fix `XAUD-05-R2-04`.

---

## Section 3: Informational Observations (Non-Blocking)

### [INFO] `XAUD-05-R3-I1`: Minor Lifecycle Guard Symmetry in `bao1x-usb-hs::CorigineUdc`

- **Location:** `crates/bao1x-usb-hs/src/udc.rs:587-610, 808-902`
- **Observation:** Unlike `bao1x-usb-ncm::CorigineHwBackend` (where `ep0_*` were public trait methods), `CorigineUdc`'s `ep0_*` methods are private and cannot trigger NULL-pointer dereference or underflow. For symmetry with `CorigineHwBackend`, `CorigineUdc::ep_enable` / `ep_disable` could also check `self.initialized`, and `teardown_for_reboot` could reset `self.ep_rings = [EpRingState::empty(); PEI_COUNT]` (zero soundness or UB impact as `ring_addr` and `epcx_ptr` are always within validated IFRAM1).

---

## Section 4: Verification Commands & Test Results

All verification commands were executed read-only (`--offline --locked`):

| Crate | Host `cargo test --offline --locked` | `cargo check --target riscv32imac-unknown-none-elf --all-features` |
|---|---|---|
| `bao1x-boot-rt` (`--lib`) | **11 passed, 0 failed** | **PASS (0 warnings)** |
| `bao1x-usb-hs` | **10 passed, 0 failed** | **PASS (0 warnings)** |
| `bao1x-usb-ncm` | **17 passed, 0 failed** (incl. `XAUD-05-R2-01` regression test) | **PASS (0 warnings)** |
| `bao1x-bio-loader` | **11 passed, 0 failed** | **PASS (0 warnings)** |
| `bao1x-telemetry` | **9 passed, 0 failed** (incl. `XAUD-05-R2-03` `!Sync` + DMA guard test) | **PASS (0 warnings)** |
| `bao1x-sv32-vault` | **5 passed, 0 failed** (security audit integration suite) | **PASS (0 warnings)** |

---

## Section 5: Baochip-1x Silicon Anti-Brick & Soundness Final Sign-Off

- **ZERO `WFI` instructions** across all 6 crates (`xous-core#843`): **PASS**
- **ZERO reads of `RRC_CR` (`0x4000_0000`)** across all 6 crates: **PASS**
- **`BLEP-002` (`SFR_CONFIG[7:6] == 0`) & `BIO_BDMA` M-mode-only confinement**: **PASS**
- **`BLEP-003` write-only BIO SFR read block**: **PASS**
- **Instruction-#1 WDT (`0x4004_1000`) & clean `PC13` SE0 + `RCURST0 = 0x55AA` recovery**: **PASS**
- **RRAM write window `[0x603B_0000, 0x603D_9000)` consistent across linker scripts and Rust**: **PASS**
- **Sv32 `<= 32 KiB` tables, `W^X`, `pt_sram` RO in `mprv_root`, M-mode stack `< 5 KiB / 16 KiB`**: **PASS**
- **All USB/BIO/ADC DMA barriers (`fence iorw, iorw`), ownership guards, and `!Sync` safety**: **PASS**

**Final Determination: Part-1 `unsafe` Rust has reached CONVERGED (0 CRITICAL / 0 HIGH / 0 MEDIUM / 0 LOW).**
