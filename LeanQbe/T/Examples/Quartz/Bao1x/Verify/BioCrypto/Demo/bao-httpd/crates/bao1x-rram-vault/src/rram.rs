//! Anti-brick Baochip-1x ReRAM driver (`RramRegion`).
//!
//! # Hardware Ground Truth (`baochip-1x` / `dabao-sdk` / `BLEP-004`)
//! - Total embedded ReRAM: 4 MiB at `0x6000_0000..0x6040_0000` (256-bit = 32 B atomic write unit).
//! - No erase is required before overwrite. Endurance is conservatively engineered at `<= 10,000`
//!   writes per 32-byte word.
//! - **HARD FORBIDDEN ZONES (NEVER WRITE)**:
//!   - `0x6000_0000..0x6002_0000` (`boot0`, 128 KiB immutable RoT)
//!   - `0x6002_0000..0x6006_0000` (`boot1`, 256 KiB USB/UF2/REPL — overwriting permanently bricks!)
//!   - `0x603D_A000..0x603D_C000` (One-Way Counters — monotonic, irreversible!)
//!   - `0x603D_C000..0x603E_0000` (Access Control Bank — single-write ACLs!)
//!   - `0x603E_0000..0x603F_0000` (Crypto Data Slots — `COREUSER` sealed by `boot1`)
//!   - `0x603F_0000..0x6040_0000` (Crypto Key Slots — **DEPRECATED / BROKEN IN SILICON A0 & A1**)
//!   - `0x6040_0000..0x6040_0400` (IFR — factory trim & security fuses)
//! - **RRC MMIO TRAPS**:
//!   - `RRC_CR` (`0x4000_0000`): **WRITE-ONLY IN PRACTICE — NEVER READ `RRC_CR`!** Reading `RRC_CR`
//!     has empirically bricked Dabao silicon. Always write full constants `0xFC00` or `0xFC02`.
//!   - `RRC_AR` (`0x4000_00F0`): Self-destruct register — wipes all 4 MiB including `boot0`/`boot1`.
//!     Never referenced or mapped.
//! - **I-Cache Commit Atomicity**:
//!   The RRC commits its 32 B write buffer to the *last RRAM address touched*. Therefore, both the
//!   8×32-bit staging writes and the command sequence (`0xFC02`, `0x5200`, `0x9528`, 64× `nop`,
//!   `0xFC00`) run inside a `#[inline(never)]` 2-pass I-cache-prewarmed loop with `mstatus.MIE = 0`
//!   so zero RRAM instruction fetches occur during Pass 2.

use alloc::vec;
use alloc::vec::Vec;
use acme_min::FlashStorage;
use bao_traits::NvError;
use subtle::ConstantTimeEq;
use zeroize::{Zeroize, Zeroizing};

/// Physical base address of Baochip-1x 4 MiB ReRAM array.
pub const RRAM_BASE: u32 = 0x6000_0000;
/// Total ReRAM array size (4 MiB).
pub const RRAM_TOTAL_SIZE: usize = 0x0040_0000;
/// Hardware atomic write unit (256-bit word = 32 bytes).
pub const RRAM_WORD_SIZE: usize = 32;

/// Forbidden bootloader region (`boot0` 128 KiB + `boot1` 256 KiB).
pub const RRAM_BOOT0_START: u32 = 0x6000_0000;
pub const RRAM_BOOT1_START: u32 = 0x6002_0000;
pub const RRAM_BOOT_END: u32 = 0x6006_0000;

/// Absolute hardware lower bound for ANY writable RRAM region (`boot1` ends at `0x6006_0000`).
pub const HARD_MIN_WRITE_ADDR: u32 = 0x6006_0000;
/// Default safe user-data vault lower bound (leaves `0x6006_0000..0x603B_0000` for firmware/assets).
pub const USER_DATA_MIN_ADDR: u32 = 0x603B_0000;
/// Default safe user-data vault upper bound (strictly below the 4 KiB M-mode Sv32 Key-Vault page).
pub const USER_DATA_MAX_ADDR: u32 = 0x603D_9000;

/// Dedicated 4 KiB M-mode Sv32 Key-Vault page (`dabao-sdk/src/mmu/bao_keyvault.h` compatible).
pub const KEYVAULT_BASE_ADDR: u32 = 0x603D_9000;
pub const KEYVAULT_END_ADDR: u32 = 0x603D_A000;
pub const KEYVAULT_SIZE: usize = 0x1000;

/// Absolute hardware upper bound for ANY writable RRAM region.
/// Everything at or above `0x603D_A000` is irreversible security/OWC/ACL/slot/IFR space!
pub const HARD_MAX_WRITE_ADDR: u32 = 0x603D_A000;

/// Hardware security / forbidden regions at or above `HARD_MAX_WRITE_ADDR`.
pub const RRAM_OWC_START: u32 = 0x603D_A000;
pub const RRAM_ACL_START: u32 = 0x603D_C000;
pub const RRAM_DATA_SLOTS_START: u32 = 0x603E_0000;
/// DEPRECATED Crypto Key Slots (broken in silicon on both A0 and A1 per `BLEP-004`). DO NOT USE.
pub const RRAM_DEPRECATED_KEY_SLOTS_START: u32 = 0x603F_0000;
pub const RRAM_DEPRECATED_KEY_SLOTS_END: u32 = 0x6040_0000;
pub const RRAM_IFR_START: u32 = 0x6040_0000;
pub const RRAM_IFR_END: u32 = 0x6040_0400;

/// RRC Control Register physical address.
/// **CRITICAL**: WRITE-ONLY! NEVER READ THIS REGISTER!
pub const RRC_CR_ADDR: u32 = 0x4000_0000;
/// RRC MMIO alias range (4 KiB aliases across `0x4000_0000..0x4001_0000`, incl. `0x4000_00F0`).
pub const RRC_MMIO_END: u32 = 0x4001_0000;

/// RRC security enable bits `[15:10]` — MUST be set on every write to `RRC_CR`.
pub const RRC_CR_SECURITY: u32 = 0xFC00;
/// Normal data write/read mode + security bits (`0xFC00`).
pub const RRC_CR_NORMAL: u32 = RRC_CR_SECURITY | 0x0;
/// Command write mode + security bits (`0xFC02`).
pub const RRC_CR_WRITE_CMD: u32 = RRC_CR_SECURITY | 0x2;
/// RRC Buffer1 -> Buffer2 load command word.
pub const RRC_LOAD_BUFFER: u32 = 0x5200;
/// RRC Buffer2 -> ReRAM array commit command word.
pub const RRC_WRITE_BUFFER: u32 = 0x9528;

/// Number of retries after an initial readback verification mismatch (1 initial + 2 retries = 3).
pub const RRAM_WRITE_RETRIES: usize = 2;

/// Typed anti-brick and hardware error codes for ReRAM access.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RramError {
    /// Target touches `boot0` (`0x6000_0000..0x6002_0000`) or `boot1` (`0x6002_0000..0x6006_0000`).
    BootloaderForbidden,
    /// Target touches OWCs (`0x603D_A000..`), ACLs (`0x603D_C000..`), Data Slots (`0x603E_0000..`),
    /// or IFR (`0x6040_0000..`).
    SecurityRegionForbidden,
    /// Target touches deprecated / broken Crypto Key Slots (`0x603F_0000..0x6040_0000`, `BLEP-004`).
    DeprecatedKeySlotForbidden,
    /// Target touches the privileged M-mode Sv32 Key-Vault page (`0x603D_9000..0x603D_A000`)
    /// through a non-KeyVault user data API.
    KeyVaultForbidden,
    /// Target touches RRC MMIO (`0x4000_0000..0x4001_0000`).
    ControlRegisterForbidden,
    /// Address + length overflowed `u32` or lies outside RRAM array bounds.
    AddressOutOfRange,
    /// Access exceeds the configured partition `[BASE, BASE + LEN)`.
    OutOfPartitionBounds,
    /// Word operation address was not 32-byte aligned.
    Unaligned,
    /// Readback verification failed after all retries.
    VerifyFailed,
    /// Underlying hardware or simulator fault (e.g., power-loss injection or non-riscv32 HW call).
    HardwareFault,
}

impl From<RramError> for NvError {
    fn from(err: RramError) -> Self {
        match err {
            RramError::OutOfPartitionBounds | RramError::AddressOutOfRange => {
                NvError::BufferTooSmall
            }
            _ => NvError::WriteFailed,
        }
    }
}

/// Validate that `[addr, addr + len)` lies strictly inside the vault-writable RRAM range
/// `0x603B_0000..0x603D_A000` (never `boot0`, `boot1`, executing XIP firmware `.text`/`.rodata`
/// in `0x6006_0000..0x603B_0000`, OWCs, ACLs, Data Slots, deprecated Key Slots `0x603F_0000`,
/// IFR, or RRC MMIO).
pub const fn validate_hardware_write_range(addr: u32, len: usize) -> Result<(), RramError> {
    if len > RRAM_TOTAL_SIZE {
        return Err(RramError::AddressOutOfRange);
    }
    let end = match addr.checked_add(len as u32) {
        Some(e) => e,
        None => return Err(RramError::AddressOutOfRange),
    };
    if addr >= RRC_CR_ADDR && addr < RRC_MMIO_END {
        return Err(RramError::ControlRegisterForbidden);
    }
    if addr >= RRAM_BOOT0_START && addr < HARD_MIN_WRITE_ADDR {
        return Err(RramError::BootloaderForbidden);
    }
    if (addr >= RRAM_DEPRECATED_KEY_SLOTS_START || end > RRAM_DEPRECATED_KEY_SLOTS_START)
        && addr < RRAM_DEPRECATED_KEY_SLOTS_END
    {
        return Err(RramError::DeprecatedKeySlotForbidden);
    }
    if addr >= HARD_MAX_WRITE_ADDR || end > HARD_MAX_WRITE_ADDR {
        if addr < RRAM_IFR_END {
            return Err(RramError::SecurityRegionForbidden);
        }
        return Err(RramError::AddressOutOfRange);
    }
    if addr < HARD_MIN_WRITE_ADDR {
        return Err(RramError::AddressOutOfRange);
    }
    // MED-1: Protect executing XIP firmware (.text/.rodata in 0x6006_0000..0x603B_0000).
    // All vault/Key-Vault writes are strictly confined to USER_DATA_MIN_ADDR..HARD_MAX_WRITE_ADDR.
    if addr < USER_DATA_MIN_ADDR {
        return Err(RramError::OutOfPartitionBounds);
    }
    Ok(())
}

/// Validate that `[addr, addr + len)` lies strictly inside the general user-data partition
/// `0x603B_0000..0x603D_9000` (protects firmware code AND the M-mode Sv32 Key-Vault page
/// `0x603D_9000..0x603D_A000` in addition to all hardware bricking zones).
pub const fn validate_user_data_range(addr: u32, len: usize) -> Result<(), RramError> {
    if let Err(e) = validate_hardware_write_range(addr, len) {
        return Err(e);
    }
    let end = match addr.checked_add(len as u32) {
        Some(e) => e,
        None => return Err(RramError::AddressOutOfRange),
    };
    // LOW-04: Reject zero-length probes at `KEYVAULT_BASE_ADDR` (`0x603D_9000`) as well as
    // non-empty ranges overlapping `KEYVAULT_BASE_ADDR..KEYVAULT_END_ADDR`.
    if (addr >= KEYVAULT_BASE_ADDR || end > USER_DATA_MAX_ADDR) && addr < KEYVAULT_END_ADDR {
        return Err(RramError::KeyVaultForbidden);
    }
    if addr < USER_DATA_MIN_ADDR || addr >= USER_DATA_MAX_ADDR || end > USER_DATA_MAX_ADDR {
        return Err(RramError::OutOfPartitionBounds);
    }
    Ok(())
}

/// Flush VexRiscv D-cache (custom Baochip VexRiscv opcode `.word 0x500F` + 4× `nop`) strictly
/// BEFORE I-cache (`fence.i` + 4× `nop`) per `MED-3`.
///
/// Required after every RRAM write before readback verification so stale D-cache lines are
/// invalidated.
#[inline(always)]
pub fn cache_flush() {
    #[cfg(target_arch = "riscv32")]
    unsafe {
        // `MED-3`: Flush D-cache (`.word 0x500F`) strictly BEFORE `fence.i` I-cache invalidation.
        core::arch::asm!(
            "fence iorw, iorw",
            ".word 0x500F",
            "nop",
            "nop",
            "nop",
            "nop",
            "fence.i",
            "nop",
            "nop",
            "nop",
            "nop",
            options(nostack, preserves_flags),
        );
    }
    #[cfg(not(target_arch = "riscv32"))]
    {
        core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
    }
}

/// Low-level 32-byte-word RRAM backend trait.
///
/// Implemented by [`HardwareRram`] on Baochip-1x (`riscv32`) and by [`SimRram`] for host unit
/// tests and wear/fault simulation.
pub trait RramBackend {
    /// Whether bounded partition wrappers (`RramRegion`, `CheckedUserRram`) may expose `&Self` via
    /// `.backend()`. Defaults to `true` for simulator/mock test backends and is overridden to
    /// `false` on [`HardwareRram`] (`RVAULT-44-H1`) so hardware partition handles can never escape
    /// their compile-time bounds to read `KEYVAULT_BASE_ADDR` (`0x603D_9000`).
    #[doc(hidden)]
    const ALLOW_RAW_BACKEND_REF: bool = true;

    /// Read bytes starting at absolute physical address `addr`.
    fn read_raw(&self, addr: u32, out: &mut [u8]) -> Result<(), RramError>;

    /// Stage and commit one 32-byte-aligned word at absolute physical address `page_addr`.
    fn write_word32_raw(&mut self, page_addr: u32, data: &[u8; RRAM_WORD_SIZE])
        -> Result<(), RramError>;

    /// Flush caches before reading back fresh RRAM contents.
    fn flush_cache(&self) {
        cache_flush();
    }
}

/// Bare-metal Baochip-1x ReRAM hardware backend.
///
/// Executes the exact I-cache-prewarmed 32-byte atomic write sequence with IRQs disabled and
/// **zero reads of `RRC_CR`**.
///
/// This type is intentionally opaque (private field), non-`Copy`, non-`Clone`, and non-`Default`
/// so safe code cannot forge aliased hardware handles or perform unchecked writes outside
/// bounded user-data/Key-Vault partitions.
///
/// ```compile_fail
/// use bao1x_rram_vault::HardwareRram;
/// // Forbidden: cannot construct `HardwareRram` via unit/struct literal.
/// let _hw = HardwareRram;
/// ```
///
/// ```compile_fail
/// use bao1x_rram_vault::HardwareRram;
/// // Forbidden: `HardwareRram::new()` is `unsafe`.
/// let _hw = HardwareRram::new();
/// ```
///
/// ```compile_fail
/// use bao1x_rram_vault::HardwareRram;
/// // Forbidden: `HardwareRram` is intentionally not `Copy`.
/// fn assert_copy<T: Copy>() {}
/// assert_copy::<HardwareRram>();
/// ```
///
/// ```compile_fail
/// use bao1x_rram_vault::HardwareRram;
/// // Forbidden: `HardwareRram` is intentionally not `Default`.
/// let _hw: HardwareRram = Default::default();
/// ```
#[derive(Debug)]
pub struct HardwareRram {
    _private: (),
}

impl HardwareRram {
    /// Construct a handle to the bare-metal Baochip-1x ReRAM hardware controller (`RRC`).
    ///
    /// # Safety
    /// - **M-mode only**: Caller MUST execute in RISC-V M-mode (this driver executes privileged
    ///   `csrrc`/`csrs mstatus` on `MIE | MPRV` (`0x20008`) and writes `RRC_CR` at `0x4000_0000`).
    /// - **Exclusive RRAM write access**: Caller MUST guarantee exclusive ownership / serialization
    ///   of the RRC controller (`0x4000_0000`) so no concurrent or re-entrant writers overlap.
    /// - **Bounded partition discipline**: Callers MUST confine all writes via bounded
    ///   [`RramRegion`] partitions strictly within `0x603B_0000..0x603D_A000` (e.g.,
    ///   [`RramRegion::new_user_data`] for `0x603B_0000..0x603D_9000` or
    ///   [`RramRegion::new_keyvault`] for `0x603D_9000..0x603D_A000`), never mutating executing
    ///   XIP `.text`/`.rodata` (`0x6006_0000..0x603B_0000`) or memory backing live `&'static`
    ///   references.
    pub const unsafe fn new() -> Self {
        Self { _private: () }
    }

    /// `mstatus` bitmask for `MIE` (bit 3) | `MPRV` (bit 17) = `0x20008`.
    #[cfg(target_arch = "riscv32")]
    const MSTATUS_MIE_MPRV_MASK: u32 = (1 << 3) | (1 << 17);

    /// Atomically clear `mstatus.MIE | MPRV` (`0x20008`) so physical RRAM/RRC accesses cannot
    /// be preempted by IRQs or translated through an active S-mode Sv32 page table.
    #[cfg(target_arch = "riscv32")]
    #[inline(always)]
    unsafe fn enter_mmode_phys_critical() -> u32 {
        let prev_mstatus: u32;
        unsafe {
            core::arch::asm!(
                "csrrc {prev}, mstatus, {mask}",
                prev = out(reg) prev_mstatus,
                mask = in(reg) Self::MSTATUS_MIE_MPRV_MASK,
                options(nostack, preserves_flags),
            );
        }
        prev_mstatus
    }

    /// Restore previously saved `mstatus.MIE | MPRV` bits.
    #[cfg(target_arch = "riscv32")]
    #[inline(always)]
    unsafe fn exit_mmode_phys_critical(prev_mstatus: u32) {
        let restore_bits = prev_mstatus & Self::MSTATUS_MIE_MPRV_MASK;
        if restore_bits != 0 {
            unsafe {
                core::arch::asm!(
                    "csrs mstatus, {bits}",
                    bits = in(reg) restore_bits,
                    options(nostack, preserves_flags),
                );
            }
        }
    }

    /// Execute the 2-pass I-cache-resident 32 B staging + RRC commit sequence on Baochip-1x.
    ///
    /// # Safety
    /// - `page_addr` MUST be 32-byte aligned and validated in `USER_DATA_MIN_ADDR..HARD_MAX_WRITE_ADDR`
    ///   (`0x603B_0000..0x603D_A000`, `MED-1`).
    /// - Caller must have M-mode privilege (or Sv32 M-mode service mapping `RRC_CR` and `page_addr`).
    #[cfg(target_arch = "riscv32")]
    #[inline(never)]
    unsafe fn commit_word32_icache(page_addr: u32, words: &mut [u32; 8]) {
        // RA22-S2-06: Verify `words` resides in Main SRAM (`0x6100_0000..0x6120_0000`), never RRAM,
        // before entering the critical section so Pass 2 `lw` loads cannot touch the RRAM array
        // and clobber the RRC target address latch!
        const MAIN_SRAM_BASE: u32 = 0x6100_0000;
        const MAIN_SRAM_END: u32 = 0x6120_0000;
        let src_addr = words.as_ptr() as u32;
        assert!(
            src_addr >= MAIN_SRAM_BASE && src_addr <= MAIN_SRAM_END - (RRAM_WORD_SIZE as u32),
            "ANTI-BRICK (RA22-S2-06): commit_word32_icache `words` must reside in Main SRAM"
        );

        // Scratch targets in SRAM/stack for Pass 1 (warms the entire commit loop into VexRiscv's
        // 16 KiB 4-way I-cache without issuing any real RRC or RRAM writes).
        let mut scratch_cr: u32 = 0;
        let mut scratch_page: [u32; 8] = [0; 8];

        let cr_ptr = &mut scratch_cr as *mut u32;
        let page_ptr = scratch_page.as_mut_ptr();
        let pass: u32 = 2;

        // Disable M-mode interrupts (`mstatus.MIE` = bit 3 = 0x8) AND clear `mstatus.MPRV`
        // (bit 17 = 0x20000) atomically (`INFO-02`) so RRC MMIO (`0x4000_0000`) and RRAM
        // physical staging writes never fault through an active S-mode Sv32 page table.
        unsafe {
            let prev_mstatus = Self::enter_mmode_phys_critical();

            // Pass 1: pulls every instruction from `1:` through trailing NOPs into I-cache while
            //         writing harmlessly to stack scratch.
            // Pass 2: executes 100% from I-cache (ZERO RRAM instruction fetches!) with IRQs off:
            //         1) RRC_CR = 0xFC00 (normal + security; NEVER reads RRC_CR!)
            //         2) Stage 8 x 32-bit words into Buffer1 at `page_addr`
            //         3) RRC_CR = 0xFC02 (command mode + security)
            //         4) Write 0x5200 (LOAD Buffer1 -> Buffer2) to `page_addr`
            //         5) Write 0x9528 (WRITE Buffer2 -> ReRAM) to `page_addr`
            //         6) 64 x NOP settle delay
            //         7) RRC_CR = 0xFC00 (return to normal mode + security)
            //         8) 16 x NOP exit margin
            core::arch::asm!(
                "1:",
                "sw     {normal}, 0({cr})",
                "fence",
                "lw     {tmp}, 0({src})",
                "sw     {tmp}, 0({page})",
                "fence",
                "lw     {tmp}, 4({src})",
                "sw     {tmp}, 4({page})",
                "fence",
                "lw     {tmp}, 8({src})",
                "sw     {tmp}, 8({page})",
                "fence",
                "lw     {tmp}, 12({src})",
                "sw     {tmp}, 12({page})",
                "fence",
                "lw     {tmp}, 16({src})",
                "sw     {tmp}, 16({page})",
                "fence",
                "lw     {tmp}, 20({src})",
                "sw     {tmp}, 20({page})",
                "fence",
                "lw     {tmp}, 24({src})",
                "sw     {tmp}, 24({page})",
                "fence",
                "lw     {tmp}, 28({src})",
                "sw     {tmp}, 28({page})",
                "fence",
                "sw     {cmd}, 0({cr})",
                "fence",
                "sw     {load}, 0({page})",
                "fence",
                "sw     {write}, 0({page})",
                "fence",
                ".rept  64",
                "nop",
                ".endr",
                "sw     {normal}, 0({cr})",
                "fence",
                "mv     {cr}, {rrc}",
                "mv     {page}, {target}",
                "addi   {pass}, {pass}, -1",
                "bnez   {pass}, 1b",
                ".rept  16",
                "nop",
                ".endr",
                // Scrub scratch register `{tmp}` (held `words[7]`, potentially private key bytes).
                "li     {tmp}, 0",
                cr = inout(reg) cr_ptr => _,
                page = inout(reg) page_ptr => _,
                pass = inout(reg) pass => _,
                tmp = inout(reg) 0u32 => _,
                src = in(reg) words.as_ptr(),
                rrc = in(reg) RRC_CR_ADDR,
                target = in(reg) page_addr,
                cmd = in(reg) RRC_CR_WRITE_CMD,
                normal = in(reg) RRC_CR_NORMAL,
                load = in(reg) RRC_LOAD_BUFFER,
                write = in(reg) RRC_WRITE_BUFFER,
                options(nostack),
            );

            // LOW-3 / RVAULT-44-L1 / Neon #13 RA13-LOW-5: Scrub BOTH caller `words` and scratch
            // copies STRICTLY BEFORE `cache_flush()` and before restoring `mstatus.MIE` / `MPRV`
            // so private key material is flushed out of D-cache and no interrupt handler or SRAM
            // probe can observe it.
            words.zeroize();
            scratch_page.zeroize();
            scratch_cr.zeroize();

            // Flush I-cache & D-cache before re-enabling interrupts so subsequent reads see fresh
            // RRAM and zeroized scratch lines are committed out of D-cache.
            cache_flush();

            Self::exit_mmode_phys_critical(prev_mstatus);
        }
    }
}

impl RramBackend for HardwareRram {
    /// RVAULT-44-H1: Forbid raw `&HardwareRram` extraction from bounded partition handles so
    /// user-data partitions can never call `read_raw(KEYVAULT_BASE_ADDR, ...)`.
    const ALLOW_RAW_BACKEND_REF: bool = false;

    fn read_raw(&self, addr: u32, out: &mut [u8]) -> Result<(), RramError> {
        // Defense-in-depth: never allow reads of boot0/boot1, OWCs/ACLs/slots, or RRC MMIO.
        validate_hardware_write_range(addr, out.len())?;
        if out.is_empty() {
            return Ok(());
        }
        #[cfg(target_arch = "riscv32")]
        {
            // RA22-S2-03: Clear/restore `mstatus.MIE | MPRV` (`0x20008`) around `cache_flush()`
            // and volatile RRAM reads (matching `commit_word32_icache`) so active S-mode Sv32
            // page tables or preempting IRQs cannot fault or observe stale cache state.
            let prev_mstatus = unsafe { Self::enter_mmode_phys_critical() };
            cache_flush();
            let base = addr as *const u8;
            for (i, dst) in out.iter_mut().enumerate() {
                // SAFETY: `validate_hardware_write_range` guarantees `addr..addr+len` is within
                // `0x603B_0000..0x603D_A000` (mapped physical ReRAM array).
                *dst = unsafe { base.add(i).read_volatile() };
            }
            unsafe { Self::exit_mmode_phys_critical(prev_mstatus) };
            Ok(())
        }
        #[cfg(not(target_arch = "riscv32"))]
        {
            let _ = (addr, out);
            Err(RramError::HardwareFault)
        }
    }

    fn write_word32_raw(
        &mut self,
        page_addr: u32,
        data: &[u8; RRAM_WORD_SIZE],
    ) -> Result<(), RramError> {
        // Defense-in-depth hard hardware bounds + alignment check before ANY MMIO touch!
        if (page_addr as usize) % RRAM_WORD_SIZE != 0 {
            return Err(RramError::Unaligned);
        }
        validate_hardware_write_range(page_addr, RRAM_WORD_SIZE)?;

        #[cfg(target_arch = "riscv32")]
        {
            let mut words = Zeroizing::new([0u32; 8]);
            for (i, chunk) in data.chunks_exact(4).enumerate() {
                words[i] = u32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]);
            }
            // SAFETY: `page_addr` is 32-byte aligned and strictly within `0x603B_0000..0x603D_A000`
            // (`MED-1`), and constructing `HardwareRram` upheld M-mode + exclusive RRC invariants.
            unsafe {
                Self::commit_word32_icache(page_addr, &mut *words);
            }
            Ok(())
        }
        #[cfg(not(target_arch = "riscv32"))]
        {
            let _ = (page_addr, data);
            Err(RramError::HardwareFault)
        }
    }
}

/// Compile-time + runtime anti-brick bounded ReRAM partition (`[BASE, BASE + LEN)`).
///
/// Instantiating `RramRegion<BASE, LEN, B>` evaluates a compile-time `const` assertion that
/// guarantees:
/// - `LEN > 0`
/// - `BASE` and `LEN` are 32-byte aligned
/// - `BASE >= 0x603B_0000` (never touches `boot0`, `boot1`, or executing XIP firmware in
///   `0x6006_0000..0x603B_0000` per `MED-1`)
/// - `BASE + LEN <= 0x603D_A000` (never touches OWCs, ACLs, Data Slots, deprecated Key Slots
///   `0x603F_0000`, or IFR)
///
/// # Compile-Time Anti-Brick Guarantees
/// ```compile_fail
/// use bao1x_rram_vault::{HardwareRram, RramRegion};
/// // Forbidden: touches boot0/boot1 (< 0x6006_0000)
/// let _brick = RramRegion::<0x6002_0000, 32, HardwareRram>::new_checked(unsafe { HardwareRram::new() });
/// ```
///
/// ```compile_fail
/// use bao1x_rram_vault::{HardwareRram, RramRegion};
/// // Forbidden: touches deprecated Key Slots (0x603F_0000) / OWCs (>= 0x603D_A000)
/// let _brick = RramRegion::<0x603F_0000, 32, HardwareRram>::new_checked(unsafe { HardwareRram::new() });
/// ```
///
/// ```compile_fail
/// use bao1x_rram_vault::{HardwareRram, RramRegion};
/// // Forbidden: user-data constructor cannot overlap M-mode Key-Vault (0x603D_9000)
/// let _kv = RramRegion::<0x603D_9000, 4096, HardwareRram>::new_user_data(unsafe { HardwareRram::new() });
/// ```
/// ```compile_fail
/// use bao1x_rram_vault::{HardwareRram, RramRegion};
/// // Forbidden (MED-1): touches executing XIP firmware (< 0x603B_0000)
/// let _fw = RramRegion::<0x6006_0000, 32, HardwareRram>::new_checked(unsafe { HardwareRram::new() });
/// ```
///
/// ```compile_fail
/// use bao1x_rram_vault::{HardwareRram, RramRegion};
/// // Forbidden (RVAULT-44-H1): `HardwareRram` regions never expose `backend()`
/// let reg = RramRegion::<0x603B_0000, 32, HardwareRram>::new_user_data(unsafe { HardwareRram::new() });
/// let _ = reg.backend();
/// ```
///
/// ```compile_fail
/// use bao1x_rram_vault::{HardwareRram, RramRegion};
/// // Forbidden (MED-1): `HardwareRram` regions never expose `backend_mut()`
/// let mut reg = RramRegion::<0x603B_0000, 32, HardwareRram>::new_user_data(unsafe { HardwareRram::new() });
/// let _ = reg.backend_mut();
/// ```
///
/// ```compile_fail
/// use bao1x_rram_vault::{HardwareRram, RramRegion};
/// // Forbidden (MED-1): `HardwareRram` regions never expose `into_backend()`
/// let reg = RramRegion::<0x603B_0000, 32, HardwareRram>::new_user_data(unsafe { HardwareRram::new() });
/// let _ = reg.into_backend();
/// ```
pub struct RramRegion<const BASE: u32, const LEN: usize, B: RramBackend = HardwareRram> {
    backend: B,
}

impl<const BASE: u32, const LEN: usize, B: RramBackend> RramRegion<BASE, LEN, B> {
    /// Compile-time hardware anti-brick guard (evaluated on every constructor).
    const VALIDATE_HW_BOUNDS: () = {
        assert!(LEN > 0, "RramRegion LEN must be non-zero");
        assert!(
            (BASE as usize) % RRAM_WORD_SIZE == 0,
            "RramRegion BASE must be 32-byte aligned"
        );
        assert!(
            LEN % RRAM_WORD_SIZE == 0,
            "RramRegion LEN must be a multiple of 32 bytes"
        );
        assert!(
            BASE >= HARD_MIN_WRITE_ADDR,
            "ANTI-BRICK: RramRegion BASE < 0x6006_0000 (boot0/boot1 forbidden!)"
        );
        assert!(
            BASE >= USER_DATA_MIN_ADDR,
            "ANTI-BRICK: RramRegion BASE < 0x603B_0000 (executing XIP firmware RRAM forbidden!)"
        );
        assert!(
            (BASE as u64) + (LEN as u64) <= HARD_MAX_WRITE_ADDR as u64,
            "ANTI-BRICK: RramRegion end > 0x603D_A000 (OWC/ACL/KeySlot/IFR forbidden!)"
        );
    };

    /// Compile-time user-data partition guard (`0x603B_0000..0x603D_9000`):
    /// protects firmware XIP code AND the M-mode Sv32 Key-Vault page (`0x603D_9000..0x603D_A000`).
    const VALIDATE_USER_DATA_BOUNDS: () = {
        let () = Self::VALIDATE_HW_BOUNDS;
        assert!(
            BASE >= USER_DATA_MIN_ADDR,
            "ANTI-BRICK: user data RramRegion BASE < 0x603B_0000 (overlaps firmware region)"
        );
        assert!(
            (BASE as u64) + (LEN as u64) <= USER_DATA_MAX_ADDR as u64,
            "ANTI-BRICK: user data RramRegion overlaps M-mode Key-Vault (>= 0x603D_9000)"
        );
    };

    /// Compile-time M-mode Key-Vault page guard (`0x603D_9000..0x603D_A000`).
    const VALIDATE_KEYVAULT_BOUNDS: () = {
        let () = Self::VALIDATE_HW_BOUNDS;
        assert!(
            BASE == KEYVAULT_BASE_ADDR && LEN == KEYVAULT_SIZE,
            "Key-Vault RramRegion must be exactly 0x603D_9000..0x603D_A000 (4 KiB)"
        );
    };

    /// Create a user-data `RramRegion` strictly confined to `0x603B_0000..0x603D_9000`.
    pub const fn new_user_data(backend: B) -> Self {
        let () = Self::VALIDATE_USER_DATA_BOUNDS;
        Self { backend }
    }

    /// Create the privileged M-mode Sv32 Key-Vault `RramRegion` (`0x603D_9000..0x603D_A000`).
    pub const fn new_keyvault(backend: B) -> Self {
        let () = Self::VALIDATE_KEYVAULT_BOUNDS;
        Self { backend }
    }

    /// Create an arbitrary hardware-safe `RramRegion` strictly within `0x603B_0000..0x603D_A000` (`MED-1`).
    pub const fn new_checked(backend: B) -> Self {
        let () = Self::VALIDATE_HW_BOUNDS;
        Self { backend }
    }

    pub const fn base_addr(&self) -> u32 {
        BASE
    }

    pub const fn len(&self) -> usize {
        LEN
    }

    /// Shared backend reference for simulator/test inspection (`SimRram` and custom mock backends).
    ///
    /// Compile-time forbidden for [`HardwareRram`] (`RVAULT-44-H1`) so bounded partition handles
    /// can never escape their address range to call `read_raw(KEYVAULT_BASE_ADDR, ...)`.
    pub fn backend(&self) -> &B {
        const {
            assert!(
                B::ALLOW_RAW_BACKEND_REF,
                "ANTI-BRICK (RVAULT-44-H1): HardwareRram partition handles cannot expose raw backend() access"
            );
        }
        &self.backend
    }

    /// Translate a partition-relative range `[offset, offset + len)` to an absolute physical
    /// RRAM address, enforcing runtime bounds against both the partition and hardware limits.
    #[inline(always)]
    fn resolve_addr(&self, offset: usize, len: usize) -> Result<u32, RramError> {
        resolve_addr_inner(BASE, LEN, offset, len)
    }

    /// Read bytes at partition-relative `offset`.
    #[inline(always)]
    pub fn read_bytes(&self, offset: usize, out: &mut [u8]) -> Result<(), RramError> {
        read_bytes_inner(&self.backend, BASE, LEN, offset, out)
    }

    /// Commit one 32-byte-aligned word at partition-relative `offset` with readback verification
    /// and up to [`RRAM_WRITE_RETRIES`] (2×) retries.
    ///
    /// Skips the physical write if the existing RRAM word already matches `data` byte-for-byte
    /// (zero unnecessary RRAM wear).
    #[inline(always)]
    pub fn write_word32(
        &mut self,
        offset: usize,
        data: &[u8; RRAM_WORD_SIZE],
    ) -> Result<(), RramError> {
        write_word32_inner(&mut self.backend, BASE, LEN, offset, data)
    }

    /// Write an arbitrary byte slice at partition-relative `offset`, performing 32-byte
    /// read-modify-write for ragged starts/ends and readback-verified 32-byte commits throughout.
    #[inline(always)]
    pub fn write_bytes(&mut self, offset: usize, data: &[u8]) -> Result<(), RramError> {
        write_bytes_inner(&mut self.backend, BASE, LEN, offset, data)
    }
}

/// Non-const-generic partition address translation shared across all `RramRegion<BASE, LEN, B>`.
fn resolve_addr_inner(
    base: u32,
    region_len: usize,
    offset: usize,
    len: usize,
) -> Result<u32, RramError> {
    let end = offset.checked_add(len).ok_or(RramError::OutOfPartitionBounds)?;
    if end > region_len {
        return Err(RramError::OutOfPartitionBounds);
    }
    let abs = base
        .checked_add(offset as u32)
        .ok_or(RramError::AddressOutOfRange)?;
    validate_hardware_write_range(abs, len)?;
    Ok(abs)
}

/// Non-const-generic read helper shared across all `RramRegion<BASE, LEN, B>` partitions.
fn read_bytes_inner<B: RramBackend>(
    backend: &B,
    base: u32,
    region_len: usize,
    offset: usize,
    out: &mut [u8],
) -> Result<(), RramError> {
    let abs = resolve_addr_inner(base, region_len, offset, out.len())?;
    if out.is_empty() {
        return Ok(());
    }
    backend.read_raw(abs, out)
}

/// Non-const-generic 32-byte verified word commit helper shared across all `RramRegion<BASE, LEN, B>`.
fn write_word32_inner<B: RramBackend>(
    backend: &mut B,
    base: u32,
    region_len: usize,
    offset: usize,
    data: &[u8; RRAM_WORD_SIZE],
) -> Result<(), RramError> {
    if offset % RRAM_WORD_SIZE != 0 {
        return Err(RramError::Unaligned);
    }
    let abs = resolve_addr_inner(base, region_len, offset, RRAM_WORD_SIZE)?;

    // Wear optimization: skip commit if word already holds identical bytes.
    // Reused for readback verification below; `Zeroizing` scrubs on every exit path.
    // MED-05: Use constant-time comparison so Key-Vault secret writes never leak byte positions.
    let mut buf = Zeroizing::new([0u8; RRAM_WORD_SIZE]);
    backend.read_raw(abs, &mut buf[..])?;
    if bool::from(buf[..].ct_eq(&data[..])) {
        return Ok(());
    }

    for _attempt in 0..=RRAM_WRITE_RETRIES {
        backend.write_word32_raw(abs, data)?;
        backend.flush_cache();
        backend.read_raw(abs, &mut buf[..])?;
        if bool::from(buf[..].ct_eq(&data[..])) {
            return Ok(());
        }
    }
    Err(RramError::VerifyFailed)
}

/// Non-const-generic RMW byte-slice write helper shared across all `RramRegion<BASE, LEN, B>`.
fn write_bytes_inner<B: RramBackend>(
    backend: &mut B,
    base: u32,
    region_len: usize,
    mut offset: usize,
    mut data: &[u8],
) -> Result<(), RramError> {
    let _ = resolve_addr_inner(base, region_len, offset, data.len())?;
    let mut page_buf = Zeroizing::new([0u8; RRAM_WORD_SIZE]);

    while !data.is_empty() {
        let in_word = offset % RRAM_WORD_SIZE;
        let word_off = offset - in_word;
        let take = (RRAM_WORD_SIZE - in_word).min(data.len());
        if in_word == 0
            && let Some(word) = data.first_chunk::<RRAM_WORD_SIZE>()
        {
            write_word32_inner(backend, base, region_len, word_off, word)?;
        } else {
            read_bytes_inner(backend, base, region_len, word_off, &mut page_buf[..])?;
            page_buf[in_word..in_word + take].copy_from_slice(&data[..take]);
            let res = write_word32_inner(backend, base, region_len, word_off, &page_buf);
            page_buf.zeroize();
            res?;
        }
        offset += take;
        data = &data[take..];
    }

    Ok(())
}

impl<const BASE: u32, const LEN: usize> RramRegion<BASE, LEN, SimRram> {
    /// Mutable simulator backend access for fault injection and wear inspection.
    /// Intentionally restricted to [`SimRram`] (`MED-1`): [`HardwareRram`] partitions never
    /// expose raw mutable backend access so callers cannot bypass partition bounds.
    pub fn backend_mut(&mut self) -> &mut SimRram {
        &mut self.backend
    }

    /// Consume a simulator-backed `RramRegion` and recover the inner [`SimRram`].
    /// Intentionally restricted to [`SimRram`] (`MED-1`).
    pub fn into_backend(self) -> SimRram {
        self.backend
    }
}

impl<const BASE: u32, const LEN: usize, B: RramBackend> FlashStorage for RramRegion<BASE, LEN, B> {
    fn total_len(&self) -> usize {
        LEN
    }

    fn read(&self, offset: usize, out: &mut [u8]) -> Result<(), NvError> {
        self.read_bytes(offset, out).map_err(NvError::from)
    }

    fn write(&mut self, offset: usize, data: &[u8]) -> Result<(), NvError> {
        self.write_bytes(offset, data).map_err(NvError::from)
    }

    /// ReRAM does not require erase before overwrite; validate bounds and return `Ok(())` to
    /// avoid burning half of the chip's RRAM write endurance on redundant `0xFF` fills.
    fn erase_range(&mut self, offset: usize, len: usize) -> Result<(), NvError> {
        self.resolve_addr(offset, len).map_err(NvError::from)?;
        Ok(())
    }
}

/// Runtime-bounded ReRAM writer for validating dynamic absolute addresses strictly within
/// `[USER_DATA_MIN_ADDR, USER_DATA_MAX_ADDR)` (`0x603B_0000..0x603D_9000`).
///
/// ```compile_fail
/// use bao1x_rram_vault::{CheckedUserRram, HardwareRram};
/// // Forbidden (RVAULT-44-H1): `HardwareRram` user handles never expose `backend()`
/// let u = CheckedUserRram::new(unsafe { HardwareRram::new() });
/// let _ = u.backend();
/// ```
pub struct CheckedUserRram<B: RramBackend> {
    region: RramRegion<
        USER_DATA_MIN_ADDR,
        { (USER_DATA_MAX_ADDR - USER_DATA_MIN_ADDR) as usize },
        B,
    >,
}

impl<B: RramBackend> CheckedUserRram<B> {
    pub const fn new(backend: B) -> Self {
        Self {
            region: RramRegion::new_user_data(backend),
        }
    }

    /// Shared backend reference for simulator/test inspection (`SimRram` and custom mock backends).
    /// Compile-time forbidden for [`HardwareRram`] (`RVAULT-44-H1`).
    pub fn backend(&self) -> &B {
        self.region.backend()
    }

    /// Write an arbitrary byte slice at absolute physical address `addr`.
    /// Always rejects `boot0`, `boot1`, firmware code, Key-Vault, OWCs, ACLs, Data Slots,
    /// deprecated Key Slots (`0x603F_0000`), IFR, and RRC MMIO.
    pub fn write_abs(&mut self, addr: u32, data: &[u8]) -> Result<(), RramError> {
        validate_user_data_range(addr, data.len())?;
        self.region
            .write_bytes((addr - USER_DATA_MIN_ADDR) as usize, data)
    }

    /// Read bytes at absolute physical address `addr` inside user data bounds.
    pub fn read_abs(&self, addr: u32, out: &mut [u8]) -> Result<(), RramError> {
        validate_user_data_range(addr, out.len())?;
        self.region
            .read_bytes((addr - USER_DATA_MIN_ADDR) as usize, out)
    }
}

impl CheckedUserRram<SimRram> {
    /// Mutable simulator backend access for fault injection and wear inspection (`MED-1`).
    pub fn backend_mut(&mut self) -> &mut SimRram {
        self.region.backend_mut()
    }
}

/// Simulated Baochip-1x ReRAM backend for host tests, wear-leveling analysis, and fault injection.
///
/// Covers a configurable physical sub-window `[base_addr, base_addr + data.len())` (defaulting
/// to `0x603B_0000..0x603D_A000` = 168 KiB: 164 KiB user data + 4 KiB Key-Vault) while enforcing
/// all Baochip-1x hardware anti-brick bounds across the entire 32-bit address space.
#[derive(Debug, Clone)]
pub struct SimRram {
    base_addr: u32,
    mem: Vec<u8>,
    word_writes: Vec<u32>,
    /// If `> 0`, the next `inject_verify_failures` word commits corrupt one bit in RRAM so
    /// readback verification fails and exercises the retry path.
    pub inject_verify_failures: usize,
    /// If `Some(n)`, allows `n` more bytes to be written before simulating sudden power loss
    /// (`Err(RramError::HardwareFault)` mid-word/mid-write).
    pub fail_after_bytes: Option<usize>,
    /// Total 32-byte word commits performed (including retries).
    pub total_word_commits: u64,
}

impl SimRram {
    /// Allocate a simulated RRAM covering `0x603B_0000..0x603D_A000` (168 KiB, initialized to
    /// `0x00` per Baochip-1x RRAM datasheet: *"ReRAM reads back as zero if not initialized"*).
    pub fn new_bao1x_vault() -> Self {
        Self::new_window(
            USER_DATA_MIN_ADDR,
            (KEYVAULT_END_ADDR - USER_DATA_MIN_ADDR) as usize,
            0x00,
        )
    }

    /// Allocate a simulated RRAM covering `[base_addr, base_addr + len)` filled with `fill_byte`.
    pub fn new_window(base_addr: u32, len: usize, fill_byte: u8) -> Self {
        assert_eq!(base_addr as usize % RRAM_WORD_SIZE, 0);
        assert_eq!(len % RRAM_WORD_SIZE, 0);
        Self {
            base_addr,
            mem: vec![fill_byte; len],
            word_writes: vec![0u32; len / RRAM_WORD_SIZE],
            inject_verify_failures: 0,
            fail_after_bytes: None,
            total_word_commits: 0,
        }
    }

    pub fn base_addr(&self) -> u32 {
        self.base_addr
    }

    pub fn len(&self) -> usize {
        self.mem.len()
    }

    pub fn is_empty(&self) -> bool {
        self.mem.is_empty()
    }

    pub fn as_slice(&self) -> &[u8] {
        &self.mem
    }

    pub fn as_mut_slice(&mut self) -> &mut [u8] {
        &mut self.mem
    }

    /// Return the exact physical write-cycle count for the 32-byte word containing `addr`.
    pub fn write_count_at(&self, addr: u32) -> Option<u32> {
        let rel = addr.checked_sub(self.base_addr)? as usize;
        self.word_writes.get(rel / RRAM_WORD_SIZE).copied()
    }

    /// Return `(min_writes, max_writes)` across every 32-byte word in `[start_addr, start_addr + len)`.
    /// Returns `None` when `len < RRAM_WORD_SIZE` (`word_count == 0`, `RA22-S2-07`) or out of bounds.
    pub fn wear_min_max(&self, start_addr: u32, len: usize) -> Option<(u32, u32)> {
        let rel_start = start_addr.checked_sub(self.base_addr)? as usize;
        let first_word = rel_start / RRAM_WORD_SIZE;
        let word_count = len / RRAM_WORD_SIZE;
        if word_count == 0 {
            return None;
        }
        let end_word = first_word.checked_add(word_count)?;
        let slice = self.word_writes.get(first_word..end_word)?;
        let mut min = u32::MAX;
        let mut max = 0u32;
        for &w in slice {
            if w < min {
                min = w;
            }
            if w > max {
                max = w;
            }
        }
        Some((min, max))
    }

    fn slice_range(&self, addr: u32, len: usize) -> Result<core::ops::Range<usize>, RramError> {
        let rel = addr
            .checked_sub(self.base_addr)
            .ok_or(RramError::OutOfPartitionBounds)? as usize;
        let end = rel.checked_add(len).ok_or(RramError::OutOfPartitionBounds)?;
        if end > self.mem.len() {
            return Err(RramError::OutOfPartitionBounds);
        }
        Ok(rel..end)
    }
}

impl RramBackend for SimRram {
    fn read_raw(&self, addr: u32, out: &mut [u8]) -> Result<(), RramError> {
        validate_hardware_write_range(addr, out.len())?;
        let range = self.slice_range(addr, out.len())?;
        out.copy_from_slice(&self.mem[range]);
        Ok(())
    }

    fn write_word32_raw(
        &mut self,
        page_addr: u32,
        data: &[u8; RRAM_WORD_SIZE],
    ) -> Result<(), RramError> {
        if (page_addr as usize) % RRAM_WORD_SIZE != 0 {
            return Err(RramError::Unaligned);
        }
        validate_hardware_write_range(page_addr, RRAM_WORD_SIZE)?;
        let range = self.slice_range(page_addr, RRAM_WORD_SIZE)?;
        let word_idx = range.start / RRAM_WORD_SIZE;

        if let Some(remaining) = self.fail_after_bytes {
            if RRAM_WORD_SIZE > remaining {
                self.mem[range.start..range.start + remaining]
                    .copy_from_slice(&data[..remaining]);
                self.fail_after_bytes = Some(0);
                return Err(RramError::HardwareFault);
            }
            self.fail_after_bytes = Some(remaining - RRAM_WORD_SIZE);
        }

        self.mem[range.clone()].copy_from_slice(data);
        self.word_writes[word_idx] = self.word_writes[word_idx].saturating_add(1);
        self.total_word_commits = self.total_word_commits.saturating_add(1);

        if self.inject_verify_failures > 0 {
            self.inject_verify_failures -= 1;
            // Flip a bit to simulate a transient RRAM programming disturb/verify failure.
            self.mem[range.start] ^= 0x01;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn med1_hardware_write_range_strictly_confines_to_vault() {
        // Firmware XIP range (0x6006_0000..0x603B_0000) is strictly rejected!
        assert_eq!(
            validate_hardware_write_range(0x6006_0000, 32),
            Err(RramError::OutOfPartitionBounds)
        );
        assert_eq!(
            validate_hardware_write_range(0x603A_FFE0, 32),
            Err(RramError::OutOfPartitionBounds)
        );
        assert_eq!(
            validate_hardware_write_range(0x603A_FFF0, 32),
            Err(RramError::OutOfPartitionBounds)
        );

        // Vault range (0x603B_0000..0x603D_A000) is accepted.
        assert_eq!(validate_hardware_write_range(0x603B_0000, 32), Ok(()));
        assert_eq!(validate_hardware_write_range(0x603D_9FE0, 32), Ok(()));

        // HardwareRram::write_word32_raw rejects firmware addresses BEFORE reaching HardwareFault.
        let mut hw = unsafe { HardwareRram::new() };
        let word = [0xAAu8; RRAM_WORD_SIZE];
        assert_eq!(
            hw.write_word32_raw(0x6006_0400, &word),
            Err(RramError::OutOfPartitionBounds)
        );
        assert_eq!(
            hw.write_word32_raw(0x603A_FFE0, &word),
            Err(RramError::OutOfPartitionBounds)
        );
        assert_eq!(
            hw.write_word32_raw(0x603D_A000, &word),
            Err(RramError::SecurityRegionForbidden)
        );
        assert_eq!(
            hw.write_word32_raw(0x6002_0000, &word),
            Err(RramError::BootloaderForbidden)
        );
        // RVAULT-44-LT2: Gate valid vault-range hardware commit check to non-riscv32 hosts so
        // this unit test can never issue a physical RRAM write if ever compiled/run on silicon!
        #[cfg(not(target_arch = "riscv32"))]
        assert_eq!(
            hw.write_word32_raw(0x603B_0000, &word),
            Err(RramError::HardwareFault)
        );
    }

    #[test]
    fn low04_validate_user_data_range_rejects_zero_len_at_keyvault_base() {
        assert_eq!(
            validate_user_data_range(KEYVAULT_BASE_ADDR, 0),
            Err(RramError::KeyVaultForbidden)
        );
        assert_eq!(
            validate_user_data_range(KEYVAULT_BASE_ADDR + 32, 0),
            Err(RramError::KeyVaultForbidden)
        );
        assert_eq!(validate_user_data_range(USER_DATA_MIN_ADDR, 0), Ok(()));
        assert_eq!(validate_user_data_range(USER_DATA_MAX_ADDR - 1, 1), Ok(()));
        assert_eq!(
            validate_user_data_range(USER_DATA_MAX_ADDR - 1, 2),
            Err(RramError::KeyVaultForbidden)
        );
    }

    #[test]
    fn ra22_s2_07_sim_rram_wear_min_max_empty_returns_none() {
        let sim = SimRram::new_bao1x_vault();
        assert_eq!(sim.wear_min_max(USER_DATA_MIN_ADDR, 0), None);
        assert_eq!(sim.wear_min_max(USER_DATA_MIN_ADDR, RRAM_WORD_SIZE - 1), None);
        assert_eq!(sim.wear_min_max(USER_DATA_MIN_ADDR, RRAM_WORD_SIZE), Some((0, 0)));
    }
}
