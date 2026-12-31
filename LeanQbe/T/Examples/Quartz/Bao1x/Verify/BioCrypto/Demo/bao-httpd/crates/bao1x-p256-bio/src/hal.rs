//! Baochip-1x BIO-BDMA transport abstraction for 1/3/4-core P-256 ECDSA kernels.
//!
//! Hardware invariants enforced (grounded in `bio_bdma.sv` and `SA-11` errata):
//! - **`BLEP-002`**: Never set `SFR_CONFIG[6]` or `SFR_CONFIG[7]` (`DISABLE_FILTER_MEM` disables
//!   BOTH memory and peripheral filters!). Always write `SFR_CONFIG = 0x300` (isochronous, filters ON).
//! - **`BLEP-003`**: Never read write-only BIO SFRs.
//! - **`xous-core#1019`**: Little-endian 32-bit IMEM word packing via `u32::from_le_bytes`.
//! - **Causal completion check (`SFR_DBG0[12]`)**: Never pop any FIFO while BIO cores are running,
//!   because all 4 hardware FIFOs carry active inter-core traffic! Completion is proven ONLY when
//!   Core 0 has trapped (`SFR_DBG0[12] == 1`) AND `SFR_FLEVEL` satisfies `expected_levels`.

use crate::blobs::P256_3CORE_CYCLES;
use crate::rfc6979::{be_bytes_to_le_words, le_words_to_be_bytes};
use bao_traits::CryptoError;
use bao1x_bio_loader::{
    BIO_BDMA_BASE, BIO_CFGINFO_EXPECTED, BIO_IMEM_BASES, BioBus, BioCore, DmaFilterWindow,
    IFRAM0_PERI_GUTTER_ADDR, MmioBioBus, SafeSfrConfig, offset,
};
use p256::elliptic_curve::ops::Reduce;
use p256::elliptic_curve::sec1::ToEncodedPoint;
use p256::{ProjectivePoint, Scalar, U256};

pub use bao1x_bio_loader::{
    BIO_IMEM_BYTES, BIO_IMEM_WORDS, DEFAULT_MEM_GUTTER_ADDR, imem_word_from_bytes,
};

/// BIO-BDMA SFR register base address (`baochip-1x` verified, single-sourced from `bao1x-bio-loader`).
pub const HW_BIO_BDMA_BASE: usize = BIO_BDMA_BASE as usize;

/// BIO core instruction/stack SRAM bases (4 × 4 KiB = 16 KiB total).
pub const HW_BIO_IMEM_BASES: [usize; 4] = [
    BIO_IMEM_BASES[0] as usize,
    BIO_IMEM_BASES[1] as usize,
    BIO_IMEM_BASES[2] as usize,
    BIO_IMEM_BASES[3] as usize,
];

/// BIO-BDMA `usize` byte offsets re-exported from `bao1x_bio_loader::offset`.
pub mod regs {
    use bao1x_bio_loader::offset;
    pub const SFR_CTRL: usize = offset::SFR_CTRL as usize;
    pub const SFR_CFGINFO: usize = offset::SFR_CFGINFO as usize;
    pub const SFR_CONFIG: usize = offset::SFR_CONFIG as usize;
    pub const SFR_FLEVEL: usize = offset::SFR_FLEVEL as usize;
    pub const SFR_EVENT_CLR: usize = offset::SFR_EVENT_CLR as usize;
    pub const SFR_EVENT_STATUS: usize = offset::SFR_EVENT_STATUS as usize;
    pub const SFR_EXTCLOCK: usize = offset::SFR_EXTCLOCK as usize;
    pub const SFR_FIFO_CLR: usize = offset::SFR_FIFO_CLR as usize;
    pub const SFR_SYNC_BYPASS: usize = offset::SFR_SYNC_BYPASS as usize;
    pub const SFR_IO_OE_INV: usize = offset::SFR_IO_OE_INV as usize;
    pub const SFR_IO_O_INV: usize = offset::SFR_IO_O_INV as usize;
    pub const SFR_IO_I_INV: usize = offset::SFR_IO_I_INV as usize;
    pub const SFR_IRQMASK_0: usize = offset::SFR_IRQMASK_0 as usize;
    pub const SFR_IRQMASK_1: usize = offset::SFR_IRQMASK_1 as usize;
    pub const SFR_IRQMASK_2: usize = offset::SFR_IRQMASK_2 as usize;
    pub const SFR_IRQMASK_3: usize = offset::SFR_IRQMASK_3 as usize;
    pub const SFR_IRQ_EDGE: usize = offset::SFR_IRQ_EDGE as usize;
    pub const SFR_DBG0: usize = offset::SFR_DBG0 as usize;
    pub const SFR_DBG1: usize = offset::SFR_DBG1 as usize;
    pub const SFR_DBG2: usize = offset::SFR_DBG2 as usize;
    pub const SFR_DBG3: usize = offset::SFR_DBG3 as usize;
    pub const SFR_MEM_GUTTER_WO: usize = offset::SFR_MEM_GUTTER_WO as usize;
    pub const SFR_PERI_GUTTER_WO: usize = offset::SFR_PERI_GUTTER_WO as usize;
    pub const SFR_FILTER_BASE_0_WO: usize = offset::SFR_FILTER_BASE_0_WO as usize;
    pub const SFR_FILTER_BOUNDS_0_WO: usize = offset::SFR_FILTER_BOUNDS_0_WO as usize;
    pub const SFR_FILTER_BASE_1_WO: usize = offset::SFR_FILTER_BASE_1_WO as usize;
    pub const SFR_FILTER_BOUNDS_1_WO: usize = offset::SFR_FILTER_BOUNDS_1_WO as usize;
    pub const SFR_FILTER_BASE_2_WO: usize = offset::SFR_FILTER_BASE_2_WO as usize;
    pub const SFR_FILTER_BOUNDS_2_WO: usize = offset::SFR_FILTER_BOUNDS_2_WO as usize;
    pub const SFR_FILTER_BASE_3_WO: usize = offset::SFR_FILTER_BASE_3_WO as usize;
    pub const SFR_FILTER_BOUNDS_3_WO: usize = offset::SFR_FILTER_BOUNDS_3_WO as usize;
}

/// `SFR_CONFIG`: `clocking_mode = 3` (isochronous), `disable_filter_mem = 0`, `disable_filter_peri = 0`.
pub const SFR_CONFIG_SAFE_ISOCHRONOUS: u32 = SafeSfrConfig::ISOCHRONOUS_FILTERED.raw();

/// Default hardened BIO DMA filter window 0 & gutter addresses (`BLEP-002` / `BLEP-003` safe).
pub const DEFAULT_PERI_GUTTER_ADDR: u32 = IFRAM0_PERI_GUTTER_ADDR;
pub const DEFAULT_FILTER_BASE_0: u32 = DmaFilterWindow::SAFE_IFRAM0.base_page();
pub const DEFAULT_FILTER_BOUNDS_0: u32 = DmaFilterWindow::SAFE_IFRAM0.page_count();

/// Bit 12 of `SFR_DBG0` is `trap[0]` (`bio_bdma.sv:556`).
pub const SFR_DBG_TRAP_BIT: u32 = 1u32 << 12;

/// Maximum APB poll iterations waiting for `cdc_blinded` FIFO/event settle (`XAUD-04-04`).
const CDC_POLL_LIMIT: u32 = 4096;

/// Byte offset of the top 512 B stack scrub area within each 4 KiB BIO IMEM/SRAM bank (`3584..4096`).
pub const BIO_STACK_SCRUB_OFFSET_BYTES: usize = 3584;

/// 32-bit word index of the top 512 B stack scrub area (`896..1024`).
pub const BIO_STACK_SCRUB_START_WORD: usize = BIO_STACK_SCRUB_OFFSET_BYTES / 4;

/// Hardware/simulator transport abstraction for 1/3/4-core Baochip-1x BIO P-256 kernels.
pub trait BioP256Transport {
    /// Initialize BIO clocking, filters (`BLEP-002` safe), FIFOs, and events, halting `core_mask`.
    fn init(&mut self, core_mask: u8) -> Result<(), CryptoError>;

    /// Halt cores in `core_mask` and load their IMEM binaries (`bins[i]` -> Core `i` for set bits).
    fn load_program(&mut self, core_mask: u8, bins: &[&[u8]]) -> Result<(), CryptoError>;

    /// Halt cores in `core_mask`, clear FIFOs & 24 event bits, and restart `core_mask` from PC=0
    /// WITHOUT reloading IMEM (~1 us same-program restart).
    fn restart_cores(&mut self, core_mask: u8) -> Result<(), CryptoError>;

    /// Halt cores in `core_mask` and clear FIFOs/events (low-power idle between jobs).
    fn stop_cores(&mut self, core_mask: u8);

    /// Push 8 little-endian `u32` words into hardware FIFO `fifo` (`0..=3`).
    fn push_fifo_words(&mut self, fifo: u8, words: &[u32; 8]) -> Result<(), CryptoError>;

    /// Non-blocking completion check: returns `true` iff Core 0 has trapped (`SFR_DBG0[12] == 1`)
    /// AND each FIFO `i` holds **exactly** `expected_levels[i]` words (`PRO-09-1`).
    fn is_op_complete(&mut self, expected_levels: [u8; 4]) -> bool;

    /// Early-trap fault detector (`PRO-09-1` / `XAUD-04-02`): returns `true` if:
    /// - Any secondary core (`1..=3`) in `core_mask` has trapped (`SFR_DBG{c}[12] == 1`) —
    ///   secondary cores loop in `.Lc{1,2,3}_done` and MUST NEVER trap; OR
    /// - Core 0 (if in `core_mask`) has trapped (`SFR_DBG0[12] == 1`) while `SFR_FLEVEL` does NOT
    ///   match `expected_levels` (confirmed across a CDC pace to rule out 1-`pclk` CDC skew).
    fn is_early_trap_fault(&mut self, _core_mask: u8, _expected_levels: [u8; 4]) -> bool {
        false
    }

    /// Combined non-blocking completion & early-trap check (`PRO-09-1` / `XAUD-04-02`).
    ///
    /// Returns `Ok(true)` iff complete, `Ok(false)` if still running, or `Err(CryptoError::HardwareFault)`
    /// on premature Core 0 trap or unexpected secondary-core trap. When `check_secondary` is `false`,
    /// hardware transports may skip polling `SFR_DBG1..3` on intermediate ticks while still checking
    /// Core 0 on every poll (secondary trap bits stay latched until restart).
    fn poll_op_status(
        &mut self,
        core_mask: u8,
        expected_levels: [u8; 4],
        _check_secondary: bool,
    ) -> Result<bool, CryptoError> {
        if self.is_early_trap_fault(core_mask, expected_levels) {
            return Err(CryptoError::HardwareFault);
        }
        if self.is_op_complete(expected_levels) {
            return Ok(true);
        }
        Ok(false)
    }

    /// Pop `out.len()` words from hardware FIFO `fifo` (`0..=3`).
    ///
    /// Caller MUST only invoke after `is_op_complete(...) == true`.
    fn pop_fifo_words(&mut self, fifo: u8, out: &mut [u32]) -> Result<(), CryptoError>;

    /// Zero the top 512 B stack area (`3584..4096`, words `896..1024`) of each halted core's
    /// 4 KiB BIO IMEM/SRAM bank in `core_mask` (`XAUD-01-M03`).
    ///
    /// Returns `true` iff all masked cores were confirmed halted and scrubbed (`Helium #97 MED-2`).
    /// Caller MUST invoke `stop_cores(core_mask)` first so `en_sync[core] == 0` (`bio_bdma.sv:1738`),
    /// and MUST invalidate any cached loaded program if a binary extends past byte `3584`.
    fn scrub_bio_stack_sram(&mut self, _core_mask: u8) -> bool {
        true
    }

    /// Zero the entire 4 KiB IMEM/SRAM bank (`0..4096`, words `0..1024`) of each halted core in
    /// `core_mask` (`XAUD-01-M03`), guaranteeing zero residual `d`/`k`/`k^-1` anywhere in BIO SRAM.
    ///
    /// Returns `true` iff all masked cores were confirmed halted and scrubbed (`Helium #97 MED-2`).
    /// Caller MUST invoke `stop_cores(core_mask)` first and invalidate cached program state so
    /// the next operation reloads IMEM cleanly.
    fn scrub_bio_full_sram(&mut self, core_mask: u8) -> bool {
        self.scrub_bio_stack_sram(core_mask)
    }

    /// Zero the unused stack tail (`start_word..BIO_IMEM_WORDS`) strictly above a loaded program
    /// image on a single halted core (`XAUD-01-M03` / `XAUD-04-07`), preserving instructions/tables
    /// at `0..start_word` for fast ~1 us same-program restarts.
    ///
    /// Returns `true` iff the core was confirmed halted and scrubbed (`Helium #97 MED-2`).
    fn scrub_core_imem_tail(&mut self, _core_idx: usize, _start_word: usize) -> bool {
        true
    }

    /// Batch-zero the unused stack tails (`start_words[i]..BIO_IMEM_WORDS`) for halted cores
    /// `0..start_words.len()` (`XAUD-01-M03` / `XAUD-04-07`), amortizing the halted check and fence.
    ///
    /// Returns `true` iff every core's tail scrub succeeded (`Helium #97 MED-2`).
    fn scrub_cores_imem_tails(&mut self, start_words: &[usize]) -> bool {
        let mut ok = true;
        for (core_idx, &start_word) in start_words.iter().enumerate() {
            if !self.scrub_core_imem_tail(core_idx, start_word) {
                ok = false;
            }
        }
        ok
    }
}

/// Generic internal BIO-BDMA transport core shared by [`MmioBioP256Transport`] (`MmioBioBus`)
/// and host unit tests verifying exact `SFR_CFGINFO` / `SFR_FLEVEL` CDC pacing (`LOW-10`).
pub(crate) struct MmioBioTransportCore<B: BioBus> {
    bus: B,
}

impl<B: BioBus> MmioBioTransportCore<B> {
    #[inline]
    pub(crate) const fn new(bus: B) -> Self {
        Self { bus }
    }

    #[cfg(test)]
    #[inline]
    pub(crate) fn bus(&self) -> &B {
        &self.bus
    }

    #[inline]
    fn fifo_level(&self, bank: usize) -> u8 {
        assert!(bank < 4);
        ((self.bus.read_sfr(offset::SFR_FLEVEL) >> (bank * 4)) & 0xF) as u8
    }

    /// Deterministic `pclk -> aclk -> pclk` CDC pacing after writing `SFR_CTRL`
    /// (`PRO-09-2`, `bio_bdma.sv:2357`).
    ///
    /// Per `bio_bdma.sv:2357`, `SFR_CTRL[11:4]` (`a_restart` / `a_reset`) always reads `0` on
    /// silicon, so polling `SFR_CTRL & 0x0FF0` is a dead poll. Four back-to-back APB reads of
    /// `SFR_CFGINFO` bracketed by `fence iorw, iorw` (matching `bio_core3_ghash.rs`) guarantee
    /// deterministic CDC settling before verifying `(SFR_CTRL & (cleared_mask | 0x0FF0)) == 0`.
    #[inline]
    fn ctrl_settle(&self, cleared_mask: u32) -> Result<u32, CryptoError> {
        let check_mask = (cleared_mask & 0x0F) | 0x0FF0;
        self.bus.fence();
        let _ = self.bus.read_sfr(offset::SFR_CFGINFO);
        let _ = self.bus.read_sfr(offset::SFR_CFGINFO);
        let _ = self.bus.read_sfr(offset::SFR_CFGINFO);
        let _ = self.bus.read_sfr(offset::SFR_CFGINFO);
        self.bus.fence();
        let ctrl = self.bus.read_sfr(offset::SFR_CTRL);
        if (ctrl & check_mask) == 0 {
            Ok(ctrl)
        } else {
            Err(CryptoError::HardwareFault)
        }
    }

    /// Space control/debug/clear APB CDC accesses by >= 6 `pclk` cycles (`3x SFR_CFGINFO`)
    /// so `a_restart`, `SFR_FIFO_CLR`, `SFR_EVENT_CLR`, and late `SFR_DBG` traps have settled.
    #[inline]
    fn cdc_pace(&self) {
        self.bus.fence();
        let _ = self.bus.read_sfr(offset::SFR_CFGINFO);
        let _ = self.bus.read_sfr(offset::SFR_CFGINFO);
        let _ = self.bus.read_sfr(offset::SFR_CFGINFO);
        self.bus.fence();
    }

    /// Space consecutive `SFR_TXF{k}` pushes by >= 4 `pclk` cycles (`2x SFR_CFGINFO` + fences;
    /// each APB read is >= 2 `pclk` SETUP+ACCESS, so the next `SFR_TXF{k}` pulse fires at >= 6
    /// `pclk`, strictly clearing LiteX `cdc_blinded.v:79-97`'s 3-`pclk` blind window, `XAUD-04-04`).
    #[inline]
    fn cdc_pace_push(&self) {
        self.bus.fence();
        let _ = self.bus.read_sfr(offset::SFR_CFGINFO);
        let _ = self.bus.read_sfr(offset::SFR_CFGINFO);
        self.bus.fence();
    }

    /// First half of `SFR_RXF{k}` pop CDC pacing (`1x SFR_CFGINFO` + fences, >= 2 `pclk`).
    /// Always paired immediately with `SFR_FLEVEL` decrement polling (>= 2 `pclk`), giving
    /// >= 4 `pclk` intervening APB reads (next `SFR_RXF{k}` pulse at >= 6 `pclk` > 3-`pclk`
    /// `cdc_blinded` blind window) plus causal proof that `fdout <= regfifo_rdata` latched.
    #[inline]
    fn cdc_pace_pop(&self) {
        self.bus.fence();
        let _ = self.bus.read_sfr(offset::SFR_CFGINFO);
        self.bus.fence();
    }

    /// Clear all 4 hardware FIFOs and all 24 inter-core event bits, wait for CDC settle, and
    /// confirm `SFR_FLEVEL == 0 && SFR_EVENT_STATUS[23:0] == 0` (`XAUD-04-04`).
    fn clear_fifos_and_events(&mut self) -> Result<(), CryptoError> {
        self.bus.write_sfr(offset::SFR_FIFO_CLR, 0x0F);
        self.bus.write_sfr(offset::SFR_EVENT_CLR, 0x00FF_FFFF);
        self.cdc_pace();

        for _ in 0..CDC_POLL_LIMIT {
            let flevel = self.bus.read_sfr(offset::SFR_FLEVEL) & 0xFFFF;
            let ev = self.bus.read_sfr(offset::SFR_EVENT_STATUS) & 0x00FF_FFFF;
            if flevel == 0 && ev == 0 {
                return Ok(());
            }
            if flevel != 0 {
                self.bus.write_sfr(offset::SFR_FIFO_CLR, 0x0F);
            }
            if ev != 0 {
                self.bus.write_sfr(offset::SFR_EVENT_CLR, 0x00FF_FFFF);
            }
            self.cdc_pace();
        }
        Err(CryptoError::HardwareFault)
    }

    fn halt_masked(&mut self, core_mask: u8) -> Result<u32, CryptoError> {
        let mask = (core_mask & 0x0F) as u32;
        let cur = self.bus.read_sfr(offset::SFR_CTRL);
        if (cur & (mask | 0x0FF0)) == 0 {
            return Ok(cur);
        }
        self.bus.write_sfr(offset::SFR_CTRL, (cur & 0x0F) & !mask);
        self.ctrl_settle(mask)
    }

    #[inline]
    fn scrub_core_imem_range_halted(&mut self, core: BioCore, start_word: usize) {
        let start = start_word.min(BIO_IMEM_WORDS);
        for word_idx in start..BIO_IMEM_WORDS {
            self.bus.write_imem_word(core, word_idx, 0);
        }
    }

    fn scrub_core_imem_range(&mut self, core: BioCore, start_word: usize) -> bool {
        // bio_bdma.sv:1738: ensure target core is halted & settled (`(SFR_CTRL & (bit | 0x0FF0)) == 0`)
        // before APB IMEM writes.
        if self.halt_masked(core.bit() as u8).is_err() {
            return false;
        }
        self.scrub_core_imem_range_halted(core, start_word);
        self.bus.fence();
        true
    }

    #[inline]
    fn any_secondary_trapped(&self, mask: u8) -> bool {
        for core in [BioCore::Core1, BioCore::Core2, BioCore::Core3] {
            if (mask & (core.bit() as u8)) != 0
                && (self.bus.read_sfr(offset::dbg_offset(core.index())) & SFR_DBG_TRAP_BIT) != 0
            {
                return true;
            }
        }
        false
    }

    #[inline]
    fn flevel_matches_exact(&self, expected_levels: [u8; 4]) -> bool {
        let expected = (expected_levels[0] as u32)
            | ((expected_levels[1] as u32) << 4)
            | ((expected_levels[2] as u32) << 8)
            | ((expected_levels[3] as u32) << 12);
        (self.bus.read_sfr(offset::SFR_FLEVEL) & 0xFFFF) == expected
    }
}

impl<B: BioBus> BioP256Transport for MmioBioTransportCore<B> {
    fn init(&mut self, core_mask: u8) -> Result<(), CryptoError> {
        let mask = core_mask & 0x0F;
        if mask == 0 {
            return Err(CryptoError::InvalidInput);
        }
        // `Helium #43 LOW-14`: Verify BIO-BDMA hardware presence & geometry before touching SFRs.
        if self.bus.read_sfr(offset::SFR_CFGINFO) != BIO_CFGINFO_EXPECTED {
            return Err(CryptoError::HardwareFault);
        }
        // `Helium #59 HIGH-01`: Preserve Core 3 when `core_mask` excludes bit 3 (`(mask & 0x08) == 0`)
        // AND Core 3 is already running (e.g., `StaticThreePlusOne` persistent Core 3 GHASH).
        // Core 3 GHASH uses 0 FIFOs and 0 events and has already locked `SFR_CONFIG = 0x300`,
        // DMA gutters, and DMA filter windows (`BLEP-002` / `R2-MED-01` / `R2-MED-02`).
        let cur_ctrl = self.bus.read_sfr(offset::SFR_CTRL);
        // `NEON23-P256-02` / `NEON27-P256-02`: Fail closed BEFORE touching any BIO SFR if any
        // unmasked core other than Core 3 (or any restart bit `[11:4]`) is active, regardless
        // of whether Core 3 is currently running.
        if (cur_ctrl & !0x08 & !(mask as u32)) != 0 {
            return Err(CryptoError::HardwareFault);
        }
        let preserve_core3 = (mask & 0x08) == 0 && (cur_ctrl & 0x08) != 0;
        if preserve_core3 {
            self.halt_masked(mask)?;
            // Fail closed if `SFR_CONFIG` is not already `0x300` (`BLEP-002` safe) while Core 3 runs.
            if self.bus.read_sfr(offset::SFR_CONFIG) != SFR_CONFIG_SAFE_ISOCHRONOUS {
                return Err(CryptoError::HardwareFault);
            }
        } else {
            // `R2-MED-01`: Halt ALL 4 cores before modifying global SFR_CONFIG, gutters,
            // or DMA filter windows so no sibling core (e.g., Core 3) is mid-DMA.
            self.halt_masked(0x0F)?;
            // BLEP-002: Keep memory & peripheral DMA filters ENABLED (bits 6 & 7 = 0).
            self.bus
                .write_sfr(offset::SFR_CONFIG, SFR_CONFIG_SAFE_ISOCHRONOUS);
            // BIO-02 / BLEP-003: Explicitly lock BIO DMA range filters & gutters (WRITE-ONLY).
            self.bus
                .write_sfr(offset::SFR_MEM_GUTTER_WO, DEFAULT_MEM_GUTTER_ADDR);
            self.bus
                .write_sfr(offset::SFR_PERI_GUTTER_WO, DEFAULT_PERI_GUTTER_ADDR);
            // `R2-MED-02`: Glitch-free window update order (`BOUNDS=0 -> fence -> BASE -> fence -> BOUNDS -> fence`).
            self.bus.write_sfr(offset::SFR_FILTER_BOUNDS_0_WO, 0);
            self.bus.fence();
            self.bus
                .write_sfr(offset::SFR_FILTER_BASE_0_WO, DEFAULT_FILTER_BASE_0);
            self.bus.fence();
            self.bus
                .write_sfr(offset::SFR_FILTER_BOUNDS_0_WO, DEFAULT_FILTER_BOUNDS_0);
            self.bus.fence();
            for i in 1..4 {
                self.bus.write_sfr(offset::filter_bounds_offset(i), 0);
                self.bus.fence();
                self.bus.write_sfr(offset::filter_base_offset(i), 0);
                self.bus.fence();
            }
        }
        // Clear extclock only for our cores (`xous-core#1039` safe).
        let ext = self.bus.read_sfr(offset::SFR_EXTCLOCK);
        self.bus
            .write_sfr(offset::SFR_EXTCLOCK, ext & !(mask as u32));
        for core in BioCore::ALL {
            if (mask & (core.bit() as u8)) != 0 {
                self.bus.write_sfr(offset::qdiv_offset(core.index()), 0);
            }
        }
        // `Helium #43 LOW-14`: Zero GPIO conditioning & BIO IRQ routing SFRs (parity with `BioController::init`),
        // touching ONLY `mask`-owned IRQ masks when preserving a live Core 3 (`Helium #59 HIGH-01`).
        if preserve_core3 {
            const CORE_IRQMASK_SFRS: [u32; 4] = [
                offset::SFR_IRQMASK_0,
                offset::SFR_IRQMASK_1,
                offset::SFR_IRQMASK_2,
                offset::SFR_IRQMASK_3,
            ];
            for core in BioCore::ALL {
                if (mask & (core.bit() as u8)) != 0 {
                    self.bus.write_sfr(CORE_IRQMASK_SFRS[core.index()], 0);
                }
            }
        } else {
            const ZERO_INIT_SFRS: &[u32] = &[
                offset::SFR_SYNC_BYPASS,
                offset::SFR_IO_OE_INV,
                offset::SFR_IO_O_INV,
                offset::SFR_IO_I_INV,
                offset::SFR_IRQMASK_0,
                offset::SFR_IRQMASK_1,
                offset::SFR_IRQMASK_2,
                offset::SFR_IRQMASK_3,
                offset::SFR_IRQ_EDGE,
            ];
            for &reg in ZERO_INIT_SFRS {
                self.bus.write_sfr(reg, 0);
            }
        }
        self.clear_fifos_and_events()?;
        Ok(())
    }

    fn load_program(&mut self, core_mask: u8, bins: &[&[u8]]) -> Result<(), CryptoError> {
        let mask = core_mask & 0x0F;
        if mask == 0 || (mask.count_ones() as usize) != bins.len() {
            return Err(CryptoError::InvalidInput);
        }
        if bins.iter().any(|b| b.is_empty() || b.len() > BIO_IMEM_BYTES) {
            return Err(CryptoError::InvalidInput);
        }
        // Halt target cores & wait for CDC settle before IMEM writes (`bio_bdma.sv:1738`).
        self.halt_masked(mask)?;

        let mut bin_idx = 0usize;
        for core in BioCore::ALL {
            if (mask & (core.bit() as u8)) == 0 {
                continue;
            }
            let bin = bins[bin_idx];
            bin_idx += 1;
            let full = bin.chunks_exact(4);
            let rem = full.remainder();
            let mut word_idx = 0usize;
            for c in full {
                self.bus
                    .write_imem_word(core, word_idx, u32::from_le_bytes([c[0], c[1], c[2], c[3]]));
                word_idx += 1;
            }
            if !rem.is_empty() {
                self.bus
                    .write_imem_word(core, word_idx, imem_word_from_bytes(rem));
            }
            self.bus.fence();
            // PRO-09-7: Full word-by-word IMEM readback verification, ending with a read of
            // word 0 so single-port `REGISTER_RAM` leaves word 0 latched (`dabao-sdk/bio.c:652`).
            let full = bin.chunks_exact(4);
            let rem = full.remainder();
            let mut ridx = 0usize;
            for c in full {
                let expected = u32::from_le_bytes([c[0], c[1], c[2], c[3]]);
                if self.bus.read_imem_word(core, ridx) != expected {
                    return Err(CryptoError::HardwareFault);
                }
                ridx += 1;
            }
            if !rem.is_empty()
                && self.bus.read_imem_word(core, ridx) != imem_word_from_bytes(rem)
            {
                return Err(CryptoError::HardwareFault);
            }
            if self.bus.read_imem_word(core, 0) != imem_word_from_bytes(&bin[..bin.len().min(4)]) {
                return Err(CryptoError::HardwareFault);
            }
        }
        self.bus.fence();
        Ok(())
    }

    #[inline(always)]
    fn restart_cores(&mut self, core_mask: u8) -> Result<(), CryptoError> {
        let mask = (core_mask & 0x0F) as u32;
        if mask == 0 {
            return Err(CryptoError::InvalidInput);
        }
        // PRO-09-2 / LOW-8: Halt & verify `(SFR_CTRL & (mask | 0x0FF0)) == 0` before restart.
        let ctrl = self.halt_masked(core_mask)?;
        let other = (ctrl & 0x0F) & !mask;
        let flevel = self.bus.read_sfr(offset::SFR_FLEVEL) & 0xFFFF;
        let ev = self.bus.read_sfr(offset::SFR_EVENT_STATUS) & 0x00FF_FFFF;
        if flevel != 0 || ev != 0 {
            self.clear_fifos_and_events()?;
        }
        // PRO-09-2: Dummy IMEM word-0 APB bridge latch for each restarting core (`bio.c:652`).
        for core in BioCore::ALL {
            if (mask & core.bit()) != 0 {
                let _ = self.bus.read_imem_word(core, 0);
            }
        }
        self.bus.fence();
        // Enable + restart + clkdiv_restart only the masked cores (preserving other cores).
        self.bus
            .write_sfr(offset::SFR_CTRL, other | mask | (mask << 4) | (mask << 8));
        // PRO-09-2 / LOW-8: Wait for `a_restart` CDC settle (3x SFR_CFGINFO) before host pushes FIFOs.
        let ctrl = self.ctrl_settle(0)?;
        if (ctrl & 0x0FF0) == 0 && (ctrl & mask) == mask {
            Ok(())
        } else {
            Err(CryptoError::HardwareFault)
        }
    }

    fn stop_cores(&mut self, core_mask: u8) {
        let _ = self.halt_masked(core_mask);
        let _ = self.clear_fifos_and_events();
    }

    #[inline(always)]
    fn push_fifo_words(&mut self, fifo: u8, words: &[u32; 8]) -> Result<(), CryptoError> {
        if fifo >= 4 {
            return Err(CryptoError::InvalidInput);
        }
        let bank = fifo as usize;
        let off = offset::txf_offset(bank);
        // PRO-09-6 + XAUD-04-04: Fast-path when the 8-word FIFO is already empty (all 8 words are
        // guaranteed to fit without 7 redundant `SFR_FLEVEL` reads) while preserving >= 4-`pclk`
        // `cdc_pace_push()` after every write so `cdc_blinded` (3-`pclk` window) never drops words.
        if self.fifo_level(bank) == 0 {
            for &w in words {
                self.bus.write_sfr(off, w);
                self.cdc_pace_push();
            }
            return Ok(());
        }
        for &w in words {
            let mut has_space = false;
            for _ in 0..CDC_POLL_LIMIT {
                if self.fifo_level(bank) < 8 {
                    has_space = true;
                    break;
                }
            }
            if !has_space {
                return Err(CryptoError::HardwareFault);
            }
            self.bus.write_sfr(off, w);
            self.cdc_pace_push();
        }
        Ok(())
    }

    fn is_op_complete(&mut self, expected_levels: [u8; 4]) -> bool {
        (self.bus.read_sfr(offset::SFR_DBG0) & SFR_DBG_TRAP_BIT) != 0
            && self.flevel_matches_exact(expected_levels)
    }

    fn is_early_trap_fault(&mut self, core_mask: u8, expected_levels: [u8; 4]) -> bool {
        let mask = core_mask & 0x0F;
        if mask == 0 {
            return false;
        }
        // XAUD-04-02: Secondary cores (1..=3) terminate in an infinite loop (`j .Lc{1,2,3}_done`)
        // and MUST NEVER trap; any trap on a secondary core in `core_mask` is an immediate fault.
        for core in [BioCore::Core1, BioCore::Core2, BioCore::Core3] {
            if (mask & (core.bit() as u8)) != 0
                && (self.bus.read_sfr(offset::dbg_offset(core.index())) & SFR_DBG_TRAP_BIT) != 0
            {
                return true;
            }
        }
        // Core 0 is the sole core that traps on completion (`SFR_DBG0[12] == 1`). If Core 0
        // trapped with mismatched FIFO levels, pace once across CDC to rule out 1-pclk skew.
        if (mask & (BioCore::Core0.bit() as u8)) != 0
            && (self.bus.read_sfr(offset::SFR_DBG0) & SFR_DBG_TRAP_BIT) != 0
            && !self.flevel_matches_exact(expected_levels)
        {
            self.cdc_pace();
            return !self.flevel_matches_exact(expected_levels);
        }
        false
    }

    #[inline(always)]
    fn poll_op_status(
        &mut self,
        core_mask: u8,
        expected_levels: [u8; 4],
        check_secondary: bool,
    ) -> Result<bool, CryptoError> {
        let dbg0 = self.bus.read_sfr(offset::SFR_DBG0);
        if (dbg0 & SFR_DBG_TRAP_BIT) != 0 {
            // `XAUD-04-02` / `W5C-M01`: Fail fast if any secondary core (1..=3) latched a trap.
            let mask = core_mask & 0x0F;
            if self.any_secondary_trapped(mask) {
                return Err(CryptoError::HardwareFault);
            }
            // `LOW-12`: Always pace across CDC and re-check `SFR_DBG1..3` AND `SFR_FLEVEL`
            // before returning `Ok(true)` so a late-arriving secondary trap cannot be missed.
            self.cdc_pace();
            if self.any_secondary_trapped(mask) || !self.flevel_matches_exact(expected_levels) {
                return Err(CryptoError::HardwareFault);
            }
            return Ok(true);
        }
        if check_secondary && self.any_secondary_trapped(core_mask & 0x0F) {
            return Err(CryptoError::HardwareFault);
        }
        Ok(false)
    }

    #[inline(always)]
    fn pop_fifo_words(&mut self, fifo: u8, out: &mut [u32]) -> Result<(), CryptoError> {
        if fifo >= 4 {
            return Err(CryptoError::InvalidInput);
        }
        let bank = fifo as usize;
        let mut prev_lvl = self.fifo_level(bank);
        if out.len() > 8 || prev_lvl < out.len() as u8 {
            return Err(CryptoError::HardwareFault);
        }
        let off = offset::rxf_offset(bank);
        // XAUD-04-04: Space consecutive `SFR_RXF{k}` pops with `cdc_pace_pop()` (`>= 2 pclk`)
        // plus mandatory `SFR_FLEVEL` decrement confirmation (`>= 2 pclk`, total >= 4 `pclk`
        // intervening reads -> next `SFR_RXF{k}` pulse at >= 6 `pclk` > 3-`pclk` `cdc_blinded`
        // blind window) so `fdout <= regfifo_rdata` (`bio_bdma.sv:433`) has causally latched.
        for slot in out.iter_mut() {
            if prev_lvl == 0 {
                return Err(CryptoError::HardwareFault);
            }
            *slot = self.bus.read_sfr(off);
            self.cdc_pace_pop();
            let mut decremented = false;
            for _ in 0..CDC_POLL_LIMIT {
                let cur_lvl = self.fifo_level(bank);
                if cur_lvl < prev_lvl {
                    prev_lvl = cur_lvl;
                    decremented = true;
                    break;
                }
            }
            if !decremented {
                return Err(CryptoError::HardwareFault);
            }
        }
        Ok(())
    }

    fn scrub_bio_stack_sram(&mut self, core_mask: u8) -> bool {
        // `LOW-7`: Delegate to full 4 KiB scrub (matching `BioLoaderAdapter`) so callers can
        // never corrupt live code extending past word 896 while leaving cache invalidation implied.
        self.scrub_bio_full_sram(core_mask)
    }

    fn scrub_bio_full_sram(&mut self, core_mask: u8) -> bool {
        let mask = core_mask & 0x0F;
        if mask == 0 {
            return true;
        }
        if self.halt_masked(mask).is_err() {
            return false;
        }
        for core in BioCore::ALL {
            if (mask & (core.bit() as u8)) != 0 {
                self.scrub_core_imem_range_halted(core, 0);
            }
        }
        self.bus.fence();
        true
    }

    fn scrub_core_imem_tail(&mut self, core_idx: usize, start_word: usize) -> bool {
        match BioCore::ALL.get(core_idx) {
            Some(&core) => self.scrub_core_imem_range(core, start_word),
            None => false,
        }
    }

    fn scrub_cores_imem_tails(&mut self, start_words: &[usize]) -> bool {
        let count = start_words.len().min(4);
        if count == 0 {
            return true;
        }
        let mask = ((1u32 << count) - 1) as u8;
        if self.halt_masked(mask).is_err() {
            return false;
        }
        for (core_idx, &start_word) in start_words[..count].iter().enumerate() {
            self.scrub_core_imem_range_halted(BioCore::ALL[core_idx], start_word);
        }
        self.bus.fence();
        true
    }
}

/// Direct bare-metal Baochip-1x MMIO implementation of [`BioP256Transport`] backed by
/// [`bao1x_bio_loader::MmioBioBus`] (enforcing `BLEP-002`, `BLEP-003`, bounds checks, and
/// RV32 `fence iorw, iorw`).
pub struct MmioBioP256Transport {
    inner: MmioBioTransportCore<MmioBioBus>,
}

impl MmioBioP256Transport {
    /// Create a hardware MMIO BIO transport at standard Baochip-1x addresses (`0x5012_4000`).
    ///
    /// # Safety
    /// Caller must ensure exclusive ownership of the masked BIO cores and FIFOs, and that the
    /// BIO-BDMA region (`0x5012_4000..0x5012_9000`) is mapped uncached and accessible.
    pub const unsafe fn new_hardware() -> Self {
        Self {
            // SAFETY: Caller guarantees exclusive ownership & valid BIO-BDMA MMIO mapping.
            inner: MmioBioTransportCore::new(unsafe { MmioBioBus::new_silicon() }),
        }
    }

    /// Create an MMIO BIO transport with custom virtual/remapped base addresses.
    ///
    /// # Safety
    /// `sfr_base` and `imem_bases` must point to valid mapped BIO-BDMA SFR and IMEM0..3 regions.
    pub const unsafe fn from_bases(sfr_base: usize, imem_bases: [usize; 4]) -> Self {
        Self {
            // SAFETY: Caller guarantees valid mapped SFR and IMEM0..3 regions.
            inner: MmioBioTransportCore::new(unsafe {
                MmioBioBus::from_raw_bases(sfr_base, imem_bases)
            }),
        }
    }
}

impl BioP256Transport for MmioBioP256Transport {
    fn init(&mut self, core_mask: u8) -> Result<(), CryptoError> {
        self.inner.init(core_mask)
    }

    fn load_program(&mut self, core_mask: u8, bins: &[&[u8]]) -> Result<(), CryptoError> {
        self.inner.load_program(core_mask, bins)
    }

    fn restart_cores(&mut self, core_mask: u8) -> Result<(), CryptoError> {
        self.inner.restart_cores(core_mask)
    }

    fn stop_cores(&mut self, core_mask: u8) {
        self.inner.stop_cores(core_mask)
    }

    fn push_fifo_words(&mut self, fifo: u8, words: &[u32; 8]) -> Result<(), CryptoError> {
        self.inner.push_fifo_words(fifo, words)
    }

    fn is_op_complete(&mut self, expected_levels: [u8; 4]) -> bool {
        self.inner.is_op_complete(expected_levels)
    }

    fn is_early_trap_fault(&mut self, core_mask: u8, expected_levels: [u8; 4]) -> bool {
        self.inner.is_early_trap_fault(core_mask, expected_levels)
    }

    #[cfg_attr(target_arch = "riscv32", unsafe(link_section = ".sram_hot"))]
    fn poll_op_status(
        &mut self,
        core_mask: u8,
        expected_levels: [u8; 4],
        check_secondary: bool,
    ) -> Result<bool, CryptoError> {
        self.inner
            .poll_op_status(core_mask, expected_levels, check_secondary)
    }

    fn pop_fifo_words(&mut self, fifo: u8, out: &mut [u32]) -> Result<(), CryptoError> {
        self.inner.pop_fifo_words(fifo, out)
    }

    fn scrub_bio_stack_sram(&mut self, core_mask: u8) -> bool {
        self.inner.scrub_bio_stack_sram(core_mask)
    }

    fn scrub_bio_full_sram(&mut self, core_mask: u8) -> bool {
        self.inner.scrub_bio_full_sram(core_mask)
    }

    fn scrub_core_imem_tail(&mut self, core_idx: usize, start_word: usize) -> bool {
        self.inner.scrub_core_imem_tail(core_idx, start_word)
    }

    fn scrub_cores_imem_tails(&mut self, start_words: &[usize]) -> bool {
        self.inner.scrub_cores_imem_tails(start_words)
    }
}

/// Deterministic `#![no_std]` mock implementing the exact 1/3/4-core BIO P-256 FIFO ABI.
///
/// Models configurable async hardware completion latency (`polls_until_ready`), IMEM load counts,
/// same-program restarts, and exact raw BIO output `(r, raw_s)` (WITHOUT low-S normalization, so
/// the host driver's low-S normalizer is genuinely exercised!).
pub struct MockBioP256Transport {
    polls_until_ready: u32,
    polls_remaining: u32,
    active_mask: u8,
    loaded_mask: u8,
    in_fifos: [[u32; 8]; 4],
    in_counts: [usize; 4],
    out_fifos: [[u32; 8]; 4],
    out_counts: [usize; 4],
    out_heads: [usize; 4],
    computed: bool,
    pub imem_loads: u32,
    pub restarts: u32,
    pub stops: u32,
    pub stack_scrubs: u32,
    pub full_scrubs: u32,
    pub tail_scrubs: u32,
    pub last_scrub_mask: u8,
    pub fail_scrub: bool,
}

fn le_words_to_scalar(words: &[u32; 8]) -> Scalar {
    let be = le_words_to_be_bytes(words);
    <Scalar as Reduce<U256>>::reduce_bytes((&be).into())
}

fn mul_base_x_be(k: Scalar) -> [u8; 32] {
    let r_pt = (ProjectivePoint::GENERATOR * k).to_affine();
    let encoded = r_pt.to_encoded_point(false);
    let mut rx_be = [0u8; 32];
    if let Some(x) = encoded.x() {
        rx_be.copy_from_slice(x);
    }
    rx_be
}

impl MockBioP256Transport {
    /// Construct a mock transport that reports `Pending` for `polls_until_ready` calls to
    /// `is_op_complete` before trapping and exposing output FIFOs.
    pub const fn new(polls_until_ready: u32) -> Self {
        Self {
            polls_until_ready,
            polls_remaining: 0,
            active_mask: 0,
            loaded_mask: 0,
            in_fifos: [[0; 8]; 4],
            in_counts: [0; 4],
            out_fifos: [[0; 8]; 4],
            out_counts: [0; 4],
            out_heads: [0; 4],
            computed: false,
            imem_loads: 0,
            restarts: 0,
            stops: 0,
            stack_scrubs: 0,
            full_scrubs: 0,
            tail_scrubs: 0,
            last_scrub_mask: 0,
            fail_scrub: false,
        }
    }

    fn clear_fifos(&mut self) {
        self.in_fifos = [[0; 8]; 4];
        self.in_counts = [0; 4];
        self.out_fifos = [[0; 8]; 4];
        self.out_counts = [0; 4];
        self.out_heads = [0; 4];
        self.computed = false;
    }

    fn execute_loaded_kernel(&mut self) {
        if self.computed {
            return;
        }
        self.computed = true;

        if self.active_mask == 0x07 {
            // Full 3-core ECDSA: FIFO0=k, FIFO1=d, FIFO2=z -> FIFO0=r, FIFO2=s, FIFO3=5 cycles.
            let k_sc = le_words_to_scalar(&self.in_fifos[0]);
            let d_sc = le_words_to_scalar(&self.in_fifos[1]);
            let z_sc = le_words_to_scalar(&self.in_fifos[2]);
            let rx_be = mul_base_x_be(k_sc);
            let r_sc = <Scalar as Reduce<U256>>::reduce_bytes((&rx_be).into());
            let k_inv = Option::<Scalar>::from(k_sc.invert()).unwrap_or(Scalar::ZERO);
            // Raw s = k^-1 * (z + r*d) mod n (intentionally NOT low-S normalized, matching BIO RTL!)
            let s_sc = k_inv * (z_sc + r_sc * d_sc);

            let r_out: [u8; 32] = r_sc.to_bytes().into();
            let s_out: [u8; 32] = s_sc.to_bytes().into();
            self.out_fifos[0] = be_bytes_to_le_words(&r_out);
            self.out_counts[0] = 8;
            self.out_fifos[2] = be_bytes_to_le_words(&s_out);
            self.out_counts[2] = 8;

            let cycles = [P256_3CORE_CYCLES, 1_766_715, 185_092, 2_059_771, 21_158];
            self.out_fifos[3][..5].copy_from_slice(&cycles);
            self.out_counts[3] = 5;
        }
    }
}

impl BioP256Transport for MockBioP256Transport {
    fn init(&mut self, core_mask: u8) -> Result<(), CryptoError> {
        if (core_mask & 0x0F) == 0 {
            return Err(CryptoError::InvalidInput);
        }
        self.active_mask = 0;
        self.clear_fifos();
        Ok(())
    }

    fn load_program(&mut self, core_mask: u8, bins: &[&[u8]]) -> Result<(), CryptoError> {
        let mask = core_mask & 0x0F;
        if mask == 0 || (mask.count_ones() as usize) != bins.len() {
            return Err(CryptoError::InvalidInput);
        }
        if bins.iter().any(|b| b.is_empty() || b.len() > BIO_IMEM_BYTES) {
            return Err(CryptoError::InvalidInput);
        }
        self.loaded_mask = mask;
        self.imem_loads = self.imem_loads.saturating_add(1);
        Ok(())
    }

    fn restart_cores(&mut self, core_mask: u8) -> Result<(), CryptoError> {
        let mask = core_mask & 0x0F;
        if mask == 0 || (self.loaded_mask & mask) != mask {
            return Err(CryptoError::HardwareFault);
        }
        self.clear_fifos();
        self.active_mask = mask;
        self.polls_remaining = self.polls_until_ready;
        self.restarts = self.restarts.saturating_add(1);
        Ok(())
    }

    fn stop_cores(&mut self, _core_mask: u8) {
        self.active_mask = 0;
        self.clear_fifos();
        self.stops = self.stops.saturating_add(1);
    }

    fn push_fifo_words(&mut self, fifo: u8, words: &[u32; 8]) -> Result<(), CryptoError> {
        if fifo >= 4 {
            return Err(CryptoError::InvalidInput);
        }
        self.in_fifos[fifo as usize] = *words;
        self.in_counts[fifo as usize] = 8;
        Ok(())
    }

    fn is_op_complete(&mut self, expected_levels: [u8; 4]) -> bool {
        if self.active_mask == 0 {
            return false;
        }
        if self.polls_remaining > 0 {
            self.polls_remaining -= 1;
            return false;
        }
        self.execute_loaded_kernel();
        expected_levels.iter().enumerate().all(|(bank, &need)| {
            self.out_counts[bank].saturating_sub(self.out_heads[bank]) == need as usize
        })
    }

    fn pop_fifo_words(&mut self, fifo: u8, out: &mut [u32]) -> Result<(), CryptoError> {
        if fifo >= 4 {
            return Err(CryptoError::InvalidInput);
        }
        let b = fifo as usize;
        for slot in out.iter_mut() {
            if self.out_heads[b] >= self.out_counts[b] {
                return Err(CryptoError::HardwareFault);
            }
            *slot = self.out_fifos[b][self.out_heads[b]];
            self.out_heads[b] += 1;
        }
        Ok(())
    }

    fn scrub_bio_stack_sram(&mut self, core_mask: u8) -> bool {
        self.stack_scrubs = self.stack_scrubs.saturating_add(1);
        self.last_scrub_mask = core_mask & 0x0F;
        !self.fail_scrub
    }

    fn scrub_bio_full_sram(&mut self, core_mask: u8) -> bool {
        self.full_scrubs = self.full_scrubs.saturating_add(1);
        self.last_scrub_mask = core_mask & 0x0F;
        if self.fail_scrub {
            return false;
        }
        self.loaded_mask &= !(core_mask & 0x0F);
        true
    }

    fn scrub_core_imem_tail(&mut self, core_idx: usize, _start_word: usize) -> bool {
        if core_idx < 4 {
            self.tail_scrubs = self.tail_scrubs.saturating_add(1);
            !self.fail_scrub
        } else {
            false
        }
    }
}
