//! Hardware BIO-BDMA DMA Range Filter, Gutter, and `SFR_CONFIG` Safety Layer.
//!
//! Enforces three critical Baochip-1x silicon security invariants:
//! 1. **`BLEP-002` (`bio_bdma.sv:1342, 1478`)**: `SFR_CONFIG[6]` (`DISABLE_FILTER_PERI`) is
//!    unconnected, and `SFR_CONFIG[7]` (`DISABLE_FILTER_MEM`) disables **BOTH** memory (`axim`)
//!    and peripheral (`ahbm`) DMA filters. Because BIO PicoRV32 cores bypass VexRiscv's Sv32 MMU,
//!    setting bit 7 exposes RRAM (`0x6000_0000`) and RRC (`0x4000_0000`) to permanent bricking.
//!    This module makes setting bit 7 or bit 6 impossible via safe APIs and rejects any raw
//!    `SFR_CONFIG` value with bits 6 or 7 set!
//! 2. **`BLEP-003` (`bio_bdma.sv:461-500`)**: `SFR_FILTER_BASE_0..3`, `SFR_FILTER_BOUNDS_0..3`,
//!    `SFR_MEM_GUTTER`, and `SFR_PERI_GUTTER` are **write-only** (absent from `apbx.prdata`
//!    OR-tree; reads return undefined garbage). [`DmaFilterShadow`] mirrors the exact hardware
//!    filter state in RAM so software never reads write-only SFRs.
//! 3. **Hardware `IFRAM0` Containment (`axil_filter`, `bio_bdma.sv:2547-2576`)**:
//!    Each window matches 4 KiB pages where:
//!    `addr[31:12] >= base && addr[31:12] < sat20(base + bounds)`.
//!    Any blocked AXI (`>= 0x6000_0000`) access is redirected to `SFR_MEM_GUTTER`; any blocked
//!    AHB (`0x4000_0000..0x5FFF_FFFF`) access is redirected to `SFR_PERI_GUTTER`.
//!    Default configuration whitelists **ONLY `IFRAM0`** (`0x5000_0000..0x5001_FFFF`), blocking
//!    RRAM (`0x6000_0000`), Main SRAM (`0x6100_0000`), USB `IFRAM1` (`0x5002_0000`), and all MMIO.

use crate::mailbox::{
    IFRAM0_GHASH_REGION_LEN, IFRAM0_INLINE_BUF_ADDR, IFRAM0_MAILBOX_ADDR, IFRAM0_PERI_GUTTER_ADDR,
};
use crate::regs::{
    BIO_ALL_MMIO_BASE, BIO_ALL_MMIO_END, ClockingMode, DEFAULT_MEM_GUTTER_ADDR, DMA_PAGE_SHIFT,
    IFRAM0_BASE, IFRAM0_BOOT1_UART_RESERVED, IFRAM0_END, IFRAM0_SAFE_LEN, IFRAM1_BASE, IFRAM1_END,
    MAIN_SRAM_BASE, MAIN_SRAM_END, RRAM_BASE, RRAM_IFR_END, RRC_MMIO_BASE, RRC_MMIO_END,
    SCE_MMIO_BASE, SCE_MMIO_END, SYSCTRL_MMIO_BASE, SYSCTRL_MMIO_END, USB_UDC_MMIO_BASE,
    USB_UDC_MMIO_END, config_bits,
};

/// Number of hardware DMA range filter windows in `bio_bdma.sv` (`FILTER_RANGES = 4`).
pub const NUM_FILTER_WINDOWS: usize = 4;

/// Maximum 20-bit page number / page count accepted by `SFR_FILTER_BASE/BOUNDS` (`DW = 20`).
pub const MAX_PAGE_FIELD: u32 = 0x000F_FFFF;

/// Errors returned by BIO controller, DMA filter validation, mailbox, or scheduler.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BioError {
    /// `SFR_CFGINFO` did not match expected Baochip-1x signature `0x1000_0408`.
    InvalidCfgInfo { observed: u32 },
    /// Attempted to set `SFR_CONFIG[7]` (`DISABLE_FILTER_MEM`) or `SFR_CONFIG[6]` (`BLEP-002`).
    FilterDisableBitForbidden { raw_config: u32 },
    /// Reserved bits above bit 9 (`raw & !0x3FF != 0`) set in `SFR_CONFIG` (`DW = 10`).
    InvalidSfrConfigReservedBits { raw_config: u32 },
    /// Filter window index `>= 4`.
    InvalidWindowIndex(usize),
    /// Filter byte range has length 0 or overflows 32-bit address space.
    InvalidFilterRange { addr: u32, len: u32 },
    /// Filter overlaps RRAM (`0x6000_0000..0x603F_FFFF`) or IFR (`0x6040_0000..0x6040_0FFF`).
    FilterOverlapsRram { start_page: u32, end_page: u32 },
    /// Filter overlaps Main SRAM (`0x6100_0000..0x611F_FFFF`) — forbidden under IFRAM0-only policy.
    FilterOverlapsMainSram { start_page: u32, end_page: u32 },
    /// Filter overlaps USB `IFRAM1` (`0x5002_0000..0x5003_FFFF`).
    FilterOverlapsIfram1 { start_page: u32, end_page: u32 },
    /// Filter overlaps critical MMIO (RRC, SCE, SYSCTRL/EVC/WDT, BIO_BDMA, or USB UDC).
    FilterOverlapsForbiddenMmio { start_page: u32, end_page: u32 },
    /// Filter lies outside `IFRAM0` (`0x5000_0000..0x5001_FFFF`).
    FilterOutsideIfram0 { start_page: u32, end_page: u32 },
    /// Gutter address is unaligned or points into RRAM / unsafe address space.
    InvalidGutterAddress { addr: u32, is_mem_gutter: bool },
    /// BIO program image is empty or exceeds 4,096 bytes (`1024` words).
    ProgramTooLarge { len_bytes: usize },
    /// BIO program image has an odd byte length (RV32IMC instructions are 16-bit or 32-bit aligned).
    ProgramOddLength { len_bytes: usize },
    /// BIO program image starts with `\x7fELF` (expected flat RV32IMC `.bin`, not an ELF binary).
    ProgramElfHeaderRejected,
    /// IMEM readback verification mismatch at `word_index`.
    ImemVerifyMismatch {
        core: u8,
        word_index: usize,
        expected: u32,
        observed: u32,
    },
    /// Timed out waiting for `SFR_CTRL` CDC self-clear (`bio_bdma.sv:2368`).
    CtrlSettleTimeout { ctrl_readback: u32 },
    /// Timed out waiting for `SFR_FLEVEL` / `SFR_EVENT_STATUS` to clear across CDC (`LOW-17`).
    ClearSettleTimeout { flevel: u32, event_status: u32 },
    /// Attempted to modify DMA filter windows while one or more BIO cores are running (`MED-2`).
    CoresRunning { running_mask: u8 },
    /// Hardware FIFO is full (push) or empty (pop).
    FifoFull,
    FifoEmpty,
    /// Requested mode has no registered image set in `ModeRegistry`.
    ModeNotRegistered,
    /// Mailbox command pointer or length violates whitelisted `IFRAM0` bounds or alignment.
    MailboxInvalidBuffer { addr: u32, len_bytes: u32 },
    /// Mailbox is currently busy processing a prior Core-3 job.
    MailboxBusy,
    /// Mailbox magic word mismatch (uninitialized or corrupted).
    MailboxBadMagic { observed: u32 },
    /// Shared IFRAM0 `cmd_seq` was unexpectedly modified relative to host-private `expected_seq`.
    MailboxSeqTampered { expected: u32, observed: u32 },
    /// Core 3 returned a non-zero error status in the mailbox.
    MailboxCoreError { status: u32 },
}

/// Validated `SFR_CONFIG` value guaranteeing `DISABLE_FILTER_MEM = 0` and `DISABLE_FILTER_PERI = 0`
/// (`BLEP-002`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SafeSfrConfig(u32);

impl SafeSfrConfig {
    /// Isochronous AXI-Lite CDC (`clocking_mode = 3`), DMA filters strictly ENABLED, no GPIO snap.
    pub const ISOCHRONOUS_FILTERED: Self =
        Self((ClockingMode::Isochronous as u32) << config_bits::CLOCKING_MODE_SHIFT);

    /// Validate a raw `SFR_CONFIG` word, rejecting ANY attempt to set bit 7 or bit 6 (`BLEP-002`),
    /// or reserved bits above bit 9 (`DW = 10` in `bio_bdma.sv:504`).
    pub const fn from_raw_checked(raw: u32) -> Result<Self, BioError> {
        if (raw & config_bits::FORBIDDEN_FILTER_DISABLE_MASK) != 0 {
            return Err(BioError::FilterDisableBitForbidden { raw_config: raw });
        }
        if (raw & !0x3FF) != 0 {
            return Err(BioError::InvalidSfrConfigReservedBits { raw_config: raw });
        }
        Ok(Self(raw))
    }

    /// Raw 32-bit register value safe to write to `SFR_CONFIG`.
    #[inline]
    pub const fn raw(self) -> u32 {
        self.0
    }

    /// Returns the configured [`ClockingMode`].
    #[inline]
    pub const fn clocking_mode(self) -> ClockingMode {
        match (self.0 >> config_bits::CLOCKING_MODE_SHIFT) & 0x3 {
            0 => ClockingMode::Asynchronous,
            1 => ClockingMode::Mechronous1,
            2 => ClockingMode::Mechronous2,
            _ => ClockingMode::Isochronous,
        }
    }
}

/// Hardware page-granularity DMA filter window (`SFR_FILTER_BASE_k` & `SFR_FILTER_BOUNDS_k`).
///
/// Per `bio_bdma.sv:2547-2551`, a BIO DMA access to byte address `addr` matches window `k` iff:
/// ```text
/// let page = addr >> 12;
/// page >= base_page && page < min(base_page + page_count, 0xF_FFFF)
/// ```
/// A window with `page_count == 0` is closed (matches nothing).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct DmaFilterWindow {
    /// 20-bit starting 4 KiB page number (`addr >> 12`).
    base_page: u32,
    /// 20-bit number of contiguous 4 KiB pages (`0` = disabled/closed).
    page_count: u32,
}

impl DmaFilterWindow {
    /// Disabled window (`base = 0, bounds = 0`) — blocks all addresses.
    pub const CLOSED: Self = Self {
        base_page: 0,
        page_count: 0,
    };

    /// Safe `IFRAM0` excluding the top 4 KiB `boot1` UART TX DMA page
    /// (`0x5000_0000..0x5001_EFFF`, 31 pages = 124 KiB).
    pub const SAFE_IFRAM0: Self = Self {
        base_page: IFRAM0_BASE >> DMA_PAGE_SHIFT,       // 0x50000
        page_count: IFRAM0_SAFE_LEN >> DMA_PAGE_SHIFT,  // 31 pages (0x1F)
    };

    /// Build a strictly validated `IFRAM0`-only DMA window from a byte range `[addr, addr + len)`.
    ///
    /// Rounds outward to enclosing 4 KiB pages (matching hardware `axil_filter` granularity) and
    /// verifies that the resulting rounded page span lies **strictly inside safe `IFRAM0`
    /// (`0x5000_0000..0x5001_EFFF`, excluding Page 31 `boot1` UART TX DMA `0x5001_F000`)**,
    /// explicitly rejecting any overlap with:
    /// - RRAM & IFR (`0x6000_0000..0x6040_0FFF`)
    /// - Main SRAM (`0x6100_0000..0x611F_FFFF`)
    /// - USB `IFRAM1` (`0x5002_0000..0x5003_FFFF`)
    /// - Page 31 `boot1` UART TX DMA (`0x5001_F000..0x5001_FFFF`, unless explicitly opted in via
    ///   [`Self::new_ifram0_range_allow_boot1_uart`])
    /// - Forbidden MMIO (RRC `0x4000_0000`, SCE `0x4002_0000`, SYSCTRL/EVC `0x4004_0000`,
    ///   BIO_BDMA `0x5012_4000`, USB UDC `0x5020_2000`)
    /// - Anything else outside `IFRAM0`!
    pub const fn new_ifram0_range(addr: u32, len: u32) -> Result<Self, BioError> {
        Self::new_ifram0_range_inner(addr, len, false)
    }

    /// Explicit opt-in variant of [`Self::new_ifram0_range`] that also allows Page 31
    /// (`0x5001_F000..0x5001_FFFF`, `boot1` UART TX DMA) when UART DMA is known inactive.
    pub const fn new_ifram0_range_allow_boot1_uart(addr: u32, len: u32) -> Result<Self, BioError> {
        Self::new_ifram0_range_inner(addr, len, true)
    }

    const fn new_ifram0_range_inner(
        addr: u32,
        len: u32,
        allow_boot1_uart: bool,
    ) -> Result<Self, BioError> {
        if len == 0 {
            return Err(BioError::InvalidFilterRange { addr, len });
        }
        let Some(last_byte) = addr.checked_add(len - 1) else {
            return Err(BioError::InvalidFilterRange { addr, len });
        };

        let start_page = addr >> DMA_PAGE_SHIFT;
        let last_page = last_byte >> DMA_PAGE_SHIFT;
        let end_page = last_page + 1; // exclusive, safe since last_page <= 0xF_FFFF

        Self::from_pages_ifram0_inner(start_page, end_page - start_page, allow_boot1_uart)
    }

    /// Build a strictly validated `IFRAM0`-only window directly from `(base_page, page_count)`,
    /// rejecting Page 31 (`0x5001_F000`, `boot1` UART TX DMA) by default (`LOW-18`).
    pub const fn from_pages_ifram0(base_page: u32, page_count: u32) -> Result<Self, BioError> {
        Self::from_pages_ifram0_inner(base_page, page_count, false)
    }

    /// Explicit opt-in variant of [`Self::from_pages_ifram0`] that allows Page 31 (`0x5001_F000`).
    pub const fn from_pages_ifram0_allow_boot1_uart(
        base_page: u32,
        page_count: u32,
    ) -> Result<Self, BioError> {
        Self::from_pages_ifram0_inner(base_page, page_count, true)
    }

    const fn from_pages_ifram0_inner(
        base_page: u32,
        page_count: u32,
        allow_boot1_uart: bool,
    ) -> Result<Self, BioError> {
        const FORBIDDEN_MMIO: [(u32, u32); 5] = [
            (RRC_MMIO_BASE, RRC_MMIO_END),
            (SCE_MMIO_BASE, SCE_MMIO_END),
            (SYSCTRL_MMIO_BASE, SYSCTRL_MMIO_END),
            (BIO_ALL_MMIO_BASE, BIO_ALL_MMIO_END),
            (USB_UDC_MMIO_BASE, USB_UDC_MMIO_END),
        ];

        if page_count == 0 {
            return Ok(Self::CLOSED);
        }
        if base_page > MAX_PAGE_FIELD
            || page_count > MAX_PAGE_FIELD
            || base_page + page_count > MAX_PAGE_FIELD + 1
        {
            return Err(BioError::InvalidFilterRange {
                addr: base_page.wrapping_shl(DMA_PAGE_SHIFT),
                len: page_count.wrapping_shl(DMA_PAGE_SHIFT),
            });
        }
        let end_page = base_page + page_count;

        // Check specific high-severity forbidden regions first for crisp diagnostics.
        if overlaps_region(base_page, end_page, RRAM_BASE, RRAM_IFR_END) {
            return Err(BioError::FilterOverlapsRram {
                start_page: base_page,
                end_page,
            });
        }
        if overlaps_region(base_page, end_page, MAIN_SRAM_BASE, MAIN_SRAM_END) {
            return Err(BioError::FilterOverlapsMainSram {
                start_page: base_page,
                end_page,
            });
        }
        if overlaps_region(base_page, end_page, IFRAM1_BASE, IFRAM1_END) {
            return Err(BioError::FilterOverlapsIfram1 {
                start_page: base_page,
                end_page,
            });
        }
        let mut i = 0;
        while i < FORBIDDEN_MMIO.len() {
            let (lo, hi) = FORBIDDEN_MMIO[i];
            if overlaps_region(base_page, end_page, lo, hi) {
                return Err(BioError::FilterOverlapsForbiddenMmio {
                    start_page: base_page,
                    end_page,
                });
            }
            i += 1;
        }

        let max_end_page = if allow_boot1_uart {
            IFRAM0_END >> DMA_PAGE_SHIFT
        } else {
            IFRAM0_BOOT1_UART_RESERVED >> DMA_PAGE_SHIFT
        };
        if base_page < (IFRAM0_BASE >> DMA_PAGE_SHIFT) || end_page > max_end_page {
            return Err(BioError::FilterOutsideIfram0 {
                start_page: base_page,
                end_page,
            });
        }

        Ok(Self {
            base_page,
            page_count,
        })
    }

    /// Raw 20-bit value written to `SFR_FILTER_BASE_k`.
    #[inline]
    pub const fn base_page(self) -> u32 {
        self.base_page
    }

    /// Raw 20-bit value written to `SFR_FILTER_BOUNDS_k` (page count, matching `bio_bdma.sv:2547`).
    #[inline]
    pub const fn page_count(self) -> u32 {
        self.page_count
    }

    /// Exact software mirror of `axil_filter` (`bio_bdma.sv:2547-2551`) for byte address `addr`.
    #[inline]
    pub const fn allows_addr(self, addr: u32) -> bool {
        if self.page_count == 0 {
            return false;
        }
        let page = addr >> DMA_PAGE_SHIFT;
        let unchecked = self.base_page + self.page_count;
        let bounds = if unchecked > MAX_PAGE_FIELD {
            MAX_PAGE_FIELD
        } else {
            unchecked
        };
        page >= self.base_page && page < bounds
    }
}

/// Validated AXI (`mem_gutter`) and AHB (`peri_gutter`) fallback addresses for blocked BIO DMA.
///
/// Per `bio_bdma.sv:2562, 2576`, blocked writes/reads are redirected to these exact addresses!
/// - `mem_gutter` MUST be 4-byte aligned inside Main SRAM (`0x6100_0000..0x611F_FFFC`), NEVER RRAM!
/// - `peri_gutter` MUST be 4-byte aligned inside safe `IFRAM0` at either the dedicated
///   `IframMailbox::peri_gutter_sink` (`0x5000_004C`) or `0x5000_0050..=0x5001_EFFC`,
///   NEVER overlapping the `IframMailbox` control/key/tag/telemetry fields (`0x5000_0000..0x5000_004B`),
///   Page 31 `boot1` UART DMA (`>= 0x5001_F000`), RRC, USB, or `IFRAM1` (`LOW-18` / `BIO-44-L2`)!
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct GutterConfig {
    mem_gutter: u32,
    peri_gutter: u32,
}

impl GutterConfig {
    /// First safe `IFRAM0` word after active `IframMailbox` header & telemetry fields (`0x5000_0050`).
    /// Protects `0x5000_0000..0x5000_004B` (`magic`..`jobs_completed`, `BIO-44-L2`).
    const MAILBOX_ACTIVE_FIELDS_END: u32 = IFRAM0_BASE + 0x50;
    /// Exclusive end of the reserved mailbox + inline + 16 KiB GHASH DMA staging region (`0x5000_5000`).
    const GHASH_DMA_REGION_END: u32 = IFRAM0_MAILBOX_ADDR + IFRAM0_GHASH_REGION_LEN;

    /// Validate custom AXI and AHB gutter addresses.
    ///
    /// Rejects `peri_gutter` overlapping active mailbox fields (`0x5000_0000..0x5000_004B`),
    /// the inline/bulk GHASH DMA buffers (`0x5000_0080..0x5000_5000`, Audit #67 LOW), or
    /// Page 31 `boot1` UART TX DMA (`>= 0x5001_F000`).
    pub const fn new(mem_gutter: u32, peri_gutter: u32) -> Result<Self, BioError> {
        if (mem_gutter & 3) != 0 || mem_gutter < MAIN_SRAM_BASE || mem_gutter > MAIN_SRAM_END - 4 {
            return Err(BioError::InvalidGutterAddress {
                addr: mem_gutter,
                is_mem_gutter: true,
            });
        }
        let in_ghash_bufs =
            peri_gutter >= IFRAM0_INLINE_BUF_ADDR && peri_gutter < Self::GHASH_DMA_REGION_END;
        let peri_ok = (peri_gutter & 3) == 0
            && (peri_gutter == IFRAM0_PERI_GUTTER_ADDR
                || peri_gutter >= Self::MAILBOX_ACTIVE_FIELDS_END)
            && !in_ghash_bufs
            && peri_gutter <= IFRAM0_BOOT1_UART_RESERVED - 4;
        if !peri_ok {
            return Err(BioError::InvalidGutterAddress {
                addr: peri_gutter,
                is_mem_gutter: false,
            });
        }
        Ok(Self {
            mem_gutter,
            peri_gutter,
        })
    }

    /// Default safe gutters:
    /// - `mem_gutter = 0x611F_FFFC` (top 4 bytes of SRAM1 — strictly out of RRAM)
    /// - `peri_gutter = 0x5000_004C` (`IframMailbox::peri_gutter_sink` inside `IFRAM0` page 0)
    pub const fn default_for_mailbox(peri_gutter_addr: u32) -> Result<Self, BioError> {
        Self::new(DEFAULT_MEM_GUTTER_ADDR, peri_gutter_addr)
    }

    #[inline]
    pub const fn mem_gutter(self) -> u32 {
        self.mem_gutter
    }

    #[inline]
    pub const fn peri_gutter(self) -> u32 {
        self.peri_gutter
    }
}

/// Complete RAM shadow state of write-only BIO DMA filter SFRs (`BLEP-003`).
///
/// Hardware registers `SFR_FILTER_BASE/BOUNDS[0..3]`, `SFR_MEM_GUTTER`, and `SFR_PERI_GUTTER`
/// cannot be read back on silicon (`bio_bdma.sv:461-500`). `BioController` keeps this shadow
/// struct strictly synchronized on every write.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DmaFilterShadow {
    pub config: SafeSfrConfig,
    pub windows: [DmaFilterWindow; NUM_FILTER_WINDOWS],
    pub gutters: GutterConfig,
}

impl DmaFilterShadow {
    const fn single_window(win: DmaFilterWindow, peri_gutter_addr: u32) -> Result<Self, BioError> {
        let gutters = match GutterConfig::default_for_mailbox(peri_gutter_addr) {
            Ok(g) => g,
            Err(e) => return Err(e),
        };
        Ok(Self {
            config: SafeSfrConfig::ISOCHRONOUS_FILTERED,
            windows: [
                win,
                DmaFilterWindow::CLOSED,
                DmaFilterWindow::CLOSED,
                DmaFilterWindow::CLOSED,
            ],
            gutters,
        })
    }

    /// Default Baochip-1x `bao-httpd` security profile:
    /// - `SFR_CONFIG`: `CLOCKING_MODE = 3` (Isochronous), `DISABLE_FILTER_MEM = 0`, `DISABLE_FILTER_PERI = 0`
    /// - Window 0: `IFRAM0` (`0x5000_0000..0x5001_EFFF`, 31 pages = 124 KiB, preserving `boot1` UART page)
    /// - Windows 1..3: CLOSED (`0, 0`)
    /// - `mem_gutter = 0x611F_FFFC`, `peri_gutter = peri_gutter_addr` (inside `IFRAM0`)
    pub const fn ifram0_safe_default(peri_gutter_addr: u32) -> Result<Self, BioError> {
        Self::single_window(DmaFilterWindow::SAFE_IFRAM0, peri_gutter_addr)
    }

    /// Least-privilege `IFRAM0` sub-range profile (e.g., only the 20 KiB mailbox + GHASH buffer
    /// pages `0x5000_0000..0x5000_4FFF`), leaving the rest of `IFRAM0` hardware-protected even from
    /// a compromised BIO core!
    pub const fn ifram0_subrange(
        addr: u32,
        len: u32,
        peri_gutter_addr: u32,
    ) -> Result<Self, BioError> {
        let win = match DmaFilterWindow::new_ifram0_range(addr, len) {
            Ok(w) => w,
            Err(e) => return Err(e),
        };
        Self::single_window(win, peri_gutter_addr)
    }

    /// Returns `true` iff any active window permits BIO DMA access to `addr`.
    pub fn allows_addr(&self, addr: u32) -> bool {
        self.windows.iter().any(|w| w.allows_addr(addr))
    }

    /// Returns `true` iff the entire byte range `[addr, addr + len)` is permitted by active windows.
    /// Handles ranges spanning multiple contiguous whitelisted pages/windows.
    pub fn allows_byte_range(&self, addr: u32, len: u32) -> bool {
        if len == 0 {
            return false;
        }
        let Some(last) = addr.checked_add(len - 1) else {
            return false;
        };
        let start_page = addr >> DMA_PAGE_SHIFT;
        let end_page = last >> DMA_PAGE_SHIFT;
        // O(1) single-window fast path (100% of contiguous IFRAM0 DMA stripes; avoids 4-window
        // loop unswitching bloat in `IframMailboxHandle::submit_oneshot`, `Neon #41 Q1 Rank 4`).
        for w in &self.windows {
            if w.page_count != 0
                && start_page >= w.base_page
                && end_page < w.base_page + w.page_count
            {
                return true;
            }
        }
        Self::allows_pages_multi_window(&self.windows, start_page, end_page)
    }

    #[cold]
    #[inline(never)]
    fn allows_pages_multi_window(
        windows: &[DmaFilterWindow; NUM_FILTER_WINDOWS],
        start_page: u32,
        end_page: u32,
    ) -> bool {
        (start_page..=end_page).all(|p| {
            let a = p << DMA_PAGE_SHIFT;
            windows.iter().any(|w| w.allows_addr(a))
        })
    }

    /// Software model of `axil_filter` (`bio_bdma.sv:2562, 2576`): returns the effective bus
    /// address that hardware emits for a BIO DMA transaction to `addr`.
    pub fn resolve_dma_addr(&self, addr: u32) -> u32 {
        if self.allows_addr(addr) {
            addr
        } else if addr >= RRAM_BASE {
            self.gutters.mem_gutter()
        } else {
            self.gutters.peri_gutter()
        }
    }
}

#[inline]
const fn overlaps_region(base_page: u32, end_page: u32, addr_base: u32, addr_end: u32) -> bool {
    base_page < (addr_end >> DMA_PAGE_SHIFT) && (addr_base >> DMA_PAGE_SHIFT) < end_page
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sfr_config_from_raw_checked_rejects_reserved_high_bits() {
        for bad in [0x400u32, 0x800, 0xFFFF_FC00, 0x1_0300, 0x8000_0300] {
            assert_eq!(
                SafeSfrConfig::from_raw_checked(bad),
                Err(BioError::InvalidSfrConfigReservedBits { raw_config: bad })
            );
        }
        // Filter-disable bits still take priority over reserved bits if both are set.
        assert_eq!(
            SafeSfrConfig::from_raw_checked(0x480),
            Err(BioError::FilterDisableBitForbidden { raw_config: 0x480 })
        );
        // Valid 10-bit values without bits 6/7 succeed unchanged.
        assert_eq!(SafeSfrConfig::from_raw_checked(0x33F).unwrap().raw(), 0x33F);
    }

    #[test]
    fn gutter_config_rejects_mailbox_telemetry_and_ghash_dma_buffers() {
        for bad in [
            IFRAM0_BASE + 0x40,
            IFRAM0_BASE + 0x44,
            IFRAM0_BASE + 0x48,
            // Audit #67 LOW: reject inline + 16 KiB bulk GHASH DMA buffer span `0x5000_0080..0x5000_5000`!
            IFRAM0_INLINE_BUF_ADDR,
            IFRAM0_BASE + 0x1000,
            IFRAM0_BASE + 0x4FFC,
        ] {
            assert_eq!(
                GutterConfig::new(DEFAULT_MEM_GUTTER_ADDR, bad),
                Err(BioError::InvalidGutterAddress {
                    addr: bad,
                    is_mem_gutter: false,
                })
            );
        }
        assert!(GutterConfig::new(DEFAULT_MEM_GUTTER_ADDR, IFRAM0_PERI_GUTTER_ADDR).is_ok());
        assert!(GutterConfig::new(DEFAULT_MEM_GUTTER_ADDR, IFRAM0_BASE + 0x50).is_ok());
        assert!(GutterConfig::new(DEFAULT_MEM_GUTTER_ADDR, IFRAM0_BASE + 0x5000).is_ok());
    }
}
