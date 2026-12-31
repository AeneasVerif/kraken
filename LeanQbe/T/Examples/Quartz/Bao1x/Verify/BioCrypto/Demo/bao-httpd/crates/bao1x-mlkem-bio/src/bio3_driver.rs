//! Production Baochip-1x 3-Core `2K+1P` Autonomous BIO Hardware Driver for FIPS 203
//! ML-KEM-768 `Encaps` (`baoweb_2k1p_768_c{0,1,2}.bin`) — **ZERO Host Keccak**,
//! strictly preserving persistent Core 3 Shoup GHASH!
//!
//! ## Architecture (`2K+1P` Autonomous 3-Core Pipeline, 3-Slot In-Place Reuse)
//! - **Core 0 (`K0`, `FIFO0/x16`, `ev[24]`)**: Bit-interleaved Keccak-f[1600] (`KOP_H_THEN_G`,
//!   `PRF_cached(0,1,2,3)` strictly before first `SampleNTT`, then `SampleNTT(1,0)`,
//!   `PRF_explicit(4,6)`, `SampleNTT(2,1)`, `PRF_explicit(5)` — immune to `2K1P-K0-SEED-ALIAS`!).
//! - **Core 1 (`K1`, `FIFO1/x17`, `ev[26]`)**: Bit-interleaved Keccak-f[1600] running pure
//!   `SampleNTT`: `(0,0),(0,1),(1,2)` -> `slots[0..3]` (tracked by a 3-bit `slot_rdy` mask so
//!   `K0` & `P` start Row 0 immediately without waiting for `A[1,2]`), then 100% direct streaming
//!   `(0,2),(1,1),(2,2),(2,0)` -> `P`!
//! - **Core 2 (`P`,  `FIFO2/x18`, `ev[28]`)**: Full ML-KEM-768 polynomial engine (`CBD_2`,
//!   512 B SWAR Plantard NTT/INTT, `BMAC` direct from `K0`/`K1`/Host, zero-`caddq` `Compress_{10,4}`,
//!   `Decompress_1`).
//! - **Core 3 (`FIFO3/x19`)**: **100% UNTOUCHED** (persistent `IFRAM0`-DMA Shoup GHASH).
//!
//! ## Hardware Invariants Enforced (`bio_bdma.sv` & `SA-11` / `XAUD` / Neon #17–#31)
//! - **Strict Core 3 & FIFO 3 Isolation (`MLKEM-17-H01`)**: ONLY touches Cores `0, 1, 2`
//!   (`mask = 0x07`), `FIFO0..2`, `SFR_EVENT_CLR = 0x3F`, `SFR_ELEVEL[23:0]` / `SFR_ETYPE` slots
//!   `0, 2, 4` (`ev[24, 26, 28]`), `SFR_EXTCLOCK[2:0]`, `SFR_QDIV0..2`, `SFR_DBG0..2`, `IMEM0..2`.
//! - **`2K1P-K0-SEED-ALIAS` Immunity (`Neon #31`)**: `baoweb_2k1p_768_c0.S`'s `K_OUT_BUF`
//!   (`460..972(sp)`) overlaps `K_SEED_BUF` (`940..972(sp)`) on 512 B `KOP_SAMPLE_NTT` outputs;
//!   this driver uses cached `K_CACHED_SEED_FLAG` ONLY on `PRF(0..3)` BEFORE `K0`'s first
//!   `SampleNTT`, and passes explicit `r_seed || nonce` (`33 B`) on all subsequent PRFs (`4, 6, 5`).
//! - **Shared Bidirectional `regfifo[0..2]` Causal Turnaround (`MLKEM-17-C01`)**:
//!   - Every Host -> Core -> Host (or Host -> `K` -> `P`) command splits out its final input word:
//!     pushes `0..N-1`, CDC-paces, waits `SFR_FLEVEL == 0`, pushes word `N-1` (`lvl <= 1`), and
//!     waits causally for `SFR_FLEVEL >= 2` (mathematically proving output mode since every burst is
//!     `>= 16` words!).
//!   - After every direct `K -> P` stream, before issuing `K`'s next command, polls
//!     `fifo_level(K) == 0 && (dbg_pc(K) == K_IDLE_PC)` (`0x000c`) + `cdc_pace()`, mathematically
//!     proving `K` drained all words, exited `.Lwait_fifo_empty`, and is stalled in `.Lcmd_loop`!
//! - **Early Host-Side CT `validate_ek` (`MLKEM-17-L03`)**: Validates FIPS 203 §7.2 `ek` length &
//!   modulus (`< 3329`) in constant time BEFORE touching BIO MMIO (~15 us reject on bad `ek`).
//! - **`BLEP-002` / `BLEP-003` / `NEON29-H01` / `MED-03` / `XAUD-04-04`**: Fail-closed `SFR_CFGINFO`,
//!   `SFR_CONFIG`, `(SFR_CTRL & 0x0777) == 0`, PC-stationary halt, full `IMEM0..2` scrub, and
//!   non-unrolled `#[inline(never)]` volatile zeroize of `slots[0..3]` + `r_seed` (`1,568 B`) on
//!   every exit & [`Drop`].

use core::mem::ManuallyDrop;

use bao1x_bio_loader::{
    BIO_CFGINFO_EXPECTED, BIO_IMEM_WORDS, BioBus, BioCore, MmioBioBus, config_bits, offset,
};
use zeroize::Zeroize;

use crate::blobs::{BAOWEB_2K1P_768_BINS, BAOWEB_2K1P_768_STACK_BYTES};
use crate::{MLKEM768_CT_LEN, MLKEM768_SS_LEN, MlkemError};

/// Starting IMEM word index of each core's statically bounded peak stack
/// (`BIO_IMEM_WORDS - BAOWEB_2K1P_768_STACK_BYTES[c] / 4`). The `173` gap words
/// `[image_end .. stack_start]` are zeroed on cold `load_imem_012()` and never written.
const WARM_STACK_START_WORDS: [usize; 3] = [
    BIO_IMEM_WORDS - BAOWEB_2K1P_768_STACK_BYTES[0] / 4,
    BIO_IMEM_WORDS - BAOWEB_2K1P_768_STACK_BYTES[1] / 4,
    BIO_IMEM_WORDS - BAOWEB_2K1P_768_STACK_BYTES[2] / 4,
];

const _: () = {
    let mut c = 0;
    while c < 3 {
        assert!(BAOWEB_2K1P_768_STACK_BYTES[c] % 4 == 0);
        let image_words = BAOWEB_2K1P_768_BINS[c].len() / 4;
        assert!(
            image_words <= WARM_STACK_START_WORDS[c],
            "BIO ML-KEM image overlaps peak stack scrub range"
        );
        c += 1;
    }
};

/// Silicon-verified BIO-BDMA SFR offsets for FIFO level event configuration (`bio_bdma.sv:522-529`).
pub mod regs {
    /// Hardware FIFO event threshold levels (RW, 32-bit): 8 × 4-bit nibbles `fifo_event_level[7..0]`.
    pub const SFR_ELEVEL: u32 = 0x30;

    /// Hardware FIFO event comparator masks (RW, 24-bit):
    /// `[7:0] = lt_mask`, `[15:8] = eq_mask`, `[23:16] = gt_mask`.
    pub const SFR_ETYPE: u32 = 0x34;
}

/// Exact command encodings for `baoweb_2k1p_768_c{0,1,2}.bin` (`HOST_PROTOCOL.md`).
pub mod opcodes {
    // --- Keccak Cores K0 (Core 0 / FIFO0) & K1 (Core 1 / FIFO1) ---
    pub const KOP_SHAKE256: u32 = 2;
    pub const KOP_SAMPLE_NTT: u32 = 3;
    /// Core 0 (`K0`) ONLY: fused `H(ek)` then `G(m || H(ek))`; caches `r_seed` in `K_SEED_BUF`.
    pub const KOP_H_THEN_G: u32 = 4;
    /// Fail-closed halt: scrubs `K_SEED_BUF` + `x5..x15, x26` and traps `.word 0x00000000`.
    pub const KOP_HALT: u32 = 7;

    /// Bit 13 of `in_bytes` for `KOP_SHAKE256`: absorb cached `K_SEED_BUF || (in_bytes & 0xFF)`
    /// with 0 host input words! MUST ONLY be used on `K0` BEFORE `K0`'s first `KOP_SAMPLE_NTT`
    /// (`2K1P-K0-SEED-ALIAS`).
    pub const K_CACHED_SEED_FLAG: u32 = 0x2000;

    /// Encode a 32-bit command word for Keccak cores `K0` (`FIFO0`) & `K1` (`FIFO1`).
    #[inline(always)]
    pub const fn kcmd(op: u32, in_bytes: u32, out_words: u32) -> u32 {
        (op & 0x7) | ((in_bytes & 0x3FFF) << 3) | ((out_words & 0x7FFF) << 17)
    }

    // --- Poly Engine P (Core 2 / FIFO2) ---
    pub const PCMD_LOAD: u32 = 0;
    pub const PCMD_STORE: u32 = 1;
    pub const PCMD_CBD: u32 = 2;
    pub const PCMD_NTT: u32 = 4;
    pub const PCMD_INTT: u32 = 5;
    pub const PCMD_BMAC: u32 = 6;
    pub const PCMD_ENC_COMP: u32 = 7;
    pub const PCMD_DEC_DECOMP: u32 = 8;
    /// Fail-closed halt: scrubs `x5..x15, x26` and traps `.word 0x00000000`.
    pub const PCMD_HALT: u32 = 15;

    pub const KIND_D1: u32 = 0;
    pub const KIND_DV: u32 = 1;
    pub const KIND_DU: u32 = 2;

    /// Encode a 32-bit command word for Poly engine `P` (`Core 2` / `FIFO2`).
    #[inline(always)]
    pub const fn pcmd(cmd: u32, arg: u32) -> u32 {
        (cmd & 0xF) | ((arg & 0x0FFF_FFFF) << 4)
    }
}

use opcodes::*;

/// Bitmask selecting ONLY BIO Cores `0, 1, 2` (Core 3 bit `0x08` is strictly excluded).
pub const BIO_CORES_012_MASK: u32 = 0x07;

/// Bitmask selecting ONLY software event bits `0..5` (never touching bits `6..23`).
pub const BIO_EVENTS_012_MASK: u32 = 0x3F;

/// `SFR_ELEVEL` nibble mask for FIFO 0 slot 0 (`[3:0]`), FIFO 1 slot 0 (`[11:8]`),
/// and FIFO 2 slot 0 (`[19:16]`). Preserves FIFO 3 (`[31:24]`) and all slot-1 nibbles!
pub const ELEVEL_F012_SLOT0_MASK: u32 = 0x000F_0F0F;

/// `SFR_ETYPE` bit mask for `lt` (`[7:0]`) and `gt` (`[23:16]`) on slots `0, 2, 4` (`0x15`).
pub const ETYPE_F012_SLOT0_LT_GT_MASK: u32 = 0x0015_0015;

/// `SFR_ETYPE` bit mask setting `equal_to = true` (`[15:8]`) on slots `0, 2, 4` (`0x15 << 8`).
pub const ETYPE_F012_SLOT0_EQ_BITS: u32 = 0x0000_1500;

/// Bit 12 of `SFR_DBG{0..2}` is `trap[core]` (`bio_bdma.sv:556-558`).
pub const SFR_DBG_TRAP_BIT: u32 = 1u32 << 12;

/// Verilated-RTL-verified `.Lcmd_loop` idle stall PC on `baoweb_2k1p_768_c0.bin` & `c1.bin` (`Neon #31`).
pub const K_CMD_LOOP_IDLE_PC: u32 = 0x000c;

/// Bounded CDC settle poll limit (`XAUD-04-04`).
pub const CDC_POLL_LIMIT: u32 = 4_096;

/// Default bounded poll limit waiting on BIO FIFO/halt progress.
/// Full 3-core `2K+1P` ML-KEM-768 Encaps takes `~2.09M` BIO cycles (`~2.98 ms` @ 700 MHz);
/// `500_000` polls gives >25x margin while remaining strictly bounded.
pub const DEFAULT_BIO_POLL_LIMIT: u32 = 500_000;

// Direct `K -> P` stream IDs (`u16` bitmasks `rdy` / `started`).
const STREAM_Y0: u8 = 0; // K0 PRF_cached(0) -> P CBD+NTT y0
const STREAM_Y1: u8 = 1; // K0 PRF_cached(1) -> P CBD+NTT y1
const STREAM_Y2: u8 = 2; // K0 PRF_cached(2) -> P CBD+NTT y2
const STREAM_E1_0: u8 = 3; // K0 PRF_cached(3) -> P CBD_add e1[0]
const STREAM_A10: u8 = 4; // K0 SampleNTT(1,0) -> P BMAC Row 1 j=0
const STREAM_E1_1: u8 = 5; // K0 PRF_explicit(4) -> P CBD_add e1[1]
const STREAM_E2: u8 = 6; // K0 PRF_explicit(6) -> P CBD_add e2
const STREAM_A21: u8 = 7; // K0 SampleNTT(2,1) -> P BMAC Row 2 j=1
const STREAM_E1_2: u8 = 8; // K0 PRF_explicit(5) -> P CBD_add e1[2]
const STREAM_A02: u8 = 9; // K1 SampleNTT(0,2) -> P BMAC Row 0 j=2
const STREAM_A11: u8 = 10; // K1 SampleNTT(1,1) -> P BMAC Row 1 j=1
const STREAM_A22: u8 = 11; // K1 SampleNTT(2,2) -> P BMAC Row 2 j=2
const STREAM_A20: u8 = 12; // K1 SampleNTT(2,0) -> P BMAC Row 2 j=0

#[inline(always)]
fn le_u32(slice: &[u8], word_idx: usize) -> u32 {
    let off = word_idx * 4;
    u32::from_le_bytes([slice[off], slice[off + 1], slice[off + 2], slice[off + 3]])
}

/// Compact `1,568 B` 3-slot in-place work buffer (`slots[0..3]` + `r_seed`), with non-unrolled
/// `#[inline(never)]` volatile zeroize on [`Drop`] (`Neon #31`).
struct Poly3Scratch {
    /// Secret randomness seed `r_seed` (`32 B`, returned by `K0` `KOP_H_THEN_G`, used for
    /// explicit `PRF(4, 6, 5)` after `K0`'s first `SampleNTT` to avoid `2K1P-K0-SEED-ALIAS`).
    r_seed: [u32; 8],
    /// 3-slot in-place polynomial reuse (`3 * 512 = 1,536 B`):
    /// Phase 1 stores `[A[0,0], A[0,1], A[1,2]]`; Phases 2/3a overwrite in place with
    /// `[y_hat[0], y_hat[1], y_hat[2]]` immediately after each `A` entry is consumed!
    slots: [[u32; 128]; 3],
}

impl Poly3Scratch {
    #[inline]
    const fn new() -> Self {
        Self {
            r_seed: [0u32; 8],
            slots: [[0u32; 128]; 3],
        }
    }

    #[inline(never)]
    fn scrub(&mut self) {
        self.r_seed.zeroize();
        let mut i = 0usize;
        while i < 3 {
            self.slots[i].zeroize();
            i += 1;
        }
    }
}

impl Drop for Poly3Scratch {
    #[inline(never)]
    fn drop(&mut self) {
        self.scrub();
    }
}

/// Per-bank Host <-> Core bidirectional FIFO state machine (`MLKEM-17-C01` causal turnaround).
#[derive(Clone, Copy, PartialEq, Eq)]
enum BankPhase {
    PushPrefix { pos: usize },
    WaitEmptyBeforeLast,
    WaitOutputReady,
    PopOutput { pos: usize },
    WaitDirectDrain,
    Done,
}

#[derive(Clone, Copy)]
struct BankCursor {
    job: u8,
    phase: BankPhase,
}

impl BankCursor {
    #[inline(always)]
    const fn new(phase: BankPhase) -> Self {
        Self { job: 0, phase }
    }

    #[inline(always)]
    const fn is_done(&self) -> bool {
        matches!(self.phase, BankPhase::Done)
    }
}

/// Phase 2+3 `P` (Core 2 / `FIFO2`) state machine.
#[derive(Clone, Copy, PartialEq, Eq)]
enum PolyPhase {
    WaitDep,
    PushTx { pos: usize },
    WaitEmptyBeforeOutCmd,
    WaitOutputReady,
    PopOutput { pos: usize },
    Done,
}

#[derive(Clone, Copy)]
struct PolyCursor {
    step: u8,
    phase: PolyPhase,
}

impl PolyCursor {
    #[inline(always)]
    const fn new() -> Self {
        Self {
            step: 0,
            phase: PolyPhase::WaitDep,
        }
    }

    #[inline(always)]
    const fn is_done(&self) -> bool {
        matches!(self.phase, PolyPhase::Done)
    }
}

#[derive(Clone, Copy)]
enum K0Job {
    /// 305-word `KOP_H_THEN_G(m, ek)` -> 16-word `(ss_out, work.r_seed)` (caches `r_seed` in `K0`).
    HThenG,
    /// 1-word cached PRF (`K_CACHED_SEED_FLAG | nonce`), ONLY valid BEFORE `K0`'s first `SampleNTT`!
    CachedPrf { nonce: u8, stream: u8 },
    /// 10-word explicit PRF (`kcmd(KOP_SHAKE256, 33, 32)` + `r_seed[0..8]` + `nonce`), immune to `2K1P-K0-SEED-ALIAS`!
    ExplicitPrf { nonce: u8, stream: u8 },
    /// 10-word `SampleNTT(rho || row || col)` streaming 128w directly to `P`.
    SampleNtt { row: u8, col: u8, stream: u8 },
}

impl K0Job {
    #[inline(always)]
    const fn initial_phase(self) -> BankPhase {
        match self {
            Self::CachedPrf { .. } => BankPhase::WaitEmptyBeforeLast,
            Self::HThenG | Self::ExplicitPrf { .. } | Self::SampleNtt { .. } => {
                BankPhase::PushPrefix { pos: 0 }
            }
        }
    }

    #[inline(always)]
    const fn stream(self) -> Option<u8> {
        match self {
            Self::HThenG => None,
            Self::CachedPrf { stream, .. }
            | Self::ExplicitPrf { stream, .. }
            | Self::SampleNtt { stream, .. } => Some(stream),
        }
    }
}

const K0_JOBS: [K0Job; 10] = [
    K0Job::HThenG,
    // Cached PRFs 0, 1, 2, 3 execute strictly BEFORE K0's first SampleNTT (zero K_SEED_BUF alias!).
    K0Job::CachedPrf { nonce: 0, stream: STREAM_Y0 },
    K0Job::CachedPrf { nonce: 1, stream: STREAM_Y1 },
    K0Job::CachedPrf { nonce: 2, stream: STREAM_Y2 },
    K0Job::CachedPrf { nonce: 3, stream: STREAM_E1_0 },
    // First SampleNTT on K0 (overwrites K_SEED_BUF in SRAM); all later PRFs pass explicit `r_seed`!
    K0Job::SampleNtt { row: 1, col: 0, stream: STREAM_A10 },
    K0Job::ExplicitPrf { nonce: 4, stream: STREAM_E1_1 },
    K0Job::ExplicitPrf { nonce: 6, stream: STREAM_E2 },
    K0Job::SampleNtt { row: 2, col: 1, stream: STREAM_A21 },
    K0Job::ExplicitPrf { nonce: 5, stream: STREAM_E1_2 },
];

#[derive(Clone, Copy)]
enum K1Dest {
    /// Host-popped 128w `SampleNTT` -> `work.slots[slot]` (sets `slot_rdy |= 1 << slot`).
    Slot(u8),
    /// Direct 128w `SampleNTT` stream `K1 -> P` (sets `rdy |= 1 << stream`, waits `WaitDirectDrain`).
    Stream(u8),
}

#[derive(Clone, Copy)]
struct K1Job {
    row: u8,
    col: u8,
    dest: K1Dest,
}

const K1_JOBS: [K1Job; 7] = [
    K1Job { row: 0, col: 0, dest: K1Dest::Slot(0) },
    K1Job { row: 0, col: 1, dest: K1Dest::Slot(1) },
    K1Job { row: 1, col: 2, dest: K1Dest::Slot(2) },
    K1Job { row: 0, col: 2, dest: K1Dest::Stream(STREAM_A02) },
    K1Job { row: 1, col: 1, dest: K1Dest::Stream(STREAM_A11) },
    K1Job { row: 2, col: 2, dest: K1Dest::Stream(STREAM_A22) },
    K1Job { row: 2, col: 0, dest: K1Dest::Stream(STREAM_A20) },
];

#[derive(Clone, Copy)]
enum PolyStep {
    /// Wait `stream` ready, push 1-word `cmd` to `FIFO2`, mark `stream` started.
    DirectCmd { stream: u8, cmd: u32 },
    /// Push 1-word `cmd` to `FIFO2` (no dep).
    SingleCmd { cmd: u32 },
    /// Wait `FIFO2 == 0`, push `PCMD_STORE(1)`, wait `FIFO2 >= 2`, pop 128w -> `slots[idx]`.
    StoreSlot { idx: u8 },
    /// Push `PCMD_LOAD(1, Host)` + 128w from `slots[idx]`.
    LoadSlot { idx: u8 },
    /// Push `PCMD_BMAC(mode, Host16)` + 128w from `slots[idx]`.
    BmacSlot { idx: u8, mode: u8 },
    /// Push `PCMD_BMAC(mode, Host12b)` + 96w from `ek[384*ek_idx..384*(ek_idx+1)]`.
    BmacEk12 { ek_idx: u8, mode: u8 },
    /// Push `PCMD_DEC_DECOMP(d=1, add=1)` + 8w `m`.
    DecDecompM,
    /// Wait `FIFO2 == 0`, push `PCMD_ENC_COMP`, wait `FIFO2 >= 2`, pop `words` -> `ct_out[byte_off..]`.
    EncCompCt {
        kind: u8,
        words: u8,
        byte_off: u16,
    },
}

const POLY_STEPS: [PolyStep; 37] = [
    // --- Phase 2: Row 0 (`slots[0]=A[0,0]`, `slots[1]=A[0,1]`, `slots[2]=A[1,2]`) ---
    // 0: y0 from K0 -> POLY1
    PolyStep::DirectCmd {
        stream: STREAM_Y0,
        cmd: pcmd(PCMD_CBD, 1 | (1 << 2) | (0 << 4)),
    },
    // 1: BMAC(init, slots[0]=A[0,0]) — consumes A[0,0]!
    PolyStep::BmacSlot { idx: 0, mode: 0 },
    // 2: STORE(1) -> slots[0] = y_hat[0] (reuses slot 0 in place!)
    PolyStep::StoreSlot { idx: 0 },
    // 3: y1 from K0 -> POLY1
    PolyStep::DirectCmd {
        stream: STREAM_Y1,
        cmd: pcmd(PCMD_CBD, 1 | (1 << 2) | (0 << 4)),
    },
    // 4: BMAC(acc, slots[1]=A[0,1]) — consumes A[0,1]!
    PolyStep::BmacSlot { idx: 1, mode: 1 },
    // 5: STORE(1) -> slots[1] = y_hat[1] (reuses slot 1 in place!)
    PolyStep::StoreSlot { idx: 1 },
    // 6: y2 from K0 -> POLY1 (stays in POLY1 into Phase 3a!)
    PolyStep::DirectCmd {
        stream: STREAM_Y2,
        cmd: pcmd(PCMD_CBD, 1 | (1 << 2) | (0 << 4)),
    },
    // 7: BMAC(final, K1 A[0,2])
    PolyStep::DirectCmd {
        stream: STREAM_A02,
        cmd: pcmd(PCMD_BMAC, 2 | (1 << 2)),
    },
    // 8: INTT Row 0
    PolyStep::SingleCmd {
        cmd: pcmd(PCMD_INTT, 1),
    },
    // 9: CBD_add(e1[0], K0)
    PolyStep::DirectCmd {
        stream: STREAM_E1_0,
        cmd: pcmd(PCMD_CBD, 0 | (0 << 4) | 128),
    },
    // 10: ENC_COMP(d=10, biased=1) -> ct_out[0..320] (c1[0])
    PolyStep::EncCompCt {
        kind: KIND_DU as u8,
        words: 80,
        byte_off: 0,
    },
    // --- Phase 3a: Row 1 snaked `j = 2, 1, 0` (`POLY1 = y_hat[2]`, `slots[2] = A[1,2]`) ---
    // 11: BMAC(init, slots[2]=A[1,2]) — consumes A[1,2]!
    PolyStep::BmacSlot { idx: 2, mode: 0 },
    // 12: STORE(1) -> slots[2] = y_hat[2] (reuses slot 2 in place!)
    PolyStep::StoreSlot { idx: 2 },
    // 13: LOAD y_hat[1] -> POLY1
    PolyStep::LoadSlot { idx: 1 },
    // 14: BMAC(acc, K1 A[1,1])
    PolyStep::DirectCmd {
        stream: STREAM_A11,
        cmd: pcmd(PCMD_BMAC, 1 | (1 << 2)),
    },
    // 15: LOAD y_hat[0] -> POLY1 (stays in POLY1 into Phase 3b!)
    PolyStep::LoadSlot { idx: 0 },
    // 16: BMAC(final, K0 A[1,0])
    PolyStep::DirectCmd {
        stream: STREAM_A10,
        cmd: pcmd(PCMD_BMAC, 2 | (0 << 2)),
    },
    // 17: INTT Row 1
    PolyStep::SingleCmd {
        cmd: pcmd(PCMD_INTT, 1),
    },
    // 18: CBD_add(e1[1], K0)
    PolyStep::DirectCmd {
        stream: STREAM_E1_1,
        cmd: pcmd(PCMD_CBD, 0 | (0 << 4) | 128),
    },
    // 19: ENC_COMP(d=10, biased=1) -> ct_out[320..640] (c1[1])
    PolyStep::EncCompCt {
        kind: KIND_DU as u8,
        words: 80,
        byte_off: 320,
    },
    // --- Phase 3b: `v -> c2` snaked `j = 0, 1, 2` (`POLY1 = y_hat[0]` already!) ---
    // 20: BMAC_12b(init, ek[0])
    PolyStep::BmacEk12 { ek_idx: 0, mode: 0 },
    // 21: LOAD y_hat[1] -> POLY1
    PolyStep::LoadSlot { idx: 1 },
    // 22: BMAC_12b(acc, ek[1])
    PolyStep::BmacEk12 { ek_idx: 1, mode: 1 },
    // 23: LOAD y_hat[2] -> POLY1 (stays in POLY1 into Phase 3c!)
    PolyStep::LoadSlot { idx: 2 },
    // 24: BMAC_12b(final, ek[2])
    PolyStep::BmacEk12 { ek_idx: 2, mode: 2 },
    // 25: INTT v
    PolyStep::SingleCmd {
        cmd: pcmd(PCMD_INTT, 1),
    },
    // 26: CBD_add(e2, K0)
    PolyStep::DirectCmd {
        stream: STREAM_E2,
        cmd: pcmd(PCMD_CBD, 0 | (0 << 4) | 128),
    },
    // 27: DEC_DECOMP(d=1, add=1, m)
    PolyStep::DecDecompM,
    // 28: ENC_COMP(d=4, biased=1) -> ct_out[960..1088] (c2)
    PolyStep::EncCompCt {
        kind: KIND_DV as u8,
        words: 32,
        byte_off: 960,
    },
    // --- Phase 3c: Row 2 snaked `j = 2, 1, 0` (`POLY1 = y_hat[2]` already!) ---
    // 29: BMAC(init, K1 A[2,2])
    PolyStep::DirectCmd {
        stream: STREAM_A22,
        cmd: pcmd(PCMD_BMAC, 0 | (1 << 2)),
    },
    // 30: LOAD y_hat[1] -> POLY1
    PolyStep::LoadSlot { idx: 1 },
    // 31: BMAC(acc, K0 A[2,1])
    PolyStep::DirectCmd {
        stream: STREAM_A21,
        cmd: pcmd(PCMD_BMAC, 1 | (0 << 2)),
    },
    // 32: LOAD y_hat[0] -> POLY1
    PolyStep::LoadSlot { idx: 0 },
    // 33: BMAC(final, K1 A[2,0])
    PolyStep::DirectCmd {
        stream: STREAM_A20,
        cmd: pcmd(PCMD_BMAC, 2 | (1 << 2)),
    },
    // 34: INTT Row 2
    PolyStep::SingleCmd {
        cmd: pcmd(PCMD_INTT, 1),
    },
    // 35: CBD_add(e1[2], K0)
    PolyStep::DirectCmd {
        stream: STREAM_E1_2,
        cmd: pcmd(PCMD_CBD, 0 | (0 << 4) | 128),
    },
    // 36: ENC_COMP(d=10, biased=1) -> ct_out[640..960] (c1[2])
    PolyStep::EncCompCt {
        kind: KIND_DU as u8,
        words: 80,
        byte_off: 640,
    },
];

/// 3-core `2K+1P` BIO ML-KEM-768 Encaps hardware driver preserving Core 3 (`IFRAM0`-DMA Shoup GHASH).
///
/// Stores its compact `1,568 B` 3-slot reusable scratch (`r_seed` + `slots[0..3]`) inside the
/// driver struct (keeping `encaps()` VexRiscv stack `< 1 KiB`) and unconditionally volatile-zeroizes
/// it on every exit and in [`Drop`].
///
/// Keeps public firmware (`baoweb_2k1p_768_c{0,1,2}.bin`) warm in `IMEM0..2` across back-to-back
/// successful `encaps()` calls (scrubbing 100% of every core's stack tail on normal exit, and
/// running a full 4 KiB `IMEM0..2` wipe on any error, timeout, [`Drop`], or [`Self::into_bus`]).
pub struct Bio3Mlkem768Driver<B: BioBus = MmioBioBus> {
    bus: ManuallyDrop<B>,
    poll_limit: u32,
    /// Set `true` once Cores `0..2` / `IMEM0..2` / `FIFO0..2` are touched by an active `encaps`
    /// session; cleared `false` only after clean stack-tail scrub (warm exit) or full 4 KiB
    /// [`Self::halt_and_scrub_012`] succeeds (`MLKEM-20-I02`).
    dirty: bool,
    /// `true` when `baoweb_2k1p_768_c{0,1,2}.bin` is verified resident in `IMEM0..2` with
    /// `configure_cores_012()` programmed and stack tails scrubbed clean. Cleared `false` by
    /// [`Self::invalidate_imem`], on any hardware/protocol error or timeout, word-0 clobber,
    /// [`Drop`], or [`Self::into_bus`].
    imem_loaded: bool,
    work: Poly3Scratch,
}

impl<B: BioBus> Drop for Bio3Mlkem768Driver<B> {
    fn drop(&mut self) {
        self.cleanup();
        // SAFETY: `self.bus` is never accessed after `Drop::drop`, and `into_bus` suppresses
        // `Drop::drop` via `ManuallyDrop::new(self)`.
        unsafe {
            ManuallyDrop::drop(&mut self.bus);
        }
    }
}

impl Bio3Mlkem768Driver<MmioBioBus> {
    /// Initialize a hardware `Bio3Mlkem768Driver<MmioBioBus>` directly in place inside `dst`
    /// without materializing the 1,568 B `Poly3Scratch` on the caller's stack (`Helium #106 MED-01`).
    ///
    /// # Safety
    /// Same as [`Self::new_silicon`].
    #[inline(never)]
    pub unsafe fn init_silicon_in_place<'a>(
        dst: &'a mut core::mem::MaybeUninit<Self>,
    ) -> &'a mut Self {
        let ptr = dst.as_mut_ptr();
        unsafe {
            core::ptr::addr_of_mut!((*ptr).bus)
                .write(ManuallyDrop::new(MmioBioBus::new_silicon()));
            core::ptr::addr_of_mut!((*ptr).poll_limit).write(DEFAULT_BIO_POLL_LIMIT);
            core::ptr::addr_of_mut!((*ptr).dirty).write(false);
            core::ptr::addr_of_mut!((*ptr).imem_loaded).write(false);
            let work_ptr = core::ptr::addr_of_mut!((*ptr).work) as *mut u32;
            let words = core::mem::size_of::<Poly3Scratch>() / 4;
            let mut i = 0usize;
            while i < words {
                core::ptr::write_volatile(work_ptr.add(i), 0);
                i += 1;
            }
            core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
            dst.assume_init_mut()
        }
    }

    /// Attach to Baochip-1x hardware BIO-BDMA (`0x5012_4000`, `IMEM0..2 = 0x5012_5000..0x5012_7FFF`).
    ///
    /// # Safety
    /// Caller must ensure exclusive ownership of BIO Cores `0, 1, 2` and FIFOs `0, 1, 2`
    /// (Core 3 & FIFO 3 may remain actively running persistent GHASH!), and that BIO-BDMA MMIO
    /// is validly mapped uncached.
    #[inline]
    pub const unsafe fn new_silicon() -> Self {
        Self {
            // SAFETY: Caller guarantees exclusive ownership of Cores 0..2 / FIFOs 0..2 & valid MMIO.
            bus: ManuallyDrop::new(unsafe { MmioBioBus::new_silicon() }),
            poll_limit: DEFAULT_BIO_POLL_LIMIT,
            dirty: false,
            imem_loaded: false,
            work: Poly3Scratch::new(),
        }
    }
}

impl<B: BioBus> Bio3Mlkem768Driver<B> {
    /// Construct a 3-core `2K+1P` ML-KEM-768 driver over any [`BioBus`] (silicon MMIO or mock bus).
    #[inline]
    pub const fn new(bus: B) -> Self {
        Self {
            bus: ManuallyDrop::new(bus),
            poll_limit: DEFAULT_BIO_POLL_LIMIT,
            dirty: false,
            imem_loaded: false,
            work: Poly3Scratch::new(),
        }
    }

    /// Override the bounded poll timeout (useful for fast timeout tests).
    #[inline]
    pub fn set_poll_limit(&mut self, poll_limit: u32) {
        self.poll_limit = poll_limit.max(1);
    }

    /// Invalidate the warm `IMEM0..2` firmware cache so the next [`Self::encaps`] performs a full
    /// verified `load_imem_012()` + `configure_cores_012()`.
    ///
    /// Call this whenever another subsystem (e.g., BIO P-256) reloads `IMEM0..2`. Automatically
    /// cleared on any error, timeout, [`Drop`], or [`Self::into_bus`].
    #[inline]
    pub fn invalidate_imem(&mut self) {
        self.imem_loaded = false;
    }

    /// Borrow the underlying [`BioBus`].
    #[inline]
    pub fn bus(&self) -> &B {
        &self.bus
    }

    /// Mutably borrow the underlying [`BioBus`].
    #[inline]
    /// Mutable access to the underlying BIO bus; conservatively invalidates cached warm IMEM state
    /// (`Helium #116 LOW-02`, matching `BioP256SignEngine::transport_mut`).
    pub fn bus_mut(&mut self) -> &mut B {
        self.invalidate_imem();
        &mut self.bus
    }

    /// Scrub host work buffers and halt & full-scrub BIO Cores `0..2` (`4 KiB` per core) if dirty
    /// or warm-cached (shared by `Drop` & `into_bus`).
    #[inline]
    fn cleanup(&mut self) {
        self.work.scrub();
        let need_scrub = self.dirty || self.imem_loaded;
        self.imem_loaded = false;
        if need_scrub {
            let _ = self.halt_and_scrub_012();
        }
    }

    /// Zeroize all work buffers, halt & scrub Cores `0..2` if dirty, consume the driver,
    /// and return the underlying [`BioBus`].
    #[inline]
    pub fn into_bus(mut self) -> B {
        self.cleanup();
        let mut this = ManuallyDrop::new(self);
        // SAFETY: `this` is wrapped in `ManuallyDrop`, so `Drop::drop` will not run on `this.bus`.
        unsafe { ManuallyDrop::take(&mut this.bus) }
    }

    /// Deterministic `pclk -> aclk` CDC settle (`4x SFR_CFGINFO` + fences, `MED-03` / `XAUD-04-04`).
    #[inline]
    fn ctrl_settle(&self) {
        self.bus.fence();
        let _ = self.bus.read_sfr(offset::SFR_CFGINFO);
        let _ = self.bus.read_sfr(offset::SFR_CFGINFO);
        let _ = self.bus.read_sfr(offset::SFR_CFGINFO);
        let _ = self.bus.read_sfr(offset::SFR_CFGINFO);
        self.bus.fence();
    }

    /// Control/event/phase CDC pacing (`3x SFR_CFGINFO` + fences, `>= 6 pclk`).
    #[inline]
    fn cdc_pace(&self) {
        self.bus.fence();
        let _ = self.bus.read_sfr(offset::SFR_CFGINFO);
        let _ = self.bus.read_sfr(offset::SFR_CFGINFO);
        let _ = self.bus.read_sfr(offset::SFR_CFGINFO);
        self.bus.fence();
    }

    /// `OneQuota Neon #40` Rank 3.3 silicon-tuned burst push / streaming-pop CDC pacing
    /// (`fence` + `1x SFR_CFGINFO`): on Baochip-1x (`pclk = 43.75 MHz`, `1 pclk = 8 aclk = 16 fclk`),
    /// each AHB->APB transaction spans `>= 4–6 pclk` (> LiteX `cdc_blinded.v`'s 3-`pclk` blind window).
    /// Used ONLY on `lvl`-bounded burst `push_word` and `pop_word_streaming` (`pos + 1 < total`),
    /// NEVER on `pop_word_final` or `1 -> 0` burst tails (which keep full `cdc_pace_pop()` = `2x`
    /// and `cdc_pace()` = `3x SFR_CFGINFO` + causal `SFR_FLEVEL`).
    #[inline(always)]
    fn cdc_pace_push(&self) {
        self.bus.fence();
        let _ = self.bus.read_sfr(offset::SFR_CFGINFO);
    }

    /// Conservative `XAUD-04-04` pop turnaround / `1 -> 0` burst-tail CDC pacing
    /// (`fence` + `2x SFR_CFGINFO`, paired with causal `SFR_FLEVEL` check).
    #[inline(always)]
    fn cdc_pace_pop(&self) {
        self.bus.fence();
        let _ = self.bus.read_sfr(offset::SFR_CFGINFO);
        let _ = self.bus.read_sfr(offset::SFR_CFGINFO);
    }

    #[inline(always)]
    fn fifo_level(&self, bank: usize) -> u8 {
        debug_assert!(bank < 3);
        ((self.bus.read_sfr(offset::SFR_FLEVEL) >> (bank * 4)) & 0xF) as u8
    }

    #[inline(always)]
    fn core_dbg_pc(&self, core: usize) -> u32 {
        debug_assert!(core < 3);
        // `Helium #106 INFO-01`: keep `SFR_DBG_TRAP_BIT` (bit 12) unmasked so trapped cores never
        // match `K_CMD_LOOP_IDLE_PC` (`0x000C`).
        self.bus.read_sfr(offset::dbg_offset(core)) & 0x1FFF
    }

    #[inline]
    fn core012_trap_mask(&self) -> u8 {
        let mut mask = 0u8;
        for core in 0..3 {
            if (self.bus.read_sfr(offset::dbg_offset(core)) & SFR_DBG_TRAP_BIT) != 0 {
                mask |= 1u8 << core;
            }
        }
        mask
    }

    #[inline(always)]
    fn push_word(&mut self, bank: usize, word: u32) {
        debug_assert!(bank < 3);
        self.bus.write_sfr(offset::txf_offset(bank), word);
        self.cdc_pace_push();
    }

    /// Pop one streaming (non-final) word from `FIFO{bank}` with `OneQuota Neon #40` Rank 3.3
    /// `1x SFR_CFGINFO` (`>= 4–6 pclk` on Baochip-1x) pacing. Callers MUST follow any burst that
    /// drains all observed words (`pos - start == lvl as usize`, transitioning `1 -> 0`) with
    /// `fifo_level(bank)` + `cdc_pace_pop()` (`Helium #119 MED-2`).
    #[inline(always)]
    fn pop_word_streaming(&self, bank: usize) -> u32 {
        debug_assert!(bank < 3);
        let word = self.bus.read_sfr(offset::rxf_offset(bank));
        self.cdc_pace_push();
        word
    }

    /// Pop the phase-final word from `FIFO{bank}` with strict `XAUD-04-04` / `MLKEM-17-H02`
    /// causal turnaround: `cdc_pace_pop()`, causal poll until `cur < prev_lvl && cur == 0`
    /// (proving `.Lwait_fifo_empty` / `.Lwait_own_empty` fired), then `cdc_pace()`.
    #[inline]
    fn pop_word_final(&self, bank: usize, prev_lvl: u8) -> Result<u32, MlkemError> {
        debug_assert!(bank < 3 && prev_lvl > 0);
        let word = self.bus.read_sfr(offset::rxf_offset(bank));
        self.cdc_pace_pop();
        let mut drained = false;
        for _ in 0..CDC_POLL_LIMIT {
            let cur = self.fifo_level(bank);
            if cur < prev_lvl && cur == 0 {
                drained = true;
                break;
            }
        }
        if !drained {
            return Err(MlkemError::HardwareTimeout);
        }
        self.cdc_pace();
        Ok(word)
    }

    #[inline(always)]
    fn read_pcs_012(&self) -> [u32; 3] {
        [
            self.bus.read_sfr(offset::SFR_DBG0) & 0x0FFF,
            self.bus.read_sfr(offset::SFR_DBG1) & 0x0FFF,
            self.bus.read_sfr(offset::SFR_DBG2) & 0x0FFF,
        ]
    }

    /// Halt ONLY Cores `0, 1, 2` via RMW on `SFR_CTRL`, strictly preserving Core 3 (`bit 3`).
    ///
    /// Implements `MED-03` / `MLKEM-17-H03`: retries up to 2x, verifies `(SFR_CTRL & 0x07) == 0`,
    /// reads `SFR_DBG{0..2} & 0x0FFF` before and after a second `ctrl_settle()`, and requires all
    /// 3 PCs stationary before permitting `IMEM0..2` writes!
    fn halt_cores_012(&mut self) -> Result<(), MlkemError> {
        for _attempt in 0..2 {
            let cur = self.bus.read_sfr(offset::SFR_CTRL) & 0x0F;
            let preserved_c3 = cur & 0x08;
            self.bus.write_sfr(offset::SFR_CTRL, preserved_c3);
            self.ctrl_settle();
            if (self.bus.read_sfr(offset::SFR_CTRL) & BIO_CORES_012_MASK) != 0 {
                continue;
            }
            let pcs_a = self.read_pcs_012();
            self.ctrl_settle();
            let pcs_b = self.read_pcs_012();
            if pcs_a == pcs_b
                && (self.bus.read_sfr(offset::SFR_CTRL) & BIO_CORES_012_MASK) == 0
            {
                return Ok(());
            }
        }
        Err(MlkemError::HardwareFault)
    }

    /// Start ONLY Cores `0, 1, 2` (`EN[2:0] | RESTART[2:0] | CLKDIV_RESTART[2:0]`), strictly
    /// preserving Core 3 enable bit (`SFR_CTRL[3]`) and keeping Core 3 restart bits `0`.
    fn start_cores_012(&mut self) -> Result<(), MlkemError> {
        for core in [BioCore::Core0, BioCore::Core1, BioCore::Core2] {
            let _ = self.bus.read_imem_word(core, 0);
        }
        self.bus.fence();

        let preserved_c3 = self.bus.read_sfr(offset::SFR_CTRL) & 0x08;
        let ctrl_val =
            preserved_c3 | BIO_CORES_012_MASK | (BIO_CORES_012_MASK << 4) | (BIO_CORES_012_MASK << 8);
        self.bus.write_sfr(offset::SFR_CTRL, ctrl_val);
        self.ctrl_settle();

        let after = self.bus.read_sfr(offset::SFR_CTRL);
        if (after & BIO_CORES_012_MASK) != BIO_CORES_012_MASK {
            return Err(MlkemError::HardwareFault);
        }
        Ok(())
    }

    /// Clear ONLY `FIFO0..2` (`SFR_FIFO_CLR = 0x07`) and `ev[0..5]` (`SFR_EVENT_CLR = 0x3F`)
    /// and confirm settle (`XAUD-04-04`), never touching `FIFO3` or events `6..23`.
    fn clear_fifos_012_and_events(&mut self) -> Result<(), MlkemError> {
        self.bus.write_sfr(offset::SFR_FIFO_CLR, BIO_CORES_012_MASK);
        self.bus
            .write_sfr(offset::SFR_EVENT_CLR, BIO_EVENTS_012_MASK);
        self.cdc_pace();

        for _ in 0..CDC_POLL_LIMIT {
            let fl = self.bus.read_sfr(offset::SFR_FLEVEL) & 0x0FFF;
            let ev = self.bus.read_sfr(offset::SFR_EVENT_STATUS) & BIO_EVENTS_012_MASK;
            if fl == 0 && ev == 0 {
                return Ok(());
            }
            if fl != 0 {
                self.bus.write_sfr(offset::SFR_FIFO_CLR, BIO_CORES_012_MASK);
            }
            if ev != 0 {
                self.bus
                    .write_sfr(offset::SFR_EVENT_CLR, BIO_EVENTS_012_MASK);
            }
            self.cdc_pace();
        }
        Err(MlkemError::HardwareTimeout)
    }

    /// Load `baoweb_2k1p_768_c{0,1,2}.bin` into halted `IMEM0..2`, zeroing tails and verifying
    /// every word via readback + trailing word-0 latch (`bio.c:652`). Never touches `IMEM3`.
    fn load_imem_012(&mut self) -> Result<(), MlkemError> {
        self.dirty = true;
        let cores = [BioCore::Core0, BioCore::Core1, BioCore::Core2];
        for (&core, &bin) in cores.iter().zip(BAOWEB_2K1P_768_BINS.iter()) {
            // `blobs.rs` compile-time asserts `bin.len() % 4 == 0` for all 3 images.
            debug_assert_eq!(bin.len() % 4, 0);
            let mut idx = 0usize;
            for c in bin.chunks_exact(4) {
                let w = u32::from_le_bytes([c[0], c[1], c[2], c[3]]);
                self.bus.write_imem_word(core, idx, w);
                idx += 1;
            }
            while idx < BIO_IMEM_WORDS {
                self.bus.write_imem_word(core, idx, 0);
                idx += 1;
            }
            self.bus.fence();

            for (ridx, c) in bin.chunks_exact(4).enumerate() {
                let expected = u32::from_le_bytes([c[0], c[1], c[2], c[3]]);
                if self.bus.read_imem_word(core, ridx) != expected {
                    return Err(MlkemError::HardwareFault);
                }
            }
            let word0 = u32::from_le_bytes([bin[0], bin[1], bin[2], bin[3]]);
            if self.bus.read_imem_word(core, 0) != word0 {
                return Err(MlkemError::HardwareFault);
            }
        }
        self.bus.fence();
        Ok(())
    }

    /// Configure Cores `0..2` clock dividers (`0` = 700 MHz), clear ONLY `SFR_EXTCLOCK[2:0]`,
    /// and program `SFR_ELEVEL` & `SFR_ETYPE` for FIFO `0..2` slot 0 empty events (`ev[24, 26, 28]`:
    /// `level=0, eq=1`), strictly preserving Core 3 / FIFO 3 bits!
    fn configure_cores_012(&mut self) {
        let ext = self.bus.read_sfr(offset::SFR_EXTCLOCK);
        self.bus
            .write_sfr(offset::SFR_EXTCLOCK, ext & !BIO_CORES_012_MASK);
        self.bus.write_sfr(offset::SFR_QDIV0, 0);
        self.bus.write_sfr(offset::SFR_QDIV1, 0);
        self.bus.write_sfr(offset::SFR_QDIV2, 0);

        let el = self.bus.read_sfr(regs::SFR_ELEVEL);
        self.bus
            .write_sfr(regs::SFR_ELEVEL, el & !ELEVEL_F012_SLOT0_MASK);
        let et = self.bus.read_sfr(regs::SFR_ETYPE);
        self.bus.write_sfr(
            regs::SFR_ETYPE,
            (et & !ETYPE_F012_SLOT0_LT_GT_MASK) | ETYPE_F012_SLOT0_EQ_BITS,
        );
        self.bus.fence();
    }

    /// 3-word tamper/clobber sanity check for warm `IMEM0..2` reuse: verify word 0 of each bank
    /// still matches `BAOWEB_2K1P_768_BINS[c][0..4]`.
    #[inline]
    fn verify_imem_word0_012(&self) -> bool {
        let cores = [BioCore::Core0, BioCore::Core1, BioCore::Core2];
        for (&core, &bin) in cores.iter().zip(BAOWEB_2K1P_768_BINS.iter()) {
            let expected = u32::from_le_bytes([bin[0], bin[1], bin[2], bin[3]]);
            if self.bus.read_imem_word(core, 0) != expected {
                return false;
            }
        }
        true
    }

    /// Normal warm-exit cleanup after `send_halt_and_wait_traps()` confirms all 3 cores ran
    /// `.L_cmd_halt` (scrubbing `K_SEED_BUF` + all secret GPRs `x5..x15, x26`):
    /// halt ONLY Cores `0..2` (PC-stable, preserving Core 3), scrub each core's exact statically
    /// bounded peak stack `[BIO_IMEM_WORDS - stack_words .. BIO_IMEM_WORDS]` (`880` words total;
    /// the `173` untouched gap words `[image_end .. stack_start]` remain zeroed from cold load),
    /// clear `FIFO0..2` & `ev[0..5]`, set `self.dirty = false`, and keep `self.imem_loaded = true`.
    fn halt_and_scrub_stack_012(&mut self) -> Result<(), MlkemError> {
        let halt_res = self.halt_cores_012();
        if halt_res.is_ok() {
            let cores = [BioCore::Core0, BioCore::Core1, BioCore::Core2];
            for (&core, &stack_start) in cores.iter().zip(WARM_STACK_START_WORDS.iter()) {
                for word_idx in stack_start..BIO_IMEM_WORDS {
                    self.bus.write_imem_word(core, word_idx, 0);
                }
            }
            self.bus.fence();
        }
        let clear_res = self.clear_fifos_012_and_events();
        halt_res?;
        clear_res?;
        self.dirty = false;
        Ok(())
    }

    /// Halt ONLY Cores `0..2`, full-scrub `IMEM0..2` (`0..1024`) only after confirmed PC-stable
    /// halt, and clear `FIFO0..2` & `ev[0..5]` — propagating halt/clear errors (`MLKEM-17-H03`).
    fn halt_and_scrub_012(&mut self) -> Result<(), MlkemError> {
        self.imem_loaded = false;
        let halt_res = self.halt_cores_012();
        if halt_res.is_ok() {
            for core in [BioCore::Core0, BioCore::Core1, BioCore::Core2] {
                for word_idx in 0..BIO_IMEM_WORDS {
                    self.bus.write_imem_word(core, word_idx, 0);
                }
            }
            self.bus.fence();
        }
        let clear_res = self.clear_fifos_012_and_events();
        halt_res?;
        clear_res?;
        self.dirty = false;
        Ok(())
    }

    /// Push `HALT` (`KOP_HALT` to `K0`/`K1`, `PCMD_HALT` to `P`) and wait until all 3 cores scrub
    /// secret GPRs/`K_SEED_BUF` and trap (`SFR_DBG{0..2}[12] == 1`).
    fn send_halt_and_wait_traps(&mut self) -> Result<(), MlkemError> {
        let halts = [
            kcmd(KOP_HALT, 0, 0),
            kcmd(KOP_HALT, 0, 0),
            pcmd(PCMD_HALT, 0),
        ];
        let mut sent = [false; 3];
        let mut idle = 0u32;
        while !(sent[0] && sent[1] && sent[2]) {
            let flevel = self.bus.read_sfr(offset::SFR_FLEVEL);
            let mut progressed = false;
            for bank in 0..3 {
                let lvl = ((flevel >> (bank * 4)) & 0xF) as u8;
                if !sent[bank] && lvl < 8 {
                    self.push_word(bank, halts[bank]);
                    sent[bank] = true;
                    progressed = true;
                }
            }
            if progressed {
                idle = 0;
            } else {
                idle += 1;
                if idle >= self.poll_limit {
                    return Err(MlkemError::HardwareTimeout);
                }
            }
        }
        for _ in 0..self.poll_limit {
            if self.core012_trap_mask() == (BIO_CORES_012_MASK as u8) {
                return Ok(());
            }
        }
        Err(MlkemError::HardwareTimeout)
    }

    /// Execute FIPS 203 ML-KEM-768 `Encaps_internal(ek, m)` autonomously on Baochip-1x BIO
    /// Cores `0, 1, 2` (`2K+1P`, **ZERO Host Keccak!**), strictly preserving Core 3 (persistent
    /// Shoup GHASH) and scrubbing all secrets before return!
    pub fn encaps(
        &mut self,
        ek: &[u8],
        m: &[u8; 32],
        ct_out: &mut [u8; MLKEM768_CT_LEN],
        ss_out: &mut [u8; MLKEM768_SS_LEN],
    ) -> Result<(), MlkemError> {
        let res = self.encaps_inner(ek, m, ct_out, ss_out);
        // ALWAYS scrub secret host work buffers on exit!
        self.work.scrub();
        let scrub_res = match res {
            Ok(()) => {
                // Normal exit after `send_halt_and_wait_traps()`: halt Cores 0..2, scrub 100% of
                // every core's stack tail above the public image, clear FIFO0..2, and keep
                // `imem_loaded = true`. On any cleanup failure, clear `imem_loaded` and fall back
                // to a full 4 KiB `halt_and_scrub_012()`.
                let warm_res = self.halt_and_scrub_stack_012();
                if warm_res.is_err() {
                    self.imem_loaded = false;
                    let _ = self.halt_and_scrub_012();
                }
                warm_res
            }
            Err(MlkemError::InvalidEncapKey) => {
                // Failed pre-MMIO `validate_ek` before touching BIO (`MLKEM-17-L03`): leave BIO
                // untouched (no secrets were written, and if warm-cached, stack tails are already
                // zeroed and `Drop`/`into_bus` will still perform a full 4 KiB wipe).
                Ok(())
            }
            Err(_) => {
                // Any hardware/protocol error or timeout: unconditionally clear `imem_loaded = false`
                // and run full 4 KiB `halt_and_scrub_012()` if Cores 0..2 were entered (`self.dirty`).
                self.imem_loaded = false;
                if self.dirty {
                    self.halt_and_scrub_012()
                } else {
                    Ok(())
                }
            }
        };
        let final_res = res.and(scrub_res);
        if final_res.is_err() {
            ct_out.zeroize();
            ss_out.zeroize();
        }
        final_res
    }

    fn encaps_inner(
        &mut self,
        ek: &[u8],
        m: &[u8; 32],
        ct_out: &mut [u8; MLKEM768_CT_LEN],
        ss_out: &mut [u8; MLKEM768_SS_LEN],
    ) -> Result<(), MlkemError> {
        // MLKEM-17-C01 & MLKEM-17-L03: Constant-time FIPS 203 §7.2 ek validation BEFORE touching
        // any BIO MMIO (~15 us reject on malformed keys without waking BIO).
        crate::validate_ek(ek)?;

        // Verify BIO-BDMA hardware geometry, BLEP-002 filter-enable invariant, and NEON29-H01
        // Cores 0..2 mutual exclusion (strictly ignoring Core 3 bit `0x08`).
        if self.bus.read_sfr(offset::SFR_CFGINFO) != BIO_CFGINFO_EXPECTED
            || (self.bus.read_sfr(offset::SFR_CONFIG) & config_bits::FORBIDDEN_FILTER_DISABLE_MASK)
                != 0
            || (self.bus.read_sfr(offset::SFR_CTRL) & 0x0777) != 0
        {
            return Err(MlkemError::HardwareFault);
        }

        // 1-2. Warm `IMEM0..2` fast path vs. cold verified load:
        //      `(SFR_CTRL & 0x0777) == 0` was just verified above. When `self.imem_loaded` is true
        //      and word 0 of `IMEM0..2` still matches `BAOWEB_2K1P_768_BINS[c][0..4]`, the cores
        //      were already halted PC-stationarily by our previous warm exit and no IMEM writes
        //      occur here, so skip redundant `halt_cores_012()`. On cold entry, after
        //      `invalidate_imem()`, or on any word-0 mismatch, run full PC-stable `halt_cores_012()`
        //      + verified `load_imem_012()` + `configure_cores_012()`.
        let warm_ok = self.imem_loaded && self.verify_imem_word0_012();
        if !warm_ok {
            self.halt_cores_012()?;
            // Mark dirty before mutating IMEM/FIFOs/cores so any subsequent error or timeout
            // unconditionally runs full 4 KiB `halt_and_scrub_012()` and clears `imem_loaded = false`.
            self.dirty = true;
            self.imem_loaded = false;
            self.load_imem_012()?;
            self.configure_cores_012();
            self.imem_loaded = true;
        } else {
            self.dirty = true;
        }

        // 3. Clear FIFO0..2 & ev[0..5] (fast-checking already-clean state on warm entry) and
        //    restart Cores 0..2 from PC=0.
        let need_clear = !warm_ok
            || (self.bus.read_sfr(offset::SFR_FLEVEL) & 0x0FFF) != 0
            || (self.bus.read_sfr(offset::SFR_EVENT_STATUS) & BIO_EVENTS_012_MASK) != 0;
        if need_clear {
            self.clear_fifos_012_and_events()?;
        }
        self.start_cores_012()?;

        // 4. Execute the unified 1-session 3-core `2K+1P` ML-KEM-768 pipeline, then HALT Cores 0..2.
        self.run_unified_2k1p(ek, m, ct_out, ss_out)?;
        self.send_halt_and_wait_traps()
    }

    /// Unified 3-core concurrent `2K+1P` pipeline (`K0 || K1 || P`, zero Phase 1 barrier):
    /// - `K0` runs `KOP_H_THEN_G(m, ek)` -> `(ss_out, work.r_seed)`, then IMMEDIATELY starts
    ///   `PRF_cached(0,1,2,3)` BEFORE its first `SampleNTT(1,0)`, then explicit `PRF(4,6)` +
    ///   `SampleNTT(2,1)` + `PRF(5)` (100% immune to `2K1P-K0-SEED-ALIAS`).
    /// - `K1` populates `slots[0..3] = [A[0,0], A[0,1], A[1,2]]` (setting `slot_rdy` bit per slot)
    ///   and immediately continues into 4 direct `SampleNTT` streams `(0,2), (1,1), (2,2), (2,0)`.
    /// - `P` begins Row 0 (`y0`, `BMAC(slots[0])`, `STORE y_hat[0]`, `y1`, `BMAC(slots[1])`, ...)
    ///   as soon as `K0` finishes `H_THEN_G` and `slot_rdy` bits `0/1` are set, overlapping fully
    ///   with `K1` finishing `A[1,2]` and kicking `A[0,2]`!
    /// - Reads `SFR_FLEVEL` ONCE per outer iteration, burst-fills `PushPrefix`/`PushTx` up to
    ///   `(8 - lvl).min(rem)` (stopping strictly before split final word `N - 1`), and enforces
    ///   causal `fifo_level(K) == 0 && dbg_pc(K) == 0x000c` after every direct `K -> P` stream!
    #[inline(never)]
    #[cfg_attr(target_arch = "riscv32", unsafe(link_section = ".sram_hot"))]
    fn run_unified_2k1p(
        &mut self,
        ek: &[u8],
        m: &[u8; 32],
        ct_out: &mut [u8; MLKEM768_CT_LEN],
        ss_out: &mut [u8; MLKEM768_SS_LEN],
    ) -> Result<(), MlkemError> {
        let rho = &ek[1152..1184];
        let mut k0 = BankCursor::new(K0_JOBS[0].initial_phase());
        let mut k1 = BankCursor::new(BankPhase::PushPrefix { pos: 0 });
        let mut p = PolyCursor::new();

        let mut slot_rdy: u8 = 0;
        let mut rdy: u16 = 0;
        let mut started: u16 = 0;
        let mut idle_polls = 0u32;

        while !(k0.is_done() && k1.is_done() && p.is_done()) {
            let flevel = self.bus.read_sfr(offset::SFR_FLEVEL);
            let lvl0 = (flevel & 0xF) as u8;
            let lvl1 = ((flevel >> 4) & 0xF) as u8;
            let lvl2 = ((flevel >> 8) & 0xF) as u8;
            let mut progressed = false;

            // --- Core 0 (K0 / FIFO0): H_THEN_G -> PRF_cached(0..3) -> SampleNTT(1,0) -> ... ---
            if !k0.is_done() {
                let job_idx = k0.job as usize;
                let job = K0_JOBS[job_idx];
                match k0.phase {
                    BankPhase::PushPrefix { mut pos } => {
                        if lvl0 < 8 {
                            let prefix_len = match job {
                                K0Job::HThenG => 304usize, // 1 + 8 + 296 - 1 (last ek[295] split!)
                                K0Job::ExplicitPrf { .. } | K0Job::SampleNtt { .. } => 9usize,
                                K0Job::CachedPrf { .. } => unreachable!(),
                            };
                            let end = (pos + (8 - lvl0) as usize).min(prefix_len);
                            while pos < end {
                                let w = match job {
                                    K0Job::HThenG => match pos {
                                        0 => kcmd(KOP_H_THEN_G, 1184, 16),
                                        1..=8 => le_u32(m, pos - 1),
                                        _ => le_u32(ek, pos - 9),
                                    },
                                    K0Job::ExplicitPrf { .. } => {
                                        if pos == 0 {
                                            kcmd(KOP_SHAKE256, 33, 32)
                                        } else {
                                            self.work.r_seed[pos - 1]
                                        }
                                    }
                                    K0Job::SampleNtt { .. } => {
                                        if pos == 0 {
                                            kcmd(KOP_SAMPLE_NTT, 34, 128)
                                        } else {
                                            le_u32(rho, pos - 1)
                                        }
                                    }
                                    K0Job::CachedPrf { .. } => unreachable!(),
                                };
                                self.push_word(0, w);
                                pos += 1;
                            }
                            if pos == prefix_len {
                                k0.phase = BankPhase::WaitEmptyBeforeLast;
                            } else {
                                k0.phase = BankPhase::PushPrefix { pos };
                            }
                            progressed = true;
                        }
                    }
                    BankPhase::WaitEmptyBeforeLast => {
                        if lvl0 == 0 {
                            let last_w = match job {
                                K0Job::HThenG => le_u32(ek, 295),
                                K0Job::CachedPrf { nonce, .. } => {
                                    kcmd(KOP_SHAKE256, K_CACHED_SEED_FLAG | (nonce as u32), 32)
                                }
                                K0Job::ExplicitPrf { nonce, .. } => nonce as u32,
                                K0Job::SampleNtt { row, col, .. } => {
                                    (row as u32) | ((col as u32) << 8)
                                }
                            };
                            self.push_word(0, last_w);
                            k0.phase = BankPhase::WaitOutputReady;
                            progressed = true;
                        }
                    }
                    BankPhase::WaitOutputReady => {
                        if lvl0 >= 2 {
                            if let Some(stream) = job.stream() {
                                rdy |= 1u16 << stream;
                                k0.phase = BankPhase::WaitDirectDrain;
                            } else {
                                k0.phase = BankPhase::PopOutput { pos: 0 };
                            }
                            progressed = true;
                        }
                    }
                    BankPhase::PopOutput { mut pos } => {
                        if lvl0 > 0 {
                            if pos + 1 < 16 {
                                let start = pos;
                                let end = (pos + (lvl0 as usize)).min(15);
                                while pos < end {
                                    let w = self.pop_word_streaming(0);
                                    if pos < 8 {
                                        let off = pos * 4;
                                        ss_out[off..off + 4].copy_from_slice(&w.to_le_bytes());
                                    } else {
                                        self.work.r_seed[pos - 8] = w;
                                    }
                                    pos += 1;
                                }
                                if pos - start == lvl0 as usize {
                                    let _ = self.fifo_level(0);
                                    self.cdc_pace_pop();
                                }
                                k0.phase = BankPhase::PopOutput { pos };
                            } else {
                                self.work.r_seed[7] = self.pop_word_final(0, lvl0)?;
                                k0.job += 1;
                                k0.phase = K0_JOBS[job_idx + 1].initial_phase();
                            }
                            progressed = true;
                        }
                    }
                    BankPhase::WaitDirectDrain => {
                        if let Some(stream) = job.stream() {
                            if (started & (1u16 << stream)) != 0
                                && lvl0 == 0
                                && self.core_dbg_pc(0) == K_CMD_LOOP_IDLE_PC
                            {
                                self.cdc_pace();
                                if job_idx + 1 < K0_JOBS.len() {
                                    k0.job += 1;
                                    k0.phase = K0_JOBS[job_idx + 1].initial_phase();
                                } else {
                                    k0.phase = BankPhase::Done;
                                }
                                progressed = true;
                            }
                        }
                    }
                    BankPhase::Done => {}
                }
            }

            // --- Core 1 (K1 / FIFO1): 3 buffered SampleNTT -> slots[0..3], then 4 direct -> P ---
            if !k1.is_done() {
                let job_idx = k1.job as usize;
                let job = K1_JOBS[job_idx];
                match k1.phase {
                    BankPhase::PushPrefix { mut pos } => {
                        if lvl1 < 8 {
                            let end = (pos + (8 - lvl1) as usize).min(9);
                            while pos < end {
                                let w = if pos == 0 {
                                    kcmd(KOP_SAMPLE_NTT, 34, 128)
                                } else {
                                    le_u32(rho, pos - 1)
                                };
                                self.push_word(1, w);
                                pos += 1;
                            }
                            if pos == 9 {
                                k1.phase = BankPhase::WaitEmptyBeforeLast;
                            } else {
                                k1.phase = BankPhase::PushPrefix { pos };
                            }
                            progressed = true;
                        }
                    }
                    BankPhase::WaitEmptyBeforeLast => {
                        if lvl1 == 0 {
                            self.push_word(1, (job.row as u32) | ((job.col as u32) << 8));
                            k1.phase = BankPhase::WaitOutputReady;
                            progressed = true;
                        }
                    }
                    BankPhase::WaitOutputReady => {
                        if lvl1 >= 2 {
                            match job.dest {
                                K1Dest::Slot(_) => {
                                    k1.phase = BankPhase::PopOutput { pos: 0 };
                                }
                                K1Dest::Stream(stream) => {
                                    rdy |= 1u16 << stream;
                                    k1.phase = BankPhase::WaitDirectDrain;
                                }
                            }
                            progressed = true;
                        }
                    }
                    BankPhase::PopOutput { mut pos } => {
                        if let K1Dest::Slot(slot) = job.dest {
                            if lvl1 > 0 {
                                if pos + 1 < 128 {
                                    let start = pos;
                                    let end = (pos + (lvl1 as usize)).min(127);
                                    while pos < end {
                                        self.work.slots[slot as usize][pos] =
                                            self.pop_word_streaming(1);
                                        pos += 1;
                                    }
                                    if pos - start == lvl1 as usize {
                                        let _ = self.fifo_level(1);
                                        self.cdc_pace_pop();
                                    }
                                    k1.phase = BankPhase::PopOutput { pos };
                                } else {
                                    self.work.slots[slot as usize][127] =
                                        self.pop_word_final(1, lvl1)?;
                                    slot_rdy |= 1u8 << slot;
                                    if job_idx + 1 < K1_JOBS.len() {
                                        k1.job += 1;
                                        k1.phase = BankPhase::PushPrefix { pos: 0 };
                                    } else {
                                        k1.phase = BankPhase::Done;
                                    }
                                }
                                progressed = true;
                            }
                        }
                    }
                    BankPhase::WaitDirectDrain => {
                        if let K1Dest::Stream(stream) = job.dest {
                            if (started & (1u16 << stream)) != 0
                                && lvl1 == 0
                                && self.core_dbg_pc(1) == K_CMD_LOOP_IDLE_PC
                            {
                                self.cdc_pace();
                                if job_idx + 1 < K1_JOBS.len() {
                                    k1.job += 1;
                                    k1.phase = BankPhase::PushPrefix { pos: 0 };
                                } else {
                                    k1.phase = BankPhase::Done;
                                }
                                progressed = true;
                            }
                        }
                    }
                    BankPhase::Done => {}
                }
            }

            // --- Core 2 (P / FIFO2) ---
            if !p.is_done() {
                let step_idx = p.step as usize;
                let step = POLY_STEPS[step_idx];
                match p.phase {
                    PolyPhase::WaitDep => {
                        let dep_ok = match step {
                            PolyStep::DirectCmd { stream, .. } => (rdy & (1u16 << stream)) != 0,
                            PolyStep::BmacSlot { idx, .. } => (slot_rdy & (1u8 << idx)) != 0,
                            _ => true,
                        };
                        if dep_ok {
                            p.phase = match step {
                                PolyStep::StoreSlot { .. } | PolyStep::EncCompCt { .. } => {
                                    PolyPhase::WaitEmptyBeforeOutCmd
                                }
                                _ => PolyPhase::PushTx { pos: 0 },
                            };
                            progressed = true;
                        }
                    }
                    PolyPhase::PushTx { mut pos } => {
                        if lvl2 < 8 {
                            let free = (8 - lvl2) as usize;
                            let total = match step {
                                PolyStep::DirectCmd { .. } | PolyStep::SingleCmd { .. } => 1usize,
                                PolyStep::LoadSlot { .. } | PolyStep::BmacSlot { .. } => 129usize,
                                PolyStep::BmacEk12 { .. } => 97usize,
                                PolyStep::DecDecompM => 9usize,
                                PolyStep::StoreSlot { .. } | PolyStep::EncCompCt { .. } => {
                                    unreachable!()
                                }
                            };
                            let end = (pos + free).min(total);
                            match step {
                                PolyStep::DirectCmd { cmd, .. } | PolyStep::SingleCmd { cmd } => {
                                    self.push_word(2, cmd);
                                    pos = 1;
                                }
                                PolyStep::LoadSlot { idx } | PolyStep::BmacSlot { idx, .. } => {
                                    let cmd = match step {
                                        PolyStep::LoadSlot { .. } => pcmd(PCMD_LOAD, 1 | (2 << 1)),
                                        PolyStep::BmacSlot { mode, .. } => {
                                            pcmd(PCMD_BMAC, (mode as u32) | (2 << 2))
                                        }
                                        _ => unreachable!(),
                                    };
                                    while pos < end {
                                        let w = if pos == 0 {
                                            cmd
                                        } else {
                                            self.work.slots[idx as usize][pos - 1]
                                        };
                                        self.push_word(2, w);
                                        pos += 1;
                                    }
                                }
                                PolyStep::BmacEk12 { .. } | PolyStep::DecDecompM => {
                                    let (cmd, bytes) = match step {
                                        PolyStep::BmacEk12 { ek_idx, mode } => (
                                            pcmd(PCMD_BMAC, (mode as u32) | (5 << 2)),
                                            &ek[384 * (ek_idx as usize)
                                                ..384 * (ek_idx as usize + 1)],
                                        ),
                                        PolyStep::DecDecompM => {
                                            (pcmd(PCMD_DEC_DECOMP, KIND_D1 | (0 << 2) | 8), &m[..])
                                        }
                                        _ => unreachable!(),
                                    };
                                    while pos < end {
                                        let w = if pos == 0 { cmd } else { le_u32(bytes, pos - 1) };
                                        self.push_word(2, w);
                                        pos += 1;
                                    }
                                }
                                PolyStep::StoreSlot { .. } | PolyStep::EncCompCt { .. } => {
                                    unreachable!()
                                }
                            }
                            if pos == total {
                                if let PolyStep::DirectCmd { stream, .. } = step {
                                    started |= 1u16 << stream;
                                }
                                if step_idx + 1 < POLY_STEPS.len() {
                                    p.step += 1;
                                    p.phase = PolyPhase::WaitDep;
                                } else {
                                    p.phase = PolyPhase::Done;
                                }
                            } else {
                                p.phase = PolyPhase::PushTx { pos };
                            }
                            progressed = true;
                        }
                    }
                    PolyPhase::WaitEmptyBeforeOutCmd => {
                        if lvl2 == 0 {
                            let cmd = match step {
                                PolyStep::StoreSlot { .. } => pcmd(PCMD_STORE, 1),
                                PolyStep::EncCompCt { kind, .. } => {
                                    pcmd(PCMD_ENC_COMP, (kind as u32) | (0 << 2) | 128)
                                }
                                _ => unreachable!(),
                            };
                            self.push_word(2, cmd);
                            p.phase = PolyPhase::WaitOutputReady;
                            progressed = true;
                        }
                    }
                    PolyPhase::WaitOutputReady => {
                        if lvl2 >= 2 {
                            p.phase = PolyPhase::PopOutput { pos: 0 };
                            progressed = true;
                        }
                    }
                    PolyPhase::PopOutput { mut pos } => {
                        if lvl2 > 0 {
                            let total = match step {
                                PolyStep::StoreSlot { .. } => 128usize,
                                PolyStep::EncCompCt { words, .. } => words as usize,
                                _ => unreachable!(),
                            };
                            if pos + 1 < total {
                                let start = pos;
                                let end = (pos + (lvl2 as usize)).min(total - 1);
                                match step {
                                    PolyStep::StoreSlot { idx } => {
                                        while pos < end {
                                            self.work.slots[idx as usize][pos] =
                                                self.pop_word_streaming(2);
                                            pos += 1;
                                        }
                                    }
                                    PolyStep::EncCompCt { byte_off, .. } => {
                                        let base = byte_off as usize;
                                        while pos < end {
                                            let w = self.pop_word_streaming(2);
                                            let off = base + pos * 4;
                                            ct_out[off..off + 4].copy_from_slice(&w.to_le_bytes());
                                            pos += 1;
                                        }
                                    }
                                    _ => unreachable!(),
                                }
                                if pos - start == lvl2 as usize {
                                    let _ = self.fifo_level(2);
                                    self.cdc_pace_pop();
                                }
                                p.phase = PolyPhase::PopOutput { pos };
                            } else {
                                let w = self.pop_word_final(2, lvl2)?;
                                match step {
                                    PolyStep::StoreSlot { idx } => {
                                        self.work.slots[idx as usize][pos] = w;
                                    }
                                    PolyStep::EncCompCt { byte_off, .. } => {
                                        let off = (byte_off as usize) + pos * 4;
                                        ct_out[off..off + 4].copy_from_slice(&w.to_le_bytes());
                                    }
                                    _ => unreachable!(),
                                }
                                if step_idx + 1 < POLY_STEPS.len() {
                                    p.step += 1;
                                    p.phase = PolyPhase::WaitDep;
                                } else {
                                    p.phase = PolyPhase::Done;
                                }
                            }
                            progressed = true;
                        }
                    }
                    PolyPhase::Done => {}
                }
            }

            if progressed {
                idle_polls = 0;
            } else {
                idle_polls += 1;
                if (idle_polls & 0x3F) == 0x3F && self.core012_trap_mask() != 0 {
                    return Err(MlkemError::HardwareFault);
                }
                if idle_polls >= self.poll_limit {
                    return Err(MlkemError::HardwareTimeout);
                }
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    extern crate std;
    use std::collections::VecDeque;
    use std::rc::Rc;
    use std::vec::Vec;

    use super::*;
    use crate::MLKEM768_EK_LEN;

    /// Tagged entry in Baochip-1x's SINGLE shared 8-word bidirectional `regfifo[k]`.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    enum SharedFifoWord {
        HostTx(u32),
        CoreOut(u32),
    }

    /// Per-op CDC pacing state machine (`MLKEM-20-I01`).
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    enum PendingCdcCheck {
        None,
        AfterPush {
            cfginfo_seen: u8,
        },
        AfterStreamingPop {
            bank: usize,
            cfginfo_seen: u8,
            require_flevel_repoll: bool,
            flevel_repolled: bool,
            post_repoll_cfginfo: u8,
            from_burst_ge2: bool,
        },
        AfterFinalPop {
            cfginfo_seen: u8,
        },
    }

    #[derive(Clone)]
    struct MockKeccakCore {
        is_k0: bool,
        cmd_word: Option<u32>,
        in_words_expected: usize,
        in_buf: Vec<u32>,
        out_words_pending: VecDeque<u32>,
        cached_r_seed: [u8; 32],
        /// Models `2K1P-K0-SEED-ALIAS`: once `KOP_SAMPLE_NTT` runs on K0, `K_SEED_BUF` is clobbered!
        seed_buf_clobbered: bool,
        halted: bool,
        cmds_seen: Vec<u32>,
    }

    impl MockKeccakCore {
        fn new(is_k0: bool) -> Self {
            Self {
                is_k0,
                cmd_word: None,
                in_words_expected: 0,
                in_buf: Vec::new(),
                out_words_pending: VecDeque::new(),
                cached_r_seed: [0u8; 32],
                seed_buf_clobbered: false,
                halted: false,
                cmds_seen: Vec::new(),
            }
        }

        fn is_idle_in_cmd_loop(&self, fifo: &VecDeque<SharedFifoWord>) -> bool {
            !self.halted
                && self.cmd_word.is_none()
                && self.out_words_pending.is_empty()
                && fifo.is_empty()
        }

        fn feed_word(&mut self, word: u32, core_id: usize) -> bool {
            if self.cmd_word.is_none() {
                let op = word & 7;
                let in_bytes = (word >> 3) & 0x3FFF;
                self.cmds_seen.push(word);
                if op >= 6 || (!self.is_k0 && op == KOP_H_THEN_G) {
                    self.halted = true;
                    return true;
                }
                self.cmd_word = Some(word);
                self.in_buf.clear();
                self.in_words_expected = match op {
                    KOP_H_THEN_G => 8 + ((in_bytes as usize) + 3) / 4,
                    KOP_SHAKE256 if (in_bytes & K_CACHED_SEED_FLAG) != 0 => 0,
                    _ => ((in_bytes as usize) + 3) / 4,
                };
                if self.in_words_expected == 0 {
                    self.finish_cmd(core_id);
                }
                return false;
            }
            self.in_buf.push(word);
            if self.in_buf.len() == self.in_words_expected {
                self.finish_cmd(core_id);
            }
            false
        }

        fn finish_cmd(&mut self, _core_id: usize) {
            let cmd = self.cmd_word.take().unwrap();
            let op = cmd & 7;
            let in_bytes = ((cmd >> 3) & 0x3FFF) as usize;
            let out_words = ((cmd >> 17) & 0x7FFF) as usize;

            match op {
                KOP_H_THEN_G => {
                    assert!(self.is_k0);
                    assert_eq!(in_bytes, MLKEM768_EK_LEN);
                    let mut m = [0u8; 32];
                    for i in 0..8 {
                        m[4 * i..4 * i + 4].copy_from_slice(&self.in_buf[i].to_le_bytes());
                    }
                    let mut ek = Vec::with_capacity(MLKEM768_EK_LEN);
                    for &w in &self.in_buf[8..8 + 296] {
                        ek.extend_from_slice(&w.to_le_bytes());
                    }
                    let h_ek = crate::keccak::sha3_256(&ek);
                    let mut kr = [0u8; 64];
                    crate::keccak::sha3_512_pair_into(&m, &h_ek, &mut kr);
                    self.cached_r_seed.copy_from_slice(&kr[32..64]);
                    self.seed_buf_clobbered = false;
                    for i in 0..16 {
                        let w = u32::from_le_bytes([
                            kr[4 * i],
                            kr[4 * i + 1],
                            kr[4 * i + 2],
                            kr[4 * i + 3],
                        ]);
                        self.out_words_pending.push_back(w);
                    }
                }
                KOP_SHAKE256 => {
                    let mut seed = [0u8; 32];
                    let nonce: u8;
                    if (in_bytes & (K_CACHED_SEED_FLAG as usize)) != 0 {
                        assert!(self.is_k0, "Only K0 caches r_seed in 2K+1P!");
                        assert!(
                            !self.seed_buf_clobbered,
                            "2K1P-K0-SEED-ALIAS VIOLATION: cached PRF issued AFTER KOP_SAMPLE_NTT!"
                        );
                        seed = self.cached_r_seed;
                        nonce = (in_bytes & 0xFF) as u8;
                    } else {
                        assert_eq!(in_bytes, 33);
                        for i in 0..8 {
                            seed[4 * i..4 * i + 4].copy_from_slice(&self.in_buf[i].to_le_bytes());
                        }
                        nonce = (self.in_buf[8] & 0xFF) as u8;
                    }
                    let mut prf = [0u32; 32];
                    crate::keccak::shake256_prf_words(&seed, nonce, &mut prf);
                    assert_eq!(out_words, 32);
                    for &w in &prf {
                        self.out_words_pending.push_back(w);
                    }
                }
                KOP_SAMPLE_NTT => {
                    assert_eq!(in_bytes, 34);
                    // Model `2K1P-K0-SEED-ALIAS`: 512 B K_OUT_BUF overlaps K_SEED_BUF!
                    self.seed_buf_clobbered = true;
                    let mut rho = [0u8; 32];
                    for i in 0..8 {
                        rho[4 * i..4 * i + 4].copy_from_slice(&self.in_buf[i].to_le_bytes());
                    }
                    let b0 = (self.in_buf[8] & 0xFF) as u8;
                    let b1 = ((self.in_buf[8] >> 8) & 0xFF) as u8;
                    let mut xof = crate::keccak::Shake128::empty();
                    xof.init_mlkem(&rho, b0, b1);
                    let mut coeffs = [0u16; 256];
                    let mut j = 0usize;
                    let mut blk = [0u8; 168];
                    while j < 256 {
                        xof.squeeze_bytes(&mut blk);
                        let mut off = 0usize;
                        while off < 168 && j < 256 {
                            let d1 = (blk[off] as u16) | (((blk[off + 1] & 0x0F) as u16) << 8);
                            let d2 = ((blk[off + 1] >> 4) as u16) | ((blk[off + 2] as u16) << 4);
                            off += 3;
                            if d1 < 3329 {
                                coeffs[j] = d1;
                                j += 1;
                            }
                            if d2 < 3329 && j < 256 {
                                coeffs[j] = d2;
                                j += 1;
                            }
                        }
                    }
                    for i in 0..128 {
                        let w = (coeffs[2 * i] as u32) | ((coeffs[2 * i + 1] as u32) << 16);
                        self.out_words_pending.push_back(w);
                    }
                }
                other => panic!("Unexpected mock Keccak op {other}"),
            }
        }
    }

    /// Strict RTL-faithful mock `2K+1P` BIO-BDMA bus modeling:
    /// - Persistent active Core 3 GHASH (`SFR_CTRL[3] == 1`, `IMEM3`, `FIFO3`, etc.).
    /// - Real shared 8-word bidirectional `regfifo[0..2]` (`MLKEM-17-C01`).
    /// - Real `2K1P-K0-SEED-ALIAS` detection (panics if cached PRF is used after `KOP_SAMPLE_NTT`!).
    /// - Real `SFR_DBG` PC modeling (`0x000c` when K0/K1 idle in `.Lcmd_loop`, `0x03ac`/`0x0320`
    ///   while flushing/waiting for FIFO empty, advancing while busy!).
    /// - `BLEP-002`, `BLEP-003`, `MED-03`, `XAUD-04-04` per-op CDC pacing checks.
    struct MockBio3Bus {
        sfr_ctrl: u32,
        sfr_config: u32,
        sfr_elevel: u32,
        sfr_etype: u32,
        sfr_extclock: u32,
        sfr_event_status: u32,
        sfr_qdiv: [u32; 4],
        sfr_dbg: [u32; 4],
        imem: [[u32; BIO_IMEM_WORDS]; 4],
        shared_fifo: [VecDeque<SharedFifoWord>; 3],
        k_cores: [MockKeccakCore; 2],
        p_cmd: Option<u32>,
        p_in_bank: usize,
        p_in_rem: usize,
        p_out_pending: VecDeque<u32>,
        p_halted: bool,
        p_cmds_seen: Vec<u32>,
        p_emit_seq: u32,
        consume_delay: [u8; 3],
        consume_period: u8,
        unstable_pc_reads_left: u8,
        fail_halt_ctrl: bool,
        fail_trap_on_halt: bool,
        cfginfo_override: Option<u32>,
        slow_out_refill: bool,
        out_delay: [u8; 3],
        pending_cdc: PendingCdcCheck,
        last_reported_flevel: [u8; 3],
        last_flevel_snapshot: [u8; 3],
        verified_push_paces: usize,
        verified_streaming_pop_paces: usize,
        prev_lvl_1_repolls: usize,
        burst_ge2_drain_pops: usize,
        burst_ge2_drain_repolls: usize,
        config_writes: usize,
        prev_lvl_1_pops: usize,
        p_cmds_at_k1_a02_start: usize,
        fifo3_level: u8,
        imem_code_writes: [usize; 3],
        imem_tail_writes: [usize; 3],
        imem_reads: [usize; 3],
        imem_word0_reads: [usize; 3],
        configure_qdiv_writes: usize,
        ctrl_halt_writes: usize,
        fifo_clr_writes: usize,
        event_clr_writes: usize,
        flevel_reads: usize,
        cfginfo_reads: usize,
    }

    impl MockBio3Bus {
        fn new_with_core3_active() -> Self {
            let mut imem = [[0u32; BIO_IMEM_WORDS]; 4];
            for i in 0..BIO_IMEM_WORDS {
                imem[3][i] = 0xC300_0000 | (i as u32);
            }
            Self {
                sfr_ctrl: 0x08, // Core 3 ACTIVE!
                sfr_config: 0x300,
                sfr_elevel: 0x7500_0000,
                sfr_etype: 0x00C0_C0C0,
                sfr_extclock: 0x0000_000F,
                sfr_event_status: 0x00AA_AA00,
                sfr_qdiv: [0x1111, 0x2222, 0x3333, 0xDEAD_C300],
                sfr_dbg: [0x0100, 0x0200, 0x0300, 0x0400],
                imem,
                shared_fifo: [VecDeque::new(), VecDeque::new(), VecDeque::new()],
                k_cores: [MockKeccakCore::new(true), MockKeccakCore::new(false)],
                p_cmd: None,
                p_in_bank: 2,
                p_in_rem: 0,
                p_out_pending: VecDeque::new(),
                p_halted: false,
                p_cmds_seen: Vec::new(),
                p_emit_seq: 0,
                consume_delay: [0; 3],
                consume_period: 1,
                unstable_pc_reads_left: 0,
                fail_halt_ctrl: false,
                fail_trap_on_halt: false,
                cfginfo_override: None,
                slow_out_refill: false,
                out_delay: [0; 3],
                pending_cdc: PendingCdcCheck::None,
                last_reported_flevel: [0; 3],
                last_flevel_snapshot: [0; 3],
                verified_push_paces: 0,
                verified_streaming_pop_paces: 0,
                prev_lvl_1_repolls: 0,
                burst_ge2_drain_pops: 0,
                burst_ge2_drain_repolls: 0,
                config_writes: 0,
                prev_lvl_1_pops: 0,
                p_cmds_at_k1_a02_start: 0,
                fifo3_level: 5,
                imem_code_writes: [0; 3],
                imem_tail_writes: [0; 3],
                imem_reads: [0; 3],
                imem_word0_reads: [0; 3],
                configure_qdiv_writes: 0,
                ctrl_halt_writes: 0,
                fifo_clr_writes: 0,
                event_clr_writes: 0,
                flevel_reads: 0,
                cfginfo_reads: 0,
            }
        }

        fn reset_imem_counters(&mut self) {
            self.imem_code_writes = [0; 3];
            self.imem_tail_writes = [0; 3];
            self.imem_reads = [0; 3];
            self.imem_word0_reads = [0; 3];
            self.configure_qdiv_writes = 0;
            self.ctrl_halt_writes = 0;
            self.fifo_clr_writes = 0;
            self.event_clr_writes = 0;
            self.flevel_reads = 0;
            self.cfginfo_reads = 0;
        }

        fn total_imem_code_writes(&self) -> usize {
            self.imem_code_writes.iter().sum()
        }

        fn total_imem_tail_writes(&self) -> usize {
            self.imem_tail_writes.iter().sum()
        }

        fn total_imem_reads(&self) -> usize {
            self.imem_reads.iter().sum()
        }

        fn total_imem_word0_reads(&self) -> usize {
            self.imem_word0_reads.iter().sum()
        }

        fn enforce_pending_cdc(&mut self, is_flevel_read: bool) -> Option<usize> {
            match self.pending_cdc {
                PendingCdcCheck::None => None,
                PendingCdcCheck::AfterPush { cfginfo_seen } => {
                    assert!(
                        cfginfo_seen >= 1,
                        "MLKEM-20-I01 CDC violation: push followed by only {cfginfo_seen} SFR_CFGINFO reads (need >= 1)"
                    );
                    self.verified_push_paces += 1;
                    self.pending_cdc = PendingCdcCheck::None;
                    None
                }
                PendingCdcCheck::AfterStreamingPop {
                    bank,
                    cfginfo_seen,
                    require_flevel_repoll,
                    flevel_repolled,
                    post_repoll_cfginfo,
                    from_burst_ge2,
                } => {
                    assert!(
                        cfginfo_seen >= 1,
                        "MLKEM-20-I01 CDC violation: streaming pop on bank {bank} followed by only {cfginfo_seen} SFR_CFGINFO reads (need >= 1)"
                    );
                    if is_flevel_read && require_flevel_repoll && !flevel_repolled {
                        self.prev_lvl_1_repolls += 1;
                        if from_burst_ge2 {
                            self.burst_ge2_drain_repolls += 1;
                        }
                        self.pending_cdc = PendingCdcCheck::AfterStreamingPop {
                            bank,
                            cfginfo_seen,
                            require_flevel_repoll: true,
                            flevel_repolled: true,
                            post_repoll_cfginfo: 0,
                            from_burst_ge2,
                        };
                        return Some(bank);
                    }
                    if require_flevel_repoll {
                        assert!(
                            flevel_repolled,
                            "MLKEM-20-I01 CDC violation: streaming pop on bank {bank} with prev_lvl == 1 skipped SFR_FLEVEL re-poll"
                        );
                        assert!(
                            post_repoll_cfginfo >= 2 && cfginfo_seen >= 3,
                            "MLKEM-20-I01 CDC violation: prev_lvl == 1 re-poll on bank {bank} missing post-repoll 2x SFR_CFGINFO reads (post={post_repoll_cfginfo}, total={cfginfo_seen})"
                        );
                    }
                    self.verified_streaming_pop_paces += 1;
                    self.pending_cdc = PendingCdcCheck::None;
                    None
                }
                PendingCdcCheck::AfterFinalPop { cfginfo_seen } => {
                    assert!(
                        cfginfo_seen >= 2,
                        "MLKEM-20-I01 CDC violation: phase-final pop followed by {cfginfo_seen} SFR_CFGINFO reads (need >= 2)"
                    );
                    self.pending_cdc = PendingCdcCheck::None;
                    None
                }
            }
        }

        fn refill_fifo_from_queue(
            fifo: &mut VecDeque<SharedFifoWord>,
            pending: &mut VecDeque<u32>,
            slow_out_refill: bool,
            out_delay: &mut u8,
        ) {
            if pending.is_empty() {
                return;
            }
            let has_host_tx = fifo.iter().any(|w| matches!(w, SharedFifoWord::HostTx(_)));
            if has_host_tx {
                return;
            }
            if slow_out_refill {
                if fifo.is_empty() && pending.len() >= 2 {
                    for _ in 0..2 {
                        if let Some(w) = pending.pop_front() {
                            fifo.push_back(SharedFifoWord::CoreOut(w));
                        }
                    }
                    *out_delay = 12;
                } else if *out_delay > 0 {
                    *out_delay -= 1;
                } else if fifo.len() < 8 {
                    if let Some(w) = pending.pop_front() {
                        fifo.push_back(SharedFifoWord::CoreOut(w));
                        *out_delay = 12;
                    }
                }
            } else {
                while fifo.len() < 8 {
                    if let Some(w) = pending.pop_front() {
                        fifo.push_back(SharedFifoWord::CoreOut(w));
                    } else {
                        break;
                    }
                }
            }
        }

        fn tick_cores(&mut self) {
            // Tick K0 and K1 (banks 0 and 1).
            for k in 0..2 {
                if (self.sfr_ctrl & (1 << k)) == 0 || self.k_cores[k].halted {
                    continue;
                }
                if !self.k_cores[k].out_words_pending.is_empty() {
                    // Busy flushing output (`PC != 0x000c` -> WaitDirectDrain MUST wait even under slow_out_refill!)
                    self.sfr_dbg[k] = if k == 0 { 0x03ac } else { 0x0320 };
                    Self::refill_fifo_from_queue(
                        &mut self.shared_fifo[k],
                        &mut self.k_cores[k].out_words_pending,
                        self.slow_out_refill,
                        &mut self.out_delay[k],
                    );
                    continue;
                }

                if matches!(self.shared_fifo[k].front(), Some(SharedFifoWord::HostTx(_))) {
                    self.sfr_dbg[k] = 0x0100;
                    if self.consume_delay[k] > 0 {
                        self.consume_delay[k] -= 1;
                    } else if let Some(SharedFifoWord::HostTx(w)) = self.shared_fifo[k].pop_front() {
                        self.consume_delay[k] = self.consume_period;
                        let trapped = self.k_cores[k].feed_word(w, k);
                        if k == 1
                            && self.k_cores[1].cmds_seen.len() == 4
                            && self.p_cmds_at_k1_a02_start == 0
                        {
                            self.p_cmds_at_k1_a02_start = self.p_cmds_seen.len();
                        }
                        if trapped && !self.fail_trap_on_halt {
                            self.sfr_dbg[k] = SFR_DBG_TRAP_BIT | if k == 0 { 0x03ec } else { 0x0360 };
                        }
                    }
                } else if self.k_cores[k].is_idle_in_cmd_loop(&self.shared_fifo[k]) {
                    self.sfr_dbg[k] = K_CMD_LOOP_IDLE_PC;
                } else {
                    // Waiting in `.Lwait_fifo_empty` while CoreOut words remain in shared_fifo[k].
                    self.sfr_dbg[k] = if k == 0 { 0x03ac } else { 0x0320 };
                }
            }

            // Tick P (Core 2 / bank 2).
            if (self.sfr_ctrl & (1 << 2)) == 0 || self.p_halted {
                return;
            }
            if !self.p_out_pending.is_empty() {
                self.sfr_dbg[2] = 0x0098;
                Self::refill_fifo_from_queue(
                    &mut self.shared_fifo[2],
                    &mut self.p_out_pending,
                    self.slow_out_refill,
                    &mut self.out_delay[2],
                );
                return;
            }

            if self.p_in_rem > 0 {
                self.sfr_dbg[2] = 0x0200;
                let src = self.p_in_bank;
                if src < 2 {
                    match self.shared_fifo[src].front() {
                        Some(SharedFifoWord::CoreOut(_)) => {
                            let _ = self.shared_fifo[src].pop_front();
                            self.p_in_rem -= 1;
                            if self.p_in_rem == 0 {
                                self.p_cmd = None;
                            }
                        }
                        Some(SharedFifoWord::HostTx(w)) => {
                            let w = *w;
                            panic!(
                                "MLKEM-17-C01 direct-stream collision: P read HostTx 0x{w:08x} from FIFO{src}!"
                            );
                        }
                        None => {}
                    }
                } else if matches!(self.shared_fifo[2].front(), Some(SharedFifoWord::HostTx(_))) {
                    let _ = self.shared_fifo[2].pop_front();
                    self.p_in_rem -= 1;
                    if self.p_in_rem == 0 {
                        self.p_cmd = None;
                    }
                }
                return;
            }

            if matches!(self.shared_fifo[2].front(), Some(SharedFifoWord::HostTx(_))) {
                self.sfr_dbg[2] = 0x0100;
                if self.consume_delay[2] > 0 {
                    self.consume_delay[2] -= 1;
                } else if let Some(SharedFifoWord::HostTx(word)) = self.shared_fifo[2].pop_front() {
                    self.consume_delay[2] = self.consume_period;
                    self.p_cmds_seen.push(word);
                    let cmd = word & 0xF;
                    let arg = word >> 4;
                    match cmd {
                        PCMD_LOAD => {
                            let src = ((arg >> 1) & 3) as usize;
                            assert!(src <= 2);
                            self.p_cmd = Some(word);
                            self.p_in_bank = src;
                            self.p_in_rem = 128;
                        }
                        PCMD_STORE => {
                            self.p_emit_seq += 1;
                            for i in 0..128u32 {
                                self.p_out_pending
                                    .push_back(0x5000_0000 | (self.p_emit_seq << 16) | i);
                            }
                        }
                        PCMD_CBD => {
                            let src = ((arg >> 4) & 3) as usize;
                            assert!(src <= 2);
                            self.p_cmd = Some(word);
                            self.p_in_bank = src;
                            self.p_in_rem = 32;
                        }
                        PCMD_NTT | PCMD_INTT => {}
                        PCMD_BMAC => {
                            let src_sel = (arg >> 2) & 7;
                            let (bank, nwords) = match src_sel {
                                0 => (0usize, 128usize),
                                1 => (1usize, 128usize),
                                2 => (2usize, 128usize),
                                5 => (2usize, 96usize),
                                other => panic!("Unexpected BMAC src_sel={other}"),
                            };
                            self.p_cmd = Some(word);
                            self.p_in_bank = bank;
                            self.p_in_rem = nwords;
                        }
                        PCMD_ENC_COMP => {
                            let kind = arg & 3;
                            let nwords = match kind {
                                KIND_DV => 32u32,
                                KIND_DU => 80u32,
                                other => panic!("Unexpected ENC_COMP kind={other}"),
                            };
                            self.p_emit_seq += 1;
                            for i in 0..nwords {
                                self.p_out_pending
                                    .push_back(0xC000_0000 | (self.p_emit_seq << 16) | i);
                            }
                        }
                        PCMD_DEC_DECOMP => {
                            let kind = arg & 3;
                            let nwords = match kind {
                                KIND_D1 => 8usize,
                                other => panic!("Unexpected DEC_DECOMP kind={other}"),
                            };
                            self.p_cmd = Some(word);
                            self.p_in_bank = 2;
                            self.p_in_rem = nwords;
                        }
                        PCMD_HALT | 3 | 10 | 12 | 13 | 14 => {
                            self.p_halted = true;
                            if !self.fail_trap_on_halt {
                                self.sfr_dbg[2] = SFR_DBG_TRAP_BIT | 0x00c8;
                            }
                        }
                        other => panic!("Unexpected P opcode {other}"),
                    }
                }
            } else if self.shared_fifo[2].is_empty() {
                // P `.Lcmd_loop` idle PC (`0x0020`).
                self.sfr_dbg[2] = 0x0020;
            }
        }

        fn assert_core3_untouched_only(&self) {
            assert_eq!(self.sfr_ctrl & 0x08, 0x08, "Core 3 enable bit was disturbed!");
            assert_eq!(
                self.sfr_elevel & 0xFF00_0000,
                0x7500_0000,
                "FIFO 3 ELEVEL nibbles were modified!"
            );
            assert_eq!(
                self.sfr_etype & 0x00C0_C0C0,
                0x00C0_C0C0,
                "FIFO 3 ETYPE bits were modified!"
            );
            assert_eq!(
                self.sfr_extclock & 0x08,
                0x08,
                "Core 3 EXTCLOCK bit was modified!"
            );
            assert_eq!(
                self.sfr_event_status & 0x00FF_FFC0,
                0x00AA_AA00,
                "Non-ML-KEM event bits 6..23 were modified!"
            );
            assert_eq!(
                self.sfr_qdiv[3], 0xDEAD_C300,
                "Core 3 SFR_QDIV3 was modified!"
            );
            assert_eq!(self.config_writes, 0, "SFR_CONFIG must NEVER be written!");
            for i in 0..BIO_IMEM_WORDS {
                assert_eq!(
                    self.imem[3][i],
                    0xC300_0000 | (i as u32),
                    "Core 3 IMEM3 word {i} was modified!"
                );
            }
        }

        fn assert_imem012_all_zero(&self) {
            for c in 0..3 {
                assert!(
                    self.imem[c].iter().all(|&w| w == 0),
                    "IMEM{c} was not scrubbed to zero!"
                );
            }
        }

        fn assert_imem012_warm_and_stacks_scrubbed(&self) {
            for (c, &bin) in BAOWEB_2K1P_768_BINS.iter().enumerate() {
                let image_words = bin.len() / 4;
                for (widx, chunk) in bin.chunks_exact(4).enumerate() {
                    let expected = u32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]);
                    assert_eq!(
                        self.imem[c][widx], expected,
                        "Warm IMEM{c} image word {widx} corrupted!"
                    );
                }
                for widx in image_words..BIO_IMEM_WORDS {
                    assert_eq!(
                        self.imem[c][widx], 0,
                        "Warm IMEM{c} stack tail word {widx} was NOT scrubbed to zero!"
                    );
                }
            }
        }

        fn assert_core3_untouched(&self) {
            self.assert_core3_untouched_only();
            self.assert_imem012_all_zero();
        }
    }

    struct RefCellMockBus(Rc<core::cell::RefCell<MockBio3Bus>>);

    impl RefCellMockBus {
        fn new() -> Self {
            Self(Rc::new(core::cell::RefCell::new(
                MockBio3Bus::new_with_core3_active(),
            )))
        }
    }

    impl BioBus for RefCellMockBus {
        fn read_sfr(&self, reg_offset: u32) -> u32 {
            assert!(
                !offset::is_blep003_write_only(reg_offset),
                "BLEP-003 violation: read of write-only SFR 0x{reg_offset:02x}"
            );
            assert_ne!(reg_offset, offset::SFR_RXF3, "FIFO 3 violation: read SFR_RXF3!");
            assert_ne!(reg_offset, offset::SFR_DBG3, "Core 3 violation: read SFR_DBG3!");
            assert_ne!(reg_offset, offset::SFR_QDIV3, "Core 3 violation: read SFR_QDIV3!");

            let mut m = self.0.borrow_mut();
            if reg_offset == offset::SFR_CFGINFO {
                m.cfginfo_reads += 1;
                match &mut m.pending_cdc {
                    PendingCdcCheck::AfterPush { cfginfo_seen }
                    | PendingCdcCheck::AfterFinalPop { cfginfo_seen } => {
                        *cfginfo_seen = cfginfo_seen.saturating_add(1);
                    }
                    PendingCdcCheck::AfterStreamingPop {
                        cfginfo_seen,
                        flevel_repolled,
                        post_repoll_cfginfo,
                        ..
                    } => {
                        *cfginfo_seen = cfginfo_seen.saturating_add(1);
                        if *flevel_repolled {
                            *post_repoll_cfginfo = post_repoll_cfginfo.saturating_add(1);
                        }
                    }
                    PendingCdcCheck::None => {}
                }
                m.tick_cores();
                return m.cfginfo_override.unwrap_or(BIO_CFGINFO_EXPECTED);
            }

            if matches!(
                reg_offset,
                offset::SFR_RXF0 | offset::SFR_RXF1 | offset::SFR_RXF2
            ) {
                let bank = ((reg_offset - offset::SFR_RXF0) / 4) as usize;
                match m.shared_fifo[bank].front() {
                    Some(SharedFifoWord::CoreOut(_)) => {}
                    Some(SharedFifoWord::HostTx(w)) => {
                        let w = *w;
                        panic!(
                            "MLKEM-17-C01 bidirectional FIFO collision on bank {bank}: \
                             host popped its own unconsumed TX word 0x{w:08x}!"
                        );
                    }
                    None => panic!("RXF{bank} underflow!"),
                }
                m.enforce_pending_cdc(false);
                let prev_lvl = m.last_reported_flevel[bank];
                m.last_reported_flevel[bank] = prev_lvl.saturating_sub(1);
                let Some(SharedFifoWord::CoreOut(word)) = m.shared_fifo[bank].pop_front() else {
                    unreachable!();
                };
                let pending_empty = if bank < 2 {
                    m.k_cores[bank].out_words_pending.is_empty()
                } else {
                    m.p_out_pending.is_empty()
                };
                let is_streaming = !pending_empty || !m.shared_fifo[bank].is_empty();
                if is_streaming {
                    let require_flevel_repoll = prev_lvl == 1;
                    let from_burst_ge2 =
                        require_flevel_repoll && m.last_flevel_snapshot[bank] >= 2;
                    if require_flevel_repoll {
                        m.prev_lvl_1_pops += 1;
                    }
                    if from_burst_ge2 {
                        m.burst_ge2_drain_pops += 1;
                    }
                    m.pending_cdc = PendingCdcCheck::AfterStreamingPop {
                        bank,
                        cfginfo_seen: 0,
                        require_flevel_repoll,
                        flevel_repolled: false,
                        post_repoll_cfginfo: 0,
                        from_burst_ge2,
                    };
                } else {
                    m.pending_cdc = PendingCdcCheck::AfterFinalPop { cfginfo_seen: 0 };
                }
                m.tick_cores();
                return word;
            }

            m.enforce_pending_cdc(reg_offset == offset::SFR_FLEVEL);
            m.tick_cores();

            match reg_offset {
                offset::SFR_CTRL => m.sfr_ctrl,
                offset::SFR_CONFIG => m.sfr_config,
                offset::SFR_FLEVEL => {
                    m.flevel_reads += 1;
                    let l0 = m.shared_fifo[0].len().min(8) as u8;
                    let l1 = m.shared_fifo[1].len().min(8) as u8;
                    let l2 = m.shared_fifo[2].len().min(8) as u8;
                    m.last_reported_flevel = [l0, l1, l2];
                    m.last_flevel_snapshot = [l0, l1, l2];
                    (l0 as u32)
                        | ((l1 as u32) << 4)
                        | ((l2 as u32) << 8)
                        | ((m.fifo3_level as u32) << 12)
                }
                regs::SFR_ELEVEL => m.sfr_elevel,
                regs::SFR_ETYPE => m.sfr_etype,
                offset::SFR_EVENT_STATUS => m.sfr_event_status,
                offset::SFR_EXTCLOCK => m.sfr_extclock,
                offset::SFR_DBG0 | offset::SFR_DBG1 | offset::SFR_DBG2 => {
                    let c = ((reg_offset - offset::SFR_DBG0) / 4) as usize;
                    if m.unstable_pc_reads_left > 0 {
                        m.unstable_pc_reads_left -= 1;
                        let trap = m.sfr_dbg[c] & SFR_DBG_TRAP_BIT;
                        m.sfr_dbg[c] = trap | ((m.sfr_dbg[c] + 4) & 0x0FFF);
                    }
                    m.sfr_dbg[c]
                }
                other => panic!("Unexpected SFR read at 0x{other:02x}"),
            }
        }

        fn write_sfr(&mut self, reg_offset: u32, value: u32) {
            assert_ne!(reg_offset, offset::SFR_TXF3, "FIFO 3 violation: wrote SFR_TXF3!");
            assert_ne!(reg_offset, offset::SFR_QDIV3, "Core 3 violation: wrote SFR_QDIV3!");
            assert_ne!(reg_offset, offset::SFR_CONFIG, "BLEP-002 violation: wrote SFR_CONFIG!");

            let mut m = self.0.borrow_mut();
            m.enforce_pending_cdc(false);
            match reg_offset {
                offset::SFR_CTRL => {
                    assert_eq!(value & 0x08, 0x08, "Core 3 enable bit was cleared in SFR_CTRL!");
                    assert_eq!(
                        value & 0x880,
                        0,
                        "Core 3 RESTART or CLKDIV_RESTART bit was set in SFR_CTRL!"
                    );
                    if (value & 0x07) == 0 {
                        m.ctrl_halt_writes += 1;
                    }
                    if m.fail_halt_ctrl && (value & 0x07) == 0 {
                        m.sfr_ctrl = value | 0x01;
                    } else {
                        m.sfr_ctrl = value & 0x0F;
                    }
                    if (value & 0x70) != 0 {
                        for c in 0..3 {
                            if (value & (1 << (4 + c))) != 0 {
                                // Verify IMEM image is valid & stack tail was scrubbed clean before
                                // restarting Core `c` from PC=0!
                                let bin = BAOWEB_2K1P_768_BINS[c];
                                let image_words = bin.len() / 4;
                                for (widx, chunk) in bin.chunks_exact(4).enumerate() {
                                    let expected = u32::from_le_bytes([
                                        chunk[0], chunk[1], chunk[2], chunk[3],
                                    ]);
                                    assert_eq!(
                                        m.imem[c][widx], expected,
                                        "Core {c} restarted with invalid IMEM word {widx}!"
                                    );
                                }
                                for widx in image_words..BIO_IMEM_WORDS {
                                    assert_eq!(
                                        m.imem[c][widx], 0,
                                        "Core {c} restarted with dirty stack word {widx}!"
                                    );
                                }
                                // Simulate peak stack RAM `[WARM_STACK_START_WORDS[c]..BIO_IMEM_WORDS]`
                                // being dirtied with secret state while running (`blobs.rs:21`).
                                for widx in WARM_STACK_START_WORDS[c]..BIO_IMEM_WORDS {
                                    m.imem[c][widx] =
                                        0xA55A_0000 | ((c as u32) << 12) | (widx as u32);
                                }
                                m.sfr_dbg[c] = 0;
                                m.shared_fifo[c].clear();
                                m.consume_delay[c] = 0;
                                m.out_delay[c] = 0;
                                if c < 2 {
                                    m.k_cores[c].cmd_word = None;
                                    m.k_cores[c].in_words_expected = 0;
                                    m.k_cores[c].in_buf.clear();
                                    m.k_cores[c].out_words_pending.clear();
                                    m.k_cores[c].cached_r_seed = [0u8; 32];
                                    m.k_cores[c].seed_buf_clobbered = false;
                                    m.k_cores[c].halted = false;
                                } else {
                                    m.p_cmd = None;
                                    m.p_in_bank = 2;
                                    m.p_in_rem = 0;
                                    m.p_out_pending.clear();
                                    m.p_halted = false;
                                    m.p_emit_seq = 0;
                                }
                            }
                        }
                    }
                }
                offset::SFR_FIFO_CLR => {
                    assert_eq!(value & 0x08, 0, "FIFO 3 clear bit was set in SFR_FIFO_CLR!");
                    m.fifo_clr_writes += 1;
                    for b in 0..3 {
                        if (value & (1 << b)) != 0 {
                            m.shared_fifo[b].clear();
                        }
                    }
                }
                offset::SFR_EVENT_CLR => {
                    assert_eq!(
                        value & !BIO_EVENTS_012_MASK,
                        0,
                        "Non-ML-KEM event bits cleared: 0x{value:08x}"
                    );
                    m.event_clr_writes += 1;
                    m.sfr_event_status &= !value;
                }
                offset::SFR_EXTCLOCK => {
                    assert_eq!(value & 0x08, 0x08, "Core 3 EXTCLOCK bit was cleared!");
                    m.sfr_extclock = value;
                }
                offset::SFR_QDIV0 | offset::SFR_QDIV1 | offset::SFR_QDIV2 => {
                    let c = ((reg_offset - offset::SFR_QDIV0) / 4) as usize;
                    m.sfr_qdiv[c] = value;
                    m.configure_qdiv_writes += 1;
                }
                regs::SFR_ELEVEL => {
                    assert_eq!(
                        value & 0xFF00_0000,
                        0x7500_0000,
                        "FIFO 3 ELEVEL nibbles were modified!"
                    );
                    m.sfr_elevel = value;
                }
                regs::SFR_ETYPE => {
                    assert_eq!(
                        value & 0x00C0_C0C0,
                        0x00C0_C0C0,
                        "FIFO 3 ETYPE bits were modified!"
                    );
                    m.sfr_etype = value;
                }
                offset::SFR_TXF0 | offset::SFR_TXF1 | offset::SFR_TXF2 => {
                    let bank = ((reg_offset - offset::SFR_TXF0) / 4) as usize;
                    assert!(
                        m.shared_fifo[bank].len() < 8,
                        "TXF{bank} overflow: pushed while FIFO full (len == 8)!"
                    );
                    m.shared_fifo[bank].push_back(SharedFifoWord::HostTx(value));
                    m.pending_cdc = PendingCdcCheck::AfterPush { cfginfo_seen: 0 };
                }
                other => panic!("Unexpected SFR write at 0x{other:02x} = 0x{value:08x}"),
            }
            m.tick_cores();
        }

        fn read_imem_word(&self, core: BioCore, word_idx: usize) -> u32 {
            assert_ne!(core, BioCore::Core3, "Core 3 IMEM3 read violation!");
            let mut m = self.0.borrow_mut();
            let c = core as usize;
            m.imem_reads[c] += 1;
            if word_idx == 0 {
                m.imem_word0_reads[c] += 1;
            }
            m.imem[c][word_idx]
        }

        fn write_imem_word(&mut self, core: BioCore, word_idx: usize, word: u32) {
            assert_ne!(core, BioCore::Core3, "Core 3 IMEM3 write violation!");
            let mut m = self.0.borrow_mut();
            let c = core as usize;
            assert_eq!(
                m.sfr_ctrl & (1 << c),
                0,
                "IMEM write while Core {} is running!",
                c
            );
            let image_words = BAOWEB_2K1P_768_BINS[c].len() / 4;
            if word_idx < image_words {
                m.imem_code_writes[c] += 1;
            } else {
                m.imem_tail_writes[c] += 1;
            }
            m.imem[c][word_idx] = word;
        }

        fn fence(&self) {}
    }

    #[test]
    fn driver_2k1p_preserves_core3_enforces_causal_turnaround_and_no_k0_seed_alias() {
        let bus = RefCellMockBus::new();
        let mut drv = Bio3Mlkem768Driver::new(bus);

        let ek = [0u8; MLKEM768_EK_LEN];
        let m = [0x42u8; 32];
        let mut ct = [0u8; MLKEM768_CT_LEN];
        let mut ss = [0u8; MLKEM768_SS_LEN];

        drv.encaps(&ek, &m, &mut ct, &mut ss)
            .expect("2K+1P encaps must succeed on strict RTL-faithful MockBio3Bus");

        let (_sw_ct, sw_ss) = crate::sw_encaps::encaps_sw(&ek, &m).unwrap();
        assert_eq!(ss, sw_ss, "K0 KOP_H_THEN_G shared secret must match FIPS 203!");

        // Verify compact 3-slot work buffer was scrubbed to zero on exit!
        assert_eq!(drv.work.r_seed, [0u32; 8]);
        assert!(drv.work.slots.iter().all(|p| p.iter().all(|&w| w == 0)));
        assert_eq!(core::mem::size_of::<Poly3Scratch>(), 1568);

        let bus = drv.into_bus();
        let st = bus.0.borrow();
        st.assert_core3_untouched();

        // K0: 1 Phase 1 (H_THEN_G) + 9 Phase 2/3 + 1 HALT = 11 commands!
        assert_eq!(st.k_cores[0].cmds_seen.len(), 11);
        assert_eq!(st.k_cores[0].cmds_seen[0], kcmd(KOP_H_THEN_G, 1184, 16));
        assert_eq!(st.k_cores[0].cmds_seen[1], kcmd(KOP_SHAKE256, K_CACHED_SEED_FLAG | 0, 32));
        assert_eq!(st.k_cores[0].cmds_seen[2], kcmd(KOP_SHAKE256, K_CACHED_SEED_FLAG | 1, 32));
        assert_eq!(st.k_cores[0].cmds_seen[3], kcmd(KOP_SHAKE256, K_CACHED_SEED_FLAG | 2, 32));
        assert_eq!(st.k_cores[0].cmds_seen[4], kcmd(KOP_SHAKE256, K_CACHED_SEED_FLAG | 3, 32));
        assert_eq!(st.k_cores[0].cmds_seen[5], kcmd(KOP_SAMPLE_NTT, 34, 128));
        // Post-SampleNTT PRFs MUST use explicit 33-byte r_seed || nonce (`2K1P-K0-SEED-ALIAS`)!
        assert_eq!(st.k_cores[0].cmds_seen[6], kcmd(KOP_SHAKE256, 33, 32));
        assert_eq!(st.k_cores[0].cmds_seen[7], kcmd(KOP_SHAKE256, 33, 32));
        assert_eq!(st.k_cores[0].cmds_seen[8], kcmd(KOP_SAMPLE_NTT, 34, 128));
        assert_eq!(st.k_cores[0].cmds_seen[9], kcmd(KOP_SHAKE256, 33, 32));
        assert_eq!(st.k_cores[0].cmds_seen[10], kcmd(KOP_HALT, 0, 0));

        // K1: 3 Phase 1 (SampleNTT) + 4 Phase 2/3 (SampleNTT) + 1 HALT = 8 commands!
        assert_eq!(st.k_cores[1].cmds_seen.len(), 8);
        assert_eq!(st.k_cores[1].cmds_seen[7], kcmd(KOP_HALT, 0, 0));

        // P: 37 Phase 2/3 commands + 1 HALT = 38 commands!
        assert_eq!(st.p_cmds_seen.len(), 38);
        assert_eq!(*st.p_cmds_seen.last().unwrap(), pcmd(PCMD_HALT, 0));

        // Unified FSM eliminates the Phase 1 barrier: P MUST already be executing Row 0
        // (`y0`, `BMAC(A[0,0])`, `STORE`, ...) BEFORE K1 finishes A[1,2] and starts A[0,2]!
        assert!(
            st.p_cmds_at_k1_a02_start > 0,
            "Unified 3-core FSM must overlap P Row 0 with K1 A[1,2]!"
        );

        assert!(st.verified_push_paces > 1800);
        assert!(st.verified_streaming_pop_paces > 900);
    }

    #[test]
    fn driver_prev_lvl_1_slow_refill_cdc_repoll_and_dbg_pc_gate_verified() {
        // EVEN when K0/K1 refill 12x slower than P drains (`slow_out_refill = true`),
        // our causal `fifo_level(K) == 0 && dbg_pc(K) == 0x000c` gate prevents ANY collision!
        let bus = RefCellMockBus::new();
        bus.0.borrow_mut().slow_out_refill = true;
        let mut drv = Bio3Mlkem768Driver::new(bus);

        let ek = [0u8; MLKEM768_EK_LEN];
        let m = [0x11u8; 32];
        let mut ct = [0u8; MLKEM768_CT_LEN];
        let mut ss = [0u8; MLKEM768_SS_LEN];

        drv.encaps(&ek, &m, &mut ct, &mut ss)
            .expect("slow refill streaming pops + direct streams must pass with dbg_pc gate!");
        let bus = drv.into_bus();
        let st = bus.0.borrow();
        st.assert_core3_untouched();
        assert!(
            st.prev_lvl_1_pops > 0 && st.prev_lvl_1_repolls == st.prev_lvl_1_pops,
            "every prev_lvl == 1 streaming pop must perform SFR_FLEVEL re-poll"
        );
        assert!(
            st.burst_ge2_drain_pops > 0 && st.burst_ge2_drain_repolls == st.burst_ge2_drain_pops,
            "every lvl >= 2 burst draining to 0 must perform 1 -> 0 SFR_FLEVEL re-poll + 2x SFR_CFGINFO"
        );
        assert!(
            st.prev_lvl_1_pops > st.burst_ge2_drain_pops,
            "slow refill must exercise both lvl == 1 single pops and lvl >= 2 burst drains"
        );
    }

    #[test]
    fn driver_med2_lvl_ge2_burst_drain_repoll_and_1x_cfginfo_burst_budget() {
        // Fast-refill (lvl >= 2 up to lvl == 8) bursts draining all observed words MUST trigger
        // the exact `1 -> 0` CDC repoll (`SFR_FLEVEL` + `2x SFR_CFGINFO`), while normal burst
        // pushes & streaming pops use `1x SFR_CFGINFO` (`OneQuota Neon #40` Rank 3.3).
        let bus = RefCellMockBus::new();
        let mut drv = Bio3Mlkem768Driver::new(bus);

        let ek = [0u8; MLKEM768_EK_LEN];
        let m = [0x55u8; 32];
        let mut ct = [0u8; MLKEM768_CT_LEN];
        let mut ss = [0u8; MLKEM768_SS_LEN];

        // Prime warm IMEM, then measure warm encaps APB budget + MED-2 burst-drain repolls.
        drv.encaps(&ek, &m, &mut ct, &mut ss)
            .expect("cold encaps must satisfy MED-2 burst-drain repolls");
        {
            let st = drv.bus().0.borrow();
            assert!(
                st.burst_ge2_drain_pops > 0 && st.burst_ge2_drain_repolls == st.burst_ge2_drain_pops,
                "fast-refill lvl >= 2 bursts draining to 0 must repoll on every tail (pops={}, repolls={})",
                st.burst_ge2_drain_pops,
                st.burst_ge2_drain_repolls
            );
            assert_eq!(st.prev_lvl_1_repolls, st.prev_lvl_1_pops);
        }

        drv.bus().0.borrow_mut().reset_imem_counters();
        drv.bus().0.borrow_mut().burst_ge2_drain_pops = 0;
        drv.bus().0.borrow_mut().burst_ge2_drain_repolls = 0;
        drv.bus().0.borrow_mut().prev_lvl_1_pops = 0;
        drv.bus().0.borrow_mut().prev_lvl_1_repolls = 0;

        drv.encaps(&ek, &m, &mut ct, &mut ss)
            .expect("warm encaps must satisfy MED-2 burst-drain repolls");
        let bus = drv.into_bus();
        let st = bus.0.borrow();
        st.assert_core3_untouched();
        assert!(
            st.burst_ge2_drain_pops >= 100 && st.burst_ge2_drain_repolls == st.burst_ge2_drain_pops,
            "warm fast-refill lvl >= 2 burst drains must trigger >= 100 exact 1 -> 0 repolls (got {})",
            st.burst_ge2_drain_repolls
        );
        // Before Rank 3.3 (2x SFR_CFGINFO on 2,962 burst ops), warm cfginfo_reads was ~6,050+.
        // With 1x SFR_CFGINFO burst pacing + 2x post-repoll on ~130 burst tails, warm cfginfo_reads
        // must drop well below 3,600!
        assert!(
            st.cfginfo_reads < 3_600,
            "1x SFR_CFGINFO burst pacing should keep warm cfginfo_reads < 3,600 (got {})",
            st.cfginfo_reads
        );
        std::println!(
            "[MED-2 + 1x CFGINFO] warm_cfginfo_reads={}, warm_flevel_reads={}, burst_ge2_drain_pops={}, burst_ge2_drain_repolls={}, prev_lvl_1_pops={}, prev_lvl_1_repolls={}, verified_push_paces={}, verified_streaming_pop_paces={}",
            st.cfginfo_reads,
            st.flevel_reads,
            st.burst_ge2_drain_pops,
            st.burst_ge2_drain_repolls,
            st.prev_lvl_1_pops,
            st.prev_lvl_1_repolls,
            st.verified_push_paces,
            st.verified_streaming_pop_paces,
        );
    }

    #[test]
    fn driver_rejects_invalid_ek_before_touching_bio_mmio() {
        let bus = RefCellMockBus::new();
        let mut drv = Bio3Mlkem768Driver::new(bus);
        let mut bad_ek = [0u8; MLKEM768_EK_LEN];
        bad_ek[0] = 0x01;
        bad_ek[1] = 0x0D; // coeff 0 == 3329
        let mut ct = [0xAAu8; MLKEM768_CT_LEN];
        let mut ss = [0xBBu8; MLKEM768_SS_LEN];
        assert_eq!(
            drv.encaps(&bad_ek, &[0x42u8; 32], &mut ct, &mut ss),
            Err(MlkemError::InvalidEncapKey)
        );
        assert!(ct.iter().all(|&b| b == 0));
        assert!(ss.iter().all(|&b| b == 0));
        assert!(!drv.dirty);
    }

    #[test]
    fn driver_fails_closed_on_blep002_cfginfo_and_neon29_h01() {
        let ek = [0u8; MLKEM768_EK_LEN];
        let m = [0x42u8; 32];
        let mut ct = [0xFFu8; MLKEM768_CT_LEN];
        let mut ss = [0xFFu8; MLKEM768_SS_LEN];

        // 1. Bad SFR_CFGINFO
        let bus = RefCellMockBus::new();
        bus.0.borrow_mut().cfginfo_override = Some(0xDEAD_BEEF);
        let mut drv = Bio3Mlkem768Driver::new(bus);
        assert_eq!(drv.encaps(&ek, &m, &mut ct, &mut ss), Err(MlkemError::HardwareFault));
        assert!(ct.iter().all(|&b| b == 0) && ss.iter().all(|&b| b == 0));

        // 2. BLEP-002 forbidden filter disable bit set
        let bus = RefCellMockBus::new();
        bus.0.borrow_mut().sfr_config |= config_bits::FORBIDDEN_FILTER_DISABLE_MASK;
        let mut drv = Bio3Mlkem768Driver::new(bus);
        assert_eq!(drv.encaps(&ek, &m, &mut ct, &mut ss), Err(MlkemError::HardwareFault));

        // 3. NEON29-H01 Core 0..2 busy (Core 3 bit 0x08 is allowed!)
        let bus = RefCellMockBus::new();
        bus.0.borrow_mut().sfr_ctrl = 0x09; // Core 0 + Core 3 active
        let mut drv = Bio3Mlkem768Driver::new(bus);
        assert_eq!(drv.encaps(&ek, &m, &mut ct, &mut ss), Err(MlkemError::HardwareFault));
    }

    #[test]
    fn driver_fails_closed_on_unstable_pc_halt_and_halt_trap_timeout() {
        let ek = [0u8; MLKEM768_EK_LEN];
        let m = [0x42u8; 32];
        let mut ct = [0xFFu8; MLKEM768_CT_LEN];
        let mut ss = [0xFFu8; MLKEM768_SS_LEN];

        // Unstable PC during initial halt
        let bus = RefCellMockBus::new();
        bus.0.borrow_mut().unstable_pc_reads_left = 100;
        let mut drv = Bio3Mlkem768Driver::new(bus);
        assert_eq!(drv.encaps(&ek, &m, &mut ct, &mut ss), Err(MlkemError::HardwareFault));

        // HALT trap timeout scrubs ct/ss and IMEM0..2
        let bus = RefCellMockBus::new();
        bus.0.borrow_mut().fail_trap_on_halt = true;
        let mut drv = Bio3Mlkem768Driver::new(bus);
        drv.set_poll_limit(500);
        assert_eq!(drv.encaps(&ek, &m, &mut ct, &mut ss), Err(MlkemError::HardwareTimeout));
        assert!(ct.iter().all(|&b| b == 0) && ss.iter().all(|&b| b == 0));
        assert!(!drv.imem_loaded);
        drv.into_bus().0.borrow().assert_core3_untouched();
    }

    #[test]
    fn driver_warm_imem_back_to_back_reuses_code_scrubs_stack_tails_and_reloads_on_invalidate_or_clobber() {
        let image_words_total: usize = BAOWEB_2K1P_768_BINS.iter().map(|b| b.len() / 4).sum();
        let tail_words_total: usize = 3 * BIO_IMEM_WORDS - image_words_total;
        let stack_words_total: usize = BAOWEB_2K1P_768_STACK_BYTES.iter().map(|b| b / 4).sum();
        assert_eq!(image_words_total, 2019);
        assert_eq!(tail_words_total, 1053);
        assert_eq!(stack_words_total, 880);

        let bus = RefCellMockBus::new();
        let mut drv = Bio3Mlkem768Driver::new(bus);
        assert!(!drv.imem_loaded);

        let ek1 = [0u8; MLKEM768_EK_LEN];
        let m1 = [0x42u8; 32];
        let mut ct1 = [0u8; MLKEM768_CT_LEN];
        let mut ss1 = [0u8; MLKEM768_SS_LEN];

        // 1. Cold 1st encaps(): loads full IMEM0..2 (zeroing all 1,053 tail words including 173 gap
        //    words), runs 2K+1P, scrubs exact 880 peak-stack words on warm exit.
        drv.encaps(&ek1, &m1, &mut ct1, &mut ss1)
            .expect("1st cold encaps must succeed");
        let (_sw_ct1, sw_ss1) = crate::sw_encaps::encaps_sw(&ek1, &m1).unwrap();
        assert_eq!(ss1, sw_ss1);
        assert!(drv.imem_loaded);
        assert!(!drv.dirty);
        {
            let st = drv.bus().0.borrow();
            assert_eq!(st.total_imem_code_writes(), image_words_total);
            // 1,053 tail zero writes on cold load + 880 exact peak-stack zero writes on warm exit!
            assert_eq!(st.total_imem_tail_writes(), tail_words_total + stack_words_total);
            // 2,019 verify reads + 3 trailing word-0 verify reads + 3 start_cores_012 word-0 latches.
            assert_eq!(st.total_imem_reads(), image_words_total + 6);
            assert_eq!(st.configure_qdiv_writes, 3);
            st.assert_imem012_warm_and_stacks_scrubbed();
            st.assert_core3_untouched_only();
        }

        // 2. Consecutive 2nd encaps() (warm): skips load_imem_012 (0 code writes!), verifies word 0,
        //    scrubs ONLY the 880 peak-stack words on exit (-173 APB writes!), and produces bit-exact ct/ss!
        drv.bus().0.borrow_mut().reset_imem_counters();
        let mut ct2 = [0u8; MLKEM768_CT_LEN];
        let mut ss2 = [0u8; MLKEM768_SS_LEN];
        drv.encaps(&ek1, &m1, &mut ct2, &mut ss2)
            .expect("2nd warm encaps must succeed");
        assert_eq!(ct2, ct1, "Warm 2nd encaps ct must be bit-exact with cold 1st encaps!");
        assert_eq!(ss2, ss1, "Warm 2nd encaps ss must be bit-exact with cold 1st encaps!");
        assert!(drv.imem_loaded);
        assert!(!drv.dirty);
        {
            let st = drv.bus().0.borrow();
            assert_eq!(st.total_imem_code_writes(), 0, "Warm encaps must perform 0 IMEM code writes!");
            assert_eq!(
                st.total_imem_tail_writes(),
                stack_words_total,
                "Warm encaps must scrub ONLY the 880 exact peak-stack words!"
            );
            // 3 word-0 sanity checks + 3 start_cores_012 word-0 latches = 6 reads (saves 2,019 reads!)
            assert_eq!(st.total_imem_reads(), 6);
            assert_eq!(st.total_imem_word0_reads(), 6);
            assert_eq!(st.configure_qdiv_writes, 0);
            // Warm entry skips redundant halt_cores_012() & clear_fifos_012_and_events() when
            // already clean (only warm-exit cleanup issues 1 halt + 1 FIFO/event clear!).
            assert_eq!(st.ctrl_halt_writes, 1, "Warm entry must skip redundant halt_cores_012()");
            assert_eq!(st.fifo_clr_writes, 1, "Warm entry must skip SFR_FIFO_CLR when clean");
            assert_eq!(st.event_clr_writes, 1, "Warm entry must skip SFR_EVENT_CLR when clean");
            st.assert_imem012_warm_and_stacks_scrubbed();
            st.assert_core3_untouched_only();
        }

        // 3. Consecutive 3rd encaps() with different seed `m2` and a stale event bit set:
        //    still warm, distinct valid `ss`, and fast-check MUST catch dirty event bit & clear it!
        drv.bus().0.borrow_mut().reset_imem_counters();
        drv.bus().0.borrow_mut().sfr_event_status |= 0x01;
        let m2 = [0x99u8; 32];
        let mut ct3 = [0u8; MLKEM768_CT_LEN];
        let mut ss3 = [0u8; MLKEM768_SS_LEN];
        drv.encaps(&ek1, &m2, &mut ct3, &mut ss3)
            .expect("3rd warm encaps must succeed");
        let (_sw_ct3, sw_ss3) = crate::sw_encaps::encaps_sw(&ek1, &m2).unwrap();
        assert_eq!(ss3, sw_ss3);
        assert_ne!(ss3, ss1);
        {
            let st = drv.bus().0.borrow();
            assert_eq!(st.total_imem_code_writes(), 0);
            assert_eq!(st.total_imem_tail_writes(), stack_words_total);
            assert_eq!(st.ctrl_halt_writes, 1);
            assert_eq!(st.fifo_clr_writes, 2, "Warm entry must clear FIFOs/events when stale bit set");
            assert_eq!(st.event_clr_writes, 2, "Warm entry must clear events when stale bit set");
            st.assert_imem012_warm_and_stacks_scrubbed();
            st.assert_core3_untouched_only();
        }

        // 4. Explicit `invalidate_imem()` forces full `load_imem_012()` + `configure_cores_012()`.
        drv.invalidate_imem();
        assert!(!drv.imem_loaded);
        drv.bus().0.borrow_mut().reset_imem_counters();
        let mut ct4 = [0u8; MLKEM768_CT_LEN];
        let mut ss4 = [0u8; MLKEM768_SS_LEN];
        drv.encaps(&ek1, &m1, &mut ct4, &mut ss4)
            .expect("encaps after invalidate_imem must reload and succeed");
        assert_eq!(ct4, ct1);
        assert_eq!(ss4, ss1);
        assert!(drv.imem_loaded);
        {
            let st = drv.bus().0.borrow();
            assert_eq!(st.total_imem_code_writes(), image_words_total);
            assert_eq!(st.total_imem_tail_writes(), tail_words_total + stack_words_total);
            assert_eq!(st.configure_qdiv_writes, 3);
            st.assert_imem012_warm_and_stacks_scrubbed();
            st.assert_core3_untouched_only();
        }

        // 5. External clobber of IMEM1 word 0 (without calling `invalidate_imem()`) is caught by
        //    the 3-word sanity check and forces full `load_imem_012()` + `configure_cores_012()`!
        drv.bus().0.borrow_mut().imem[1][0] ^= 0xDEAD_BEEF;
        drv.bus().0.borrow_mut().reset_imem_counters();
        let mut ct5 = [0u8; MLKEM768_CT_LEN];
        let mut ss5 = [0u8; MLKEM768_SS_LEN];
        drv.encaps(&ek1, &m1, &mut ct5, &mut ss5)
            .expect("encaps after external IMEM word-0 clobber must fall back to full reload");
        assert_eq!(ct5, ct1);
        assert_eq!(ss5, ss1);
        assert!(drv.imem_loaded);
        {
            let st = drv.bus().0.borrow();
            assert_eq!(st.total_imem_code_writes(), image_words_total);
            assert_eq!(st.total_imem_tail_writes(), tail_words_total + stack_words_total);
            assert_eq!(st.configure_qdiv_writes, 3);
            st.assert_imem012_warm_and_stacks_scrubbed();
            st.assert_core3_untouched_only();
        }

        // 6. `into_bus()` unconditionally runs full 4 KiB `halt_and_scrub_012()` and preserves Core 3!
        let bus = drv.into_bus();
        bus.0.borrow().assert_core3_untouched();
    }

    #[test]
    fn driver_warm_error_timeout_and_drop_wipe_full_imem_and_preserve_core3() {
        let ek = [0u8; MLKEM768_EK_LEN];
        let m = [0x42u8; 32];
        let mut ct = [0u8; MLKEM768_CT_LEN];
        let mut ss = [0u8; MLKEM768_SS_LEN];

        // Part A: Timeout during a WARM 2nd encaps() must clear `imem_loaded = false`, run full
        // 4 KiB `halt_and_scrub_012()`, zeroize `ct`/`ss`, and leave Core 3 untouched!
        let bus = RefCellMockBus::new();
        let mut drv = Bio3Mlkem768Driver::new(bus);
        drv.encaps(&ek, &m, &mut ct, &mut ss)
            .expect("1st warm-priming encaps must succeed");
        assert!(drv.imem_loaded);
        drv.bus().0.borrow().assert_imem012_warm_and_stacks_scrubbed();

        drv.bus().0.borrow_mut().fail_trap_on_halt = true;
        drv.set_poll_limit(500);
        assert_eq!(
            drv.encaps(&ek, &m, &mut ct, &mut ss),
            Err(MlkemError::HardwareTimeout)
        );
        assert!(!drv.imem_loaded, "error/timeout must clear imem_loaded!");
        assert!(!drv.dirty);
        assert!(ct.iter().all(|&b| b == 0) && ss.iter().all(|&b| b == 0));
        // Full 4 KiB wipe must already have happened BEFORE Drop/into_bus!
        drv.bus().0.borrow().assert_core3_untouched();
        drop(drv);

        // Part B: `Drop` on a warm-cached driver must run full 4 KiB `halt_and_scrub_012()` and
        // leave Core 3 untouched!
        let bus = RefCellMockBus::new();
        let bus_obs = Rc::clone(&bus.0);
        {
            let mut drv = Bio3Mlkem768Driver::new(bus);
            drv.encaps(&ek, &m, &mut ct, &mut ss)
                .expect("encaps before Drop must succeed");
            assert!(drv.imem_loaded);
            bus_obs.borrow().assert_imem012_warm_and_stacks_scrubbed();
        }
        // After Drop: all 3 x 4 KiB IMEM banks must be zeroed and Core 3 untouched!
        bus_obs.borrow().assert_core3_untouched();
    }
}
