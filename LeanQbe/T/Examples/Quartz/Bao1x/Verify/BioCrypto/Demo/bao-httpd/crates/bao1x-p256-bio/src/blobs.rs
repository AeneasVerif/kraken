//! Audited, 0-errata, 0-OOB Open-RTL Baochip-1x BIO RV32IMC P-256 ECDSA firmware blobs.
//!
//! All embedded binaries were statically verified against the Baochip-1x BIO-BDMA RTL (`bio_bdma.sv`)
//! and simulated bit-for-bit on Verilated `bio_sim` across NIST/RFC 6979 ECDSA vectors:
//! - **0 standard errata** (`BUG 1`, `BUG 2`, `BUG 3`)
//! - **0 extended errata** (`BLEP-001`, phantom `rs1 ∈ {16..20, 30}`, `C-BUG2`, `fence`)
//! - **0 out-of-bounds SRAM accesses** and strict `<= 4,096 B` per-core total SRAM (image + peak stack)
//! - **0-cycle constant-time delta** across all test vectors (including `d = 1`, `d = n - 1`, even/odd `k`)
//!
//! Because Baochip-1x executes `.rodata` directly from XIP ReRAM (`0x6006_0000+`), embedding the
//! 3-core blobs consumes **0 bytes of SRAM** and **11,240 bytes (~11.0 KiB)** of XIP RRAM.

/// Hardware execution topology for BIO P-256 ECDSA signing.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BioP256KernelMode {
    /// 3-core full ECDSA `(r, s)` on Cores 0..2 (leaves BIO Core 3 completely free!):
    /// `1,352,150` x31 cycles (`1.932 ms` @ 700 MHz, `517.7 signs/s`, 0-cycle CT delta).
    ThreeCore,
}

impl BioP256KernelMode {
    /// 4-bit core enable mask (`bit j` = BIO Core `j`).
    #[inline]
    pub const fn core_mask(self) -> u8 {
        match self {
            Self::ThreeCore => 0x07,
        }
    }

    /// Human-readable backend identifier reported via `P256SignEngine::backend_name`.
    #[inline]
    pub const fn backend_name(self) -> &'static str {
        match self {
            Self::ThreeCore => "bio-p256-3core-rfc6979",
        }
    }

    /// Expected nominal x31 compute cycles for the primary BIO phase.
    #[inline]
    pub const fn expected_cycles(self) -> u32 {
        match self {
            Self::ThreeCore => P256_3CORE_CYCLES,
        }
    }

    /// Primary BIO firmware image loaded when starting a signing attempt in this mode.
    #[inline]
    pub const fn initial_program(self) -> LoadedBioP256Program {
        match self {
            Self::ThreeCore => LoadedBioP256Program::ThreeCore,
        }
    }
}

/// Which firmware image is currently resident in BIO IMEM.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LoadedBioP256Program {
    None,
    ThreeCore,
}

impl LoadedBioP256Program {
    /// Return `(core_mask, per_core_binaries)` if this program's embedded firmware blobs are
    /// enabled in the current crate feature set, or `None` if unavailable or [`Self::None`].
    #[inline]
    pub const fn core_mask_and_bins(self) -> Option<(u8, &'static [&'static [u8]])> {
        match self {
            Self::ThreeCore => {
                #[cfg(feature = "embed-3core")]
                {
                    Some((BioP256KernelMode::ThreeCore.core_mask(), &P256_ECDSA_3CORE_BINS))
                }
                #[cfg(not(feature = "embed-3core"))]
                {
                    None
                }
            }
            Self::None => None,
        }
    }
}

/// 3-core full ECDSA `(r, s)` binaries (`p256_3core_c{0..2}.bin`, leaves Core 3 unused).
///
/// Host FIFO ABI:
/// - **Inputs**:
///   - `FIFO0` (`x16`): `k` (8 × LE `u32`, `1 <= k < n`)
///   - `FIFO1` (`x17`): `d` (8 × LE `u32`, private scalar `1 <= d < n`)
///   - `FIFO2` (`x18`): `z` (8 × LE `u32`, 256-bit prehash digest; reduced mod `n` inside C2)
/// - **Completion**: Core 0 traps (`SFR_DBG0[12] == 1`) with `FLEVEL = [8, 0, 8, 5]`
/// - **Outputs**:
///   - `FIFO0` (`x16`): `r` (8 × LE `u32`, `r = x_affine mod n`)
///   - `FIFO2` (`x18`): `s` (8 × LE `u32`, raw `s = k^-1(z + r*d) mod n`; host applies low-S)
///   - `FIFO3` (`x19`): 5 × `u32` cycle breakdown `[t_total, t_phase1, t_phase2, t_r, t_online_s]`
#[cfg(feature = "embed-3core")]
pub const P256_ECDSA_3CORE_BINS: [&[u8]; 3] = [
    include_bytes!(concat!(env!("OUT_DIR"), "/p256_3core_c0.bin")),
    include_bytes!(concat!(env!("OUT_DIR"), "/p256_3core_c1.bin")),
    include_bytes!(concat!(env!("OUT_DIR"), "/p256_3core_c2.bin")),
];

/// Measured Verilator `bio_sim` x31 cycle count (0-cycle constant-time delta across all vectors).
pub const P256_3CORE_CYCLES: u32 = 1_352_150;

/// Expected SHA-256 digests of the 3-core ECDSA binaries.
pub const P256_3CORE_SHA256: [[u8; 32]; 3] = [
    [
        0xef, 0x7f, 0x4d, 0xf6, 0xf1, 0xc4, 0x93, 0xf0, 0x56, 0xe0, 0x75, 0x73, 0xec, 0x59, 0x30,
        0x20, 0x0a, 0x60, 0x64, 0x62, 0xa4, 0x07, 0x99, 0xd3, 0x7d, 0x3f, 0x0b, 0x38, 0x80, 0x60,
        0x22, 0x09,
    ],
    [
        0x3a, 0xb7, 0xd3, 0x26, 0xec, 0xfc, 0x0b, 0x59, 0xa3, 0x90, 0x6d, 0x1c, 0x6c, 0x9f, 0xec,
        0x2a, 0x07, 0xec, 0x9d, 0xee, 0x88, 0x74, 0x87, 0x4b, 0xf1, 0x40, 0xf0, 0x3e, 0x73, 0xd5,
        0x52, 0x85,
    ],
    [
        0x55, 0x7e, 0x13, 0xf2, 0x33, 0xfe, 0x1e, 0xbf, 0xb5, 0x8e, 0xfb, 0xa7, 0xb5, 0x50, 0x71,
        0x8b, 0xd9, 0xa1, 0xfb, 0x8c, 0xea, 0x2b, 0xf9, 0xef, 0x03, 0x64, 0xa3, 0xaf, 0x09, 0x89,
        0xa9, 0x22,
    ],
];

/// Total embedded XIP RRAM bytes for 3-core full ECDSA.
#[cfg(feature = "embed-3core")]
pub const P256_3CORE_TOTAL_BYTES: usize = P256_ECDSA_3CORE_BINS[0].len()
    + P256_ECDSA_3CORE_BINS[1].len()
    + P256_ECDSA_3CORE_BINS[2].len();
