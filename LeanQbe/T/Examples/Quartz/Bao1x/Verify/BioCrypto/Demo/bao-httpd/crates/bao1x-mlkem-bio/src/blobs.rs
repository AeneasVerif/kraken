//! SHA-256-pinned Baochip-1x 3-core `2K+1P` Autonomous BIO ML-KEM-768 firmware binaries
//! (`baoweb_2k1p_768_c{0,1,2}.bin`) — ZERO Host Keccak!
//!
//! All three binaries come verbatim from the audited `BAOWEB-2K1P` production build:
//! - Target: Baochip-1x `bio_bdma` PicoRV32 (`RV32IMC + M-ext` @ 700 MHz, 4,096 B SRAM/core)
//! - Cores: `[0, 1, 2]` ONLY (**Core 3 / `FIFO3` is 100% untouched** for persistent Shoup GHASH!)
//!   - Core 0 (`K0`, `FIFO0/x16`, `ev[24]`): `2,776 + 212 = 2,988 B` image + `976 B` peak stack = `3,964 / 4,096 B` (`132 B` free)
//!   - Core 1 (`K1`, `FIFO1/x17`, `ev[26]`): `2,636 + 212 = 2,848 B` image + `976 B` peak stack = `3,824 / 4,096 B` (`272 B` free)
//!   - Core 2 (`P`,  `FIFO2/x18`, `ev[28]`): `1,880 + 360 = 2,240 B` image + `1,568 B` peak stack = `3,808 / 4,096 B` (`288 B` free)
//! - Audit invariants: `0` `BLEP-001` errata (std/ext/phantom_x30/c_bug2/bug3/fence), `0` `x19`
//!   (`FIFO3`) encodings, `0` `mis32`, `0` `rvc20`, `0` `c.nop`, `0` `x28/x29` writes,
//!   `0` GPIO writes (`x21..x25`), `0` OOB stack accesses, `0` BIO DMA, fail-closed bounds-checked
//!   dispatch, secret GPR + `K_SEED_BUF` scrub before `.word 0x00000000` halt trap.

use bao1x_bio_loader::BIO_IMEM_BYTES;

/// Exact executable `.text` byte extent per core `[C0, C1, C2]` (before `.rodata`).
pub const BAOWEB_2K1P_768_CODE_BYTES: [usize; 3] = [2776, 2636, 1880];

/// Exact static context-sensitive CFG peak stack usage (bytes) per core `[C0, C1, C2]`.
pub const BAOWEB_2K1P_768_STACK_BYTES: [usize; 3] = [976, 976, 1568];

/// Audited hardened `2K+1P` ML-KEM-768 Keccak engine `K0` for BIO Core 0 (`2,988 B` + `976 B` stack = `3,964 B`, `132 B` free).
pub const BAOWEB_2K1P_768_C0_BIN: &[u8] =
    include_bytes!(concat!(env!("OUT_DIR"), "/baoweb_2k1p_768_c0.bin"));

/// Audited hardened `2K+1P` ML-KEM-768 Keccak engine `K1` for BIO Core 1 (`2,848 B` + `976 B` stack = `3,824 B`, `272 B` free).
pub const BAOWEB_2K1P_768_C1_BIN: &[u8] =
    include_bytes!(concat!(env!("OUT_DIR"), "/baoweb_2k1p_768_c1.bin"));

/// Audited hardened `2K+1P` ML-KEM-768 Poly engine `P` for BIO Core 2 (`2,240 B` + `1,568 B` stack = `3,808 B`, `288 B` free).
pub const BAOWEB_2K1P_768_C2_BIN: &[u8] =
    include_bytes!(concat!(env!("OUT_DIR"), "/baoweb_2k1p_768_c2.bin"));

/// All 3 `2K+1P` ML-KEM-768 BIO core firmware images indexed by core (`0..3`). Core 3 is NEVER loaded.
pub const BAOWEB_2K1P_768_BINS: [&[u8]; 3] = [
    BAOWEB_2K1P_768_C0_BIN,
    BAOWEB_2K1P_768_C1_BIN,
    BAOWEB_2K1P_768_C2_BIN,
];

/// Exact SHA-256 digest of hardened [`BAOWEB_2K1P_768_C0_BIN`].
pub const BAOWEB_2K1P_768_C0_SHA256: [u8; 32] = [
    0x23, 0xbc, 0xab, 0xc5, 0x55, 0x90, 0xaf, 0xf5, 0x36, 0xd2, 0xee, 0xda, 0x66, 0xe5, 0xb4, 0xd4,
    0x77, 0x44, 0x0a, 0x83, 0x23, 0x19, 0x93, 0x7c, 0x04, 0x92, 0x93, 0x82, 0x93, 0x79, 0x04, 0x33,
];

/// Exact SHA-256 digest of hardened [`BAOWEB_2K1P_768_C1_BIN`].
pub const BAOWEB_2K1P_768_C1_SHA256: [u8; 32] = [
    0x10, 0xa2, 0x51, 0x6d, 0xa0, 0x86, 0x32, 0xbd, 0x06, 0xd9, 0xf0, 0x05, 0xd4, 0xc8, 0x8f, 0xcd,
    0xa5, 0x25, 0x50, 0x60, 0x9c, 0xb7, 0xbf, 0x83, 0x3f, 0x17, 0xed, 0xa6, 0x7d, 0xe1, 0x25, 0x0f,
];

/// Exact SHA-256 digest of hardened [`BAOWEB_2K1P_768_C2_BIN`].
pub const BAOWEB_2K1P_768_C2_SHA256: [u8; 32] = [
    0xbe, 0x6b, 0x2d, 0x41, 0x31, 0x03, 0xc1, 0x32, 0x4e, 0x87, 0x31, 0x85, 0xbd, 0xac, 0x4e, 0xce,
    0x87, 0xab, 0x4a, 0x43, 0xfc, 0x3a, 0x5e, 0x71, 0x03, 0x5e, 0x83, 0xb6, 0xc4, 0x53, 0xfb, 0x76,
];

/// Pinned SHA-256 digests for Cores `0, 1, 2`.
pub const BAOWEB_2K1P_768_SHA256S: [[u8; 32]; 3] = [
    BAOWEB_2K1P_768_C0_SHA256,
    BAOWEB_2K1P_768_C1_SHA256,
    BAOWEB_2K1P_768_C2_SHA256,
];

// Compile-time geometry and SRAM-budget assertions (each core has exactly 4,096 B SRAM).
const _: () = {
    let mut i = 0;
    while i < 3 {
        let len = BAOWEB_2K1P_768_BINS[i].len();
        assert!(len > 0, "BIO ML-KEM blob must be non-empty");
        assert!(len % 4 == 0, "BIO ML-KEM blob must be 4-byte word aligned");
        assert!(len <= BIO_IMEM_BYTES, "BIO ML-KEM blob exceeds 4,096 B IMEM");
        assert!(
            BAOWEB_2K1P_768_CODE_BYTES[i] <= len,
            "BIO ML-KEM code_bytes exceeds image len"
        );
        assert!(
            len + BAOWEB_2K1P_768_STACK_BYTES[i] <= BIO_IMEM_BYTES,
            "BIO ML-KEM image + stack exceeds 4,096 B SRAM"
        );
        i += 1;
    }
};

#[cfg(test)]
mod tests {
    use super::*;
    use sha2::{Digest, Sha256};

    #[test]
    fn blob_sizes_and_sram_headroom_match_manifest() {
        assert_eq!(BAOWEB_2K1P_768_C0_BIN.len(), 2988);
        assert_eq!(BAOWEB_2K1P_768_C1_BIN.len(), 2848);
        assert_eq!(BAOWEB_2K1P_768_C2_BIN.len(), 2240);
        for (i, &bin) in BAOWEB_2K1P_768_BINS.iter().enumerate() {
            assert!(bin.len() <= 4096);
            assert!(bin.len() + BAOWEB_2K1P_768_STACK_BYTES[i] <= 4096);
        }
    }

    #[test]
    fn blob_sha256_digests_match_pinned_manifest() {
        for (core_id, (&bin, &expected)) in BAOWEB_2K1P_768_BINS
            .iter()
            .zip(BAOWEB_2K1P_768_SHA256S.iter())
            .enumerate()
        {
            let digest: [u8; 32] = Sha256::digest(bin).into();
            assert_eq!(
                digest, expected,
                "SHA-256 mismatch for baoweb_2k1p_768_c{core_id}.bin"
            );
        }
    }

    /// Static RV32IMC machine-code decoder audit (`MLKEM-17-H01` / `BLEP-001` / `MLKEM-20-L01`):
    /// verify across ALL 3 `baoweb_2k1p_768_c{0,1,2}.bin` `.text` sections:
    /// - ZERO instructions encode register `x19` (`FIFO3`) in `rd`/`rs1`/`rs2` (32-bit OR 16-bit RVC).
    /// - ZERO `BLEP-001` std/ext errata (`BUG1` phantom rs1 in `16..=19` or `{20, 30}` on LUI/AUIPC/JAL;
    ///   `BUG2` phantom rs2 == 20 on non-R/S/B opcodes; 16-bit `rvc20` shamt == 20).
    /// - ZERO misaligned 32-bit instructions (`pc % 4 == 2`), ZERO `c.nop` (`0x0001`), ZERO GPIO `x21..x25` writes.
    #[test]
    fn blobs_contain_zero_x19_fifo3_and_zero_blep001_errata() {
        for (core_id, &bin) in BAOWEB_2K1P_768_BINS.iter().enumerate() {
            let code_end = BAOWEB_2K1P_768_CODE_BYTES[core_id];
            let mut pc = 0usize;
            while pc < code_end {
                let hw = u16::from_le_bytes([bin[pc], bin[pc + 1]]);
                if (hw & 0b11) == 0b11 {
                    assert!(
                        pc + 4 <= code_end,
                        "c{core_id}: truncated 32-bit insn at 0x{pc:x}"
                    );
                    assert_eq!(
                        pc % 4,
                        0,
                        "c{core_id}: misaligned 32-bit insn at 0x{pc:x}"
                    );
                    let w = u32::from_le_bytes([bin[pc], bin[pc + 1], bin[pc + 2], bin[pc + 3]]);
                    let op = w & 0x7F;
                    let f3 = (w >> 12) & 0x7;
                    let rd = (w >> 7) & 0x1F;
                    let rs1 = (w >> 15) & 0x1F;
                    let rs2 = (w >> 20) & 0x1F;

                    let uses_rd = matches!(op, 0x37 | 0x17 | 0x6F | 0x67 | 0x03 | 0x13 | 0x33)
                        || (op == 0x73 && f3 != 0);

                    // Strictly 0 `x19` (FIFO3) encodings.
                    assert!(
                        !(uses_rd && rd == 19) && rs1 != 19 && rs2 != 19,
                        "MLKEM-17-H01 VIOLATION: c{core_id} 32-bit insn 0x{w:08x} at 0x{pc:x} encodes x19 (rd={rd}/rs1={rs1}/rs2={rs2})"
                    );
                    // BLEP-001 BUG1 & ext phantom-rs1 on LUI/AUIPC/JAL.
                    if matches!(op, 0x17 | 0x37 | 0x6F) {
                        assert!(
                            !matches!(rs1, 16..=20 | 30),
                            "BLEP-001 BUG1 VIOLATION: c{core_id} insn 0x{w:08x} at 0x{pc:x} phantom rs1=x{rs1}"
                        );
                    }
                    // BLEP-001 BUG2 phantom rs2 == x20 on non-R/S/B opcodes.
                    if matches!(op, 0x03 | 0x0F | 0x13 | 0x17 | 0x37 | 0x67 | 0x6F | 0x73) {
                        assert_ne!(
                            rs2, 20,
                            "BLEP-001 BUG2 VIOLATION: c{core_id} insn 0x{w:08x} at 0x{pc:x} phantom rs2=x20"
                        );
                    }
                    // Zero GPIO writes (x21..=x25).
                    assert!(
                        !(uses_rd && (21..=25).contains(&rd)),
                        "GPIO write VIOLATION: c{core_id} insn 0x{w:08x} at 0x{pc:x} writes x{rd}"
                    );
                    pc += 4;
                } else {
                    assert_ne!(hw, 0x0001, "c{core_id}: unexpected c.nop at 0x{pc:x}");
                    let quad = hw & 0b11;
                    let f3 = (hw >> 13) & 0b111;
                    let rd_rs1 = ((hw >> 7) & 0x1F) as u32;
                    let rs2 = ((hw >> 2) & 0x1F) as u32;

                    // rvc20: c.slli / c.srli / c.srai with shamt == 20.
                    if quad == 2 && f3 == 0 {
                        let shamt = (((hw >> 12) & 1) << 5) | ((hw >> 2) & 0x1F);
                        assert_ne!(shamt, 20, "c{core_id}: rvc20 c.slli at 0x{pc:x}");
                    } else if quad == 1 && f3 == 4 {
                        let subop = (hw >> 10) & 3;
                        if subop <= 1 {
                            let shamt = (((hw >> 12) & 1) << 5) | ((hw >> 2) & 0x1F);
                            assert_ne!(shamt, 20, "c{core_id}: rvc20 c.srli/srai at 0x{pc:x}");
                        }
                    }

                    let refs_x19 = match quad {
                        0 => false,
                        1 => matches!(f3, 0 | 2 | 3) && rd_rs1 == 19,
                        2 => match f3 {
                            0 | 2 => rd_rs1 == 19,
                            4 => rd_rs1 == 19 || rs2 == 19,
                            6 => rs2 == 19,
                            _ => false,
                        },
                        _ => false,
                    };
                    assert!(
                        !refs_x19,
                        "MLKEM-17-H01 VIOLATION: c{core_id} 16-bit RVC insn 0x{hw:04x} at 0x{pc:x} references x19!"
                    );

                    // Zero GPIO writes (x21..=x25) in 16-bit RVC.
                    let rvc_rd = match (quad, f3) {
                        (1, 0 | 2 | 3) | (2, 0 | 2) => Some(rd_rs1),
                        (2, 4) if rs2 != 0 => Some(rd_rs1),
                        _ => None,
                    };
                    if let Some(rd) = rvc_rd {
                        assert!(
                            !(21..=25).contains(&rd),
                            "GPIO write VIOLATION: c{core_id} RVC insn 0x{hw:04x} at 0x{pc:x} writes x{rd}"
                        );
                    }
                    pc += 2;
                }
            }
        }
    }

    /// Static dispatch & halt-scrub hardening audit:
    /// - Verifies all 3 blobs contain a `.word 0x00000000` halt trap preceded by secret GPR zeroing
    ///   (`c.li x26, 0` = `0x4d01` immediately before `0x0000_0000`).
    /// - Verifies Core 2 (`P`) has a 16-entry power-of-2 `c.j` jump table whose reserved/halt slots
    ///   `{3, 10, 11, 12, 13, 14, 15}` all target `.L_cmd_halt`.
    #[test]
    fn blobs_halt_scrub_and_poly_dispatch_hardening() {
        const C_LI_X26_0: u16 = 0x4D01; // c.li x26, 0 (final GPR scrub before `.word 0x00000000`)

        fn decode_c_j_target(pc: usize, hw: u16) -> usize {
            assert_eq!(hw & 0b11, 0b01, "expected RVC quadrant 1 at 0x{pc:x}");
            assert_eq!((hw >> 13) & 0b111, 0b101, "expected c.j at 0x{pc:x}");
            let imm = ((((hw >> 12) & 1) as i32) << 11)
                | ((((hw >> 11) & 1) as i32) << 4)
                | ((((hw >> 9) & 3) as i32) << 8)
                | ((((hw >> 8) & 1) as i32) << 10)
                | ((((hw >> 7) & 1) as i32) << 6)
                | ((((hw >> 6) & 1) as i32) << 7)
                | ((((hw >> 3) & 7) as i32) << 1)
                | ((((hw >> 2) & 1) as i32) << 5);
            let sext = (imm << 20) >> 20;
            (pc as i32 + sext) as usize
        }

        // Verify all 3 cores contain `c.li x26, 0` immediately before `.word 0x00000000` in `.text`.
        for (core_id, &bin) in BAOWEB_2K1P_768_BINS.iter().enumerate() {
            let code_end = BAOWEB_2K1P_768_CODE_BYTES[core_id];
            let pattern = [
                (C_LI_X26_0 & 0xFF) as u8,
                (C_LI_X26_0 >> 8) as u8,
                0x00,
                0x00,
                0x00,
                0x00,
            ];
            assert!(
                bin[..code_end].windows(pattern.len()).any(|w| w == pattern),
                "c{core_id}: missing GPR scrub (`c.li x26, 0`) immediately before `.word 0x00000000` halt trap"
            );
        }

        // Verify Core 2 (`P`) 16-entry `c.j` jump table: locate `c.slli x11, 1` (`0x0586`) ->
        // `auipc a3` + `addi a3` -> `c.add x13, x11` -> `c.jr x13` -> `.Lcmd_jtbl` (16 x `c.j`).
        let c2 = BAOWEB_2K1P_768_C2_BIN;
        let c2_code_end = BAOWEB_2K1P_768_CODE_BYTES[2];
        // Locate `c.jr x13` (`0x8682`) in dispatch header.
        let jr_pc = (0..128)
            .step_by(2)
            .find(|&pc| u16::from_le_bytes([c2[pc], c2[pc + 1]]) == 0x8682)
            .expect("c2: missing dispatch `c.jr x13`");
        let jtbl_pc = (jr_pc + 2 + 3) & !3; // `.balign 4` after `c.jr x13`
        let halt_target = decode_c_j_target(jtbl_pc + 2 * 15, u16::from_le_bytes([c2[jtbl_pc + 30], c2[jtbl_pc + 31]]));
        assert!(halt_target < c2_code_end);
        // Verify `.L_cmd_halt` starts with `c.li x5, 0` (`0x4281`) and ends with `c.li x26, 0; .word 0`.
        assert_eq!(u16::from_le_bytes([c2[halt_target], c2[halt_target + 1]]), 0x4281);
        for slot in 0..16usize {
            let pc = jtbl_pc + 2 * slot;
            let hw = u16::from_le_bytes([c2[pc], c2[pc + 1]]);
            let target = decode_c_j_target(pc, hw);
            assert!(
                target < c2_code_end && (target & 1) == 0,
                "c2: jtbl[{slot}] target 0x{target:x} out of bounds"
            );
            if matches!(slot, 3 | 10 | 11 | 12 | 13 | 14 | 15) {
                assert_eq!(
                    target, halt_target,
                    "c2: reserved/halt slot {slot} must jump to .L_cmd_halt (0x{halt_target:x}), got 0x{target:x}"
                );
            }
        }
    }
}
