#!/usr/bin/env python3
"""Comprehensive unit & regression tests for crates/bao1x-boot-rt/tools/mkuf2.py.

Covers:
  - HIGH-01: CFG worklist constant propagation across conditional branches, unconditional jumps,
             loops/back-edges, join points (hazardous base preservation), calls (callee-saved &
             call edges), AUIPC, and 16-bit RVC instructions.
  - HIGH-02: BLEP-002 known-bits + may-set-ones RMW tracking for BIO SFR_CONFIG (0x5012_4008)
             and BLEP-003 write-only BIO SFR read rejection.
  - MED-05 / MED-06: Strict UF2 block & sigblock verification (non-zero trailing block padding,
             magic/flags/family ID, monotonic block_no, duplicate/overlapping addresses, num_blocks
             mismatch, trailing bytes/blocks after signed_len, unsigned AAD smuggling, OOB bounds,
             Ed25519ph signature).
  - Real bao1x-httpd ELF & UF2 zero-false-positive verification.
"""

from __future__ import annotations

import io
import struct
import sys
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from typing import List, Sequence, Tuple

TOOLS_DIR = Path(__file__).resolve().parent
REPO_ROOT = TOOLS_DIR.parents[2]
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import mkuf2  # noqa: E402


# ---------------------------------------------------------------------------
# Minimal RV32IC Instruction Encoders (32-bit & 16-bit)
# ---------------------------------------------------------------------------

def _u(val: int, bits: int) -> int:
    return val & ((1 << bits) - 1)


def enc_lui(rd: int, upper20_addr: int) -> bytes:
    return struct.pack("<I", (upper20_addr & 0xFFFFF000) | (rd << 7) | 0x37)


def enc_auipc(rd: int, upper20_off: int) -> bytes:
    return struct.pack("<I", (upper20_off & 0xFFFFF000) | (rd << 7) | 0x17)


def enc_op_imm(f3: int, rd: int, rs1: int, imm12: int) -> bytes:
    return struct.pack("<I", (_u(imm12, 12) << 20) | (rs1 << 15) | (f3 << 12) | (rd << 7) | 0x13)


def enc_addi(rd: int, rs1: int, imm12: int) -> bytes:
    return enc_op_imm(0, rd, rs1, imm12)


def enc_xori(rd: int, rs1: int, imm12: int) -> bytes:
    return enc_op_imm(4, rd, rs1, imm12)


def enc_ori(rd: int, rs1: int, imm12: int) -> bytes:
    return enc_op_imm(6, rd, rs1, imm12)


def enc_andi(rd: int, rs1: int, imm12: int) -> bytes:
    return enc_op_imm(7, rd, rs1, imm12)


def enc_slli(rd: int, rs1: int, shamt: int) -> bytes:
    return struct.pack("<I", ((shamt & 0x1F) << 20) | (rs1 << 15) | (1 << 12) | (rd << 7) | 0x13)


def enc_srli(rd: int, rs1: int, shamt: int) -> bytes:
    return struct.pack("<I", ((shamt & 0x1F) << 20) | (rs1 << 15) | (5 << 12) | (rd << 7) | 0x13)


def enc_op(f7: int, f3: int, rd: int, rs1: int, rs2: int) -> bytes:
    return struct.pack("<I", (f7 << 25) | (rs2 << 20) | (rs1 << 15) | (f3 << 12) | (rd << 7) | 0x33)


def enc_add(rd: int, rs1: int, rs2: int) -> bytes:
    return enc_op(0x00, 0, rd, rs1, rs2)


def enc_sub(rd: int, rs1: int, rs2: int) -> bytes:
    return enc_op(0x20, 0, rd, rs1, rs2)


def enc_sll(rd: int, rs1: int, rs2: int) -> bytes:
    return enc_op(0x00, 1, rd, rs1, rs2)


def enc_srl(rd: int, rs1: int, rs2: int) -> bytes:
    return enc_op(0x00, 5, rd, rs1, rs2)


def enc_sra(rd: int, rs1: int, rs2: int) -> bytes:
    return enc_op(0x20, 5, rd, rs1, rs2)


def enc_mul(rd: int, rs1: int, rs2: int) -> bytes:
    return enc_op(0x01, 0, rd, rs1, rs2)


def enc_c_add(rd: int, rs2: int) -> bytes:
    return struct.pack("<H", (0x4 << 13) | (1 << 12) | ((rd & 0x1F) << 7) | ((rs2 & 0x1F) << 2) | 0x2)


def enc_or(rd: int, rs1: int, rs2: int) -> bytes:
    return enc_op(0x00, 6, rd, rs1, rs2)


def enc_and(rd: int, rs1: int, rs2: int) -> bytes:
    return enc_op(0x00, 7, rd, rs1, rs2)


def enc_mulh(rd: int, rs1: int, rs2: int) -> bytes:
    return enc_op(0x01, 1, rd, rs1, rs2)


def enc_mulhsu(rd: int, rs1: int, rs2: int) -> bytes:
    return enc_op(0x01, 2, rd, rs1, rs2)


def enc_mulhu(rd: int, rs1: int, rs2: int) -> bytes:
    return enc_op(0x01, 3, rd, rs1, rs2)


def enc_div(rd: int, rs1: int, rs2: int) -> bytes:
    return enc_op(0x01, 4, rd, rs1, rs2)


def enc_divu(rd: int, rs1: int, rs2: int) -> bytes:
    return enc_op(0x01, 5, rd, rs1, rs2)


def enc_rem(rd: int, rs1: int, rs2: int) -> bytes:
    return enc_op(0x01, 6, rd, rs1, rs2)


def enc_remu(rd: int, rs1: int, rs2: int) -> bytes:
    return enc_op(0x01, 7, rd, rs1, rs2)


def enc_sfence_vma() -> bytes:
    return struct.pack("<I", 0x12000073)


def enc_sh(rs2: int, rs1: int, imm12: int) -> bytes:
    im = _u(imm12, 12)
    return struct.pack(
        "<I",
        (((im >> 5) & 0x7F) << 25) | (rs2 << 20) | (rs1 << 15) | (1 << 12) | ((im & 0x1F) << 7) | 0x23,
    )


def enc_lw(rd: int, rs1: int, imm12: int) -> bytes:
    return struct.pack("<I", (_u(imm12, 12) << 20) | (rs1 << 15) | (2 << 12) | (rd << 7) | 0x03)


def enc_sw(rs2: int, rs1: int, imm12: int) -> bytes:
    im = _u(imm12, 12)
    return struct.pack(
        "<I",
        (((im >> 5) & 0x7F) << 25) | (rs2 << 20) | (rs1 << 15) | (2 << 12) | ((im & 0x1F) << 7) | 0x23,
    )


def enc_sb(rs2: int, rs1: int, imm12: int) -> bytes:
    im = _u(imm12, 12)
    return struct.pack(
        "<I",
        (((im >> 5) & 0x7F) << 25) | (rs2 << 20) | (rs1 << 15) | (0 << 12) | ((im & 0x1F) << 7) | 0x23,
    )


def enc_branch(f3: int, rs1: int, rs2: int, offset: int) -> bytes:
    im = _u(offset, 13)
    word = (
        (((im >> 12) & 1) << 31)
        | (((im >> 5) & 0x3F) << 25)
        | (rs2 << 20)
        | (rs1 << 15)
        | (f3 << 12)
        | (((im >> 1) & 0xF) << 8)
        | (((im >> 11) & 1) << 7)
        | 0x63
    )
    return struct.pack("<I", word)


def enc_beq(rs1: int, rs2: int, offset: int) -> bytes:
    return enc_branch(0, rs1, rs2, offset)


def enc_bne(rs1: int, rs2: int, offset: int) -> bytes:
    return enc_branch(1, rs1, rs2, offset)


def enc_jal(rd: int, offset: int) -> bytes:
    im = _u(offset, 21)
    word = (
        (((im >> 20) & 1) << 31)
        | (((im >> 1) & 0x3FF) << 21)
        | (((im >> 11) & 1) << 20)
        | (((im >> 12) & 0xFF) << 12)
        | (rd << 7)
        | 0x6F
    )
    return struct.pack("<I", word)


def enc_amo(f5: int, rd: int, rs1: int, rs2: int) -> bytes:
    word = (f5 << 27) | (rs2 << 20) | (rs1 << 15) | (2 << 12) | (rd << 7) | 0x2F
    return struct.pack("<I", word)


def enc_wfi() -> bytes:
    return struct.pack("<I", 0x10500073)


def enc_nop() -> bytes:
    return enc_addi(0, 0, 0)


# 16-bit RVC encoders
def enc_c_li(rd: int, imm6: int) -> bytes:
    im = _u(imm6, 6)
    hw = (2 << 13) | (((im >> 5) & 1) << 12) | (rd << 7) | ((im & 0x1F) << 2) | 0x1
    return struct.pack("<H", hw)


def enc_c_slli(rd: int, shamt: int) -> bytes:
    hw = (0 << 13) | (rd << 7) | ((shamt & 0x1F) << 2) | 0x2
    return struct.pack("<H", hw)


def enc_c_andi(rd_prime: int, imm6: int) -> bytes:
    assert 8 <= rd_prime <= 15
    im = _u(imm6, 6)
    hw = (4 << 13) | (((im >> 5) & 1) << 12) | (2 << 10) | ((rd_prime - 8) << 7) | ((im & 0x1F) << 2) | 0x1
    return struct.pack("<H", hw)


def enc_c_or(rd_prime: int, rs2_prime: int) -> bytes:
    assert 8 <= rd_prime <= 15 and 8 <= rs2_prime <= 15
    hw = (4 << 13) | (3 << 10) | ((rd_prime - 8) << 7) | (2 << 5) | ((rs2_prime - 8) << 2) | 0x1
    return struct.pack("<H", hw)


def enc_c_and(rd_prime: int, rs2_prime: int) -> bytes:
    assert 8 <= rd_prime <= 15 and 8 <= rs2_prime <= 15
    hw = (4 << 13) | (3 << 10) | ((rd_prime - 8) << 7) | (3 << 5) | ((rs2_prime - 8) << 2) | 0x1
    return struct.pack("<H", hw)


def enc_c_mv(rd: int, rs2: int) -> bytes:
    hw = (4 << 13) | (0 << 12) | (rd << 7) | (rs2 << 2) | 0x2
    return struct.pack("<H", hw)


def enc_c_lw(rd_prime: int, rs1_prime: int, uimm: int) -> bytes:
    assert 8 <= rd_prime <= 15 and 8 <= rs1_prime <= 15 and (uimm % 4) == 0
    hw = (
        (2 << 13)
        | (((uimm >> 3) & 7) << 10)
        | ((rs1_prime - 8) << 7)
        | (((uimm >> 2) & 1) << 6)
        | (((uimm >> 6) & 1) << 5)
        | ((rd_prime - 8) << 2)
        | 0x0
    )
    return struct.pack("<H", hw)


def enc_c_sw(rs2_prime: int, rs1_prime: int, uimm: int) -> bytes:
    assert 8 <= rs2_prime <= 15 and 8 <= rs1_prime <= 15 and (uimm % 4) == 0
    hw = (
        (6 << 13)
        | (((uimm >> 3) & 7) << 10)
        | ((rs1_prime - 8) << 7)
        | (((uimm >> 2) & 1) << 6)
        | (((uimm >> 6) & 1) << 5)
        | ((rs2_prime - 8) << 2)
        | 0x0
    )
    return struct.pack("<H", hw)


def enc_c_j(offset: int) -> bytes:
    im = _u(offset, 12)
    hw = (
        (5 << 13)
        | (((im >> 11) & 1) << 12)
        | (((im >> 4) & 1) << 11)
        | (((im >> 8) & 3) << 9)
        | (((im >> 10) & 1) << 8)
        | (((im >> 6) & 1) << 7)
        | (((im >> 7) & 1) << 6)
        | (((im >> 1) & 7) << 3)
        | (((im >> 5) & 1) << 2)
        | 0x1
    )
    return struct.pack("<H", hw)


def enc_c_jr(rs1: int) -> bytes:
    hw = (4 << 13) | (0 << 12) | (rs1 << 7) | 0x2
    return struct.pack("<H", hw)


def _audit(code: bytes, base_addr: int = 0x60060400) -> Tuple[int, List[str], List[str]]:
    fatals: List[str] = []
    warnings: List[str] = []
    wfi = mkuf2._audit_exec_region(".text", base_addr, code, fatals, warnings)
    return wfi, fatals, warnings


def _build_valid_uf2(code_len: int = 0x200) -> bytearray:
    """Create a minimal cryptographically valid Baochip-1x UF2 image."""
    code_bin = mkuf2.make_jal_x0(0x100) + bytes(0x100 - 4) + enc_nop() * ((code_len - 0x100) // 4)
    sigblock = mkuf2.build_sigblock(code_bin, sign=True)
    full_img = sigblock + code_bin
    return bytearray(mkuf2.pack_uf2(full_img, mkuf2.BAREMETAL_START))


def _verify_bytes(uf2_bytes: bytes, max_addr: int = mkuf2.RRAM_HARD_MAX_ADDR) -> None:
    with tempfile.NamedTemporaryFile(suffix=".uf2") as tf:
        p = Path(tf.name)
        p.write_bytes(uf2_bytes)
        buf = io.StringIO()
        with redirect_stdout(buf):
            mkuf2.verify_uf2(p, max_addr=max_addr)


# ---------------------------------------------------------------------------
# HIGH-01: CFG Constant Propagation Tests
# ---------------------------------------------------------------------------

class TestHigh01CfgConstantProp(unittest.TestCase):
    def test_wfi_detected_fatal(self) -> None:
        code = enc_nop() + enc_wfi() + enc_nop()
        wfi, fatals, _ = _audit(code)
        self.assertEqual(wfi, 1)
        self.assertTrue(any("WFI" in f for f in fatals), fatals)

    def test_rrc_cr_read_across_forward_branch(self) -> None:
        # 0x00: lui a0, 0x40000
        # 0x04: beq a1, x0, +8  (-> 0x0C)
        # 0x08: nop
        # 0x0C: lw  a2, 0(a0)   <-- branch target; must STILL know a0 == 0x4000_0000!
        code = enc_lui(10, 0x40000000) + enc_beq(11, 0, 8) + enc_nop() + enc_lw(12, 10, 0)
        _, fatals, _ = _audit(code)
        self.assertTrue(any("LOAD from RRC 0x40000000" in f for f in fatals), fatals)

    def test_rrc_cr_read_across_unconditional_jumps(self) -> None:
        # JAL x0, +8 -> lw a2, 0(a0)
        code_jal = enc_lui(10, 0x40000000) + enc_jal(0, 8) + enc_nop() + enc_lw(12, 10, 0)
        _, fatals, _ = _audit(code_jal)
        self.assertTrue(any("LOAD from RRC 0x40000000" in f for f in fatals), fatals)

        # 16-bit C.J +6 -> lw a2, 0(a0)
        code_cj = enc_lui(10, 0x40000000) + enc_c_j(6) + enc_nop() + enc_lw(12, 10, 0)
        _, fatals2, _ = _audit(code_cj)
        self.assertTrue(any("LOAD from RRC 0x40000000" in f for f in fatals2), fatals2)

    def test_rrc_read_inside_loop_hoisted_base(self) -> None:
        # 0x00: lui a0, 0x40000
        # 0x04: lw  a2, 0(a0)   <-- loop header (target of back-edge)
        # 0x08: bne a1, x0, -4  (-> 0x04)
        code = enc_lui(10, 0x40000000) + enc_lw(12, 10, 0) + enc_bne(11, 0, -4)
        _, fatals, _ = _audit(code)
        self.assertTrue(any("LOAD from RRC 0x40000000" in f for f in fatals), fatals)

    def test_rrc_ar_0xf0_write_on_loop_backedge(self) -> None:
        # Iteration 1 writes 0x4000_0000 (RRC_CR), loop adds 0xF0, iteration 2 writes 0x4000_00F0 (RRC_AR)!
        # 0x00: lui  a0, 0x40000
        # 0x04: sw   a1, 0(a0)
        # 0x08: addi a0, a0, 0xF0
        # 0x0C: bne  a2, x0, -8  (-> 0x04)
        code = enc_lui(10, 0x40000000) + enc_sw(11, 10, 0) + enc_addi(10, 10, 0xF0) + enc_bne(12, 0, -8)
        _, fatals, _ = _audit(code)
        self.assertTrue(any("RRC_AR self-destruct 0x400000f0" in f for f in fatals), fatals)

    def test_rrc_read_via_auipc_across_branch(self) -> None:
        # base_addr = 0x60060400 -> delta to 0x40000000 is (0x40000000 - 0x60060400) = 0xDFF9FC00
        # AUIPC adds upper20 = 0xDFF9F000 -> 0x60060400 + 0xDFF9F000 = 0x3FFFF400; ADDI +0xC00? (-0x400 from 0x40000400)
        # Simpler: AUIPC at 0x60060000 with 0xDFFA0000 -> 0x40000000 exact!
        code = enc_auipc(10, 0xDFFA0000) + enc_beq(11, 0, 8) + enc_nop() + enc_lw(12, 10, 0)
        _, fatals, _ = _audit(code, base_addr=0x60060000)
        self.assertTrue(any("LOAD from RRC 0x40000000" in f for f in fatals), fatals)

    def test_join_preserves_hazardous_base_with_benign_const(self) -> None:
        # Diamond CFG: path1 loads 0x4000_0000 (hazard), path2 loads 0x6100_0000 (benign SRAM),
        # merge -> lw a2, 0(a0). MUST NOT silently drop 0x4000_0000!
        # 0x00: beq a1, x0, +12 (-> 0x0C)
        # 0x04: lui a0, 0x40000
        # 0x08: jal x0, +8      (-> 0x10)
        # 0x0C: lui a0, 0x61000
        # 0x10: lw  a2, 0(a0)
        code = (
            enc_beq(11, 0, 12)
            + enc_lui(10, 0x40000000)
            + enc_jal(0, 8)
            + enc_lui(10, 0x61000000)
            + enc_lw(12, 10, 0)
        )
        _, fatals, _ = _audit(code)
        self.assertTrue(any("LOAD from RRC 0x40000000" in f for f in fatals), fatals)

    def test_join_preserves_hazardous_base_with_unknown(self) -> None:
        # Path 1: a0 = 0x4000_0000; Path 2: a0 = lw 0(a3) (unknown); merge -> sw a1, 0xF0(a0)
        code = (
            enc_beq(11, 0, 12)
            + enc_lui(10, 0x40000000)
            + enc_jal(0, 8)
            + enc_lw(10, 13, 0)
            + enc_sw(11, 10, 0xF0)
        )
        _, fatals, _ = _audit(code)
        self.assertTrue(any("RRC_AR self-destruct 0x400000f0" in f for f in fatals), fatals)

    def test_callee_saved_register_survives_call(self) -> None:
        # 0x00: lui s0 (x8), 0x40000
        # 0x04: jal ra, +12   (-> 0x10: dummy callee)
        # 0x08: lw  a0, 0(s0) <-- s0 preserved across call!
        # 0x0C: jal x0, 0     (halt)
        # 0x10: c.jr ra
        code = enc_lui(8, 0x40000000) + enc_jal(1, 12) + enc_lw(10, 8, 0) + enc_jal(0, 0) + enc_c_jr(1)
        _, fatals, _ = _audit(code)
        self.assertTrue(any("LOAD from RRC 0x40000000" in f for f in fatals), fatals)

    def test_hazard_propagated_into_direct_call(self) -> None:
        # 0x00: lui a0, 0x40000
        # 0x04: jal ra, +8    (-> 0x0C)
        # 0x08: jal x0, 0
        # 0x0C: lw  a0, 0(a0)
        # 0x10: c.jr ra
        code = enc_lui(10, 0x40000000) + enc_jal(1, 8) + enc_jal(0, 0) + enc_lw(10, 10, 0) + enc_c_jr(1)
        _, fatals, _ = _audit(code)
        self.assertTrue(any("LOAD from RRC 0x40000000" in f for f in fatals), fatals)

    def test_rrc_write_only_cr_across_branch_is_safe_warning(self) -> None:
        # Safe HardwareRram write-only RRC_CR store across a branch -> 0 fatals, 1 warning
        code = enc_lui(10, 0x40000000) + enc_beq(11, 0, 8) + enc_nop() + enc_sw(12, 10, 0)
        _, fatals, warnings = _audit(code)
        self.assertEqual(fatals, [])
        self.assertTrue(any("write-only RRC_CR SW" in w for w in warnings), warnings)

    def test_rrc_non_cr_offset_write_fatal(self) -> None:
        code = enc_lui(10, 0x40000000) + enc_sw(12, 10, 4)
        _, fatals, _ = _audit(code)
        self.assertTrue(any("non-RRC_CR RRC offset 0x40000004" in f for f in fatals), fatals)

    def test_evc_owc_boot_rram_hazards(self) -> None:
        code = (
            enc_lui(10, 0x40044000)
            + enc_lw(11, 10, 0)
            + enc_lui(12, 0x603DA000)
            + enc_sw(11, 12, 0)
            + enc_lui(13, 0x60020000)
            + enc_sw(11, 13, 0)
        )
        _, fatals, _ = _audit(code)
        self.assertTrue(any("forbidden EVC" in f for f in fatals), fatals)
        self.assertTrue(any("forbidden OWC/ACL/Slots/IFR" in f for f in fatals), fatals)
        self.assertTrue(any("forbidden boot0/boot1" in f for f in fatals), fatals)

    def test_unreachable_cycle_is_audited(self) -> None:
        # Indirectly called function whose entry IS a loop header (in_degree == 1 from back-edge).
        # 0x00: c.jr ra (2 B)
        # 0x02: lui a0, 0x40000 (4 B)  <-- loop header, back-edge target
        # 0x06: lw  a1, 0(a0)   (4 B)
        # 0x0A: bne a2, x0, -8  (-> 0x02)
        code = enc_c_jr(1) + enc_lui(10, 0x40000000) + enc_lw(11, 10, 0) + enc_bne(12, 0, -8)
        _, fatals, _ = _audit(code)
        self.assertTrue(any("LOAD from RRC 0x40000000" in f for f in fatals), fatals)

    def test_decrementing_benign_loop_terminates_cleanly(self) -> None:
        # Exercises benign constant widening without oscillation.
        code = enc_lui(10, 0x61001000) + enc_addi(10, 10, -4) + enc_sw(11, 10, 0) + enc_bne(10, 0, -8)
        _, fatals, warnings = _audit(code)
        self.assertEqual(fatals, [])
        self.assertEqual(warnings, [])

    def test_hazard_consts_overflow_fails_closed(self) -> None:
        # W37-S2-MED-01: Build >8 distinct RRC-range reaching addresses (8 in 0x3FFFF800..0x3FFFF81C
        # filling hazard_consts + 9th at 0x4000_00F0 RRC_AR), then SW 0(a0) -> MUST fail closed!
        # Loop starts a0 = 0x3FFFF800 and steps by +4 through RRC into RRC_AR, overflowing >8 entries.
        # 0x00: lui  a0, 0x3ffff
        # 0x04: addi a0, a0, 0x7FC
        # 0x08: addi a0, a0, 4       <-- loop header: 0x40000000, 0x40000004, ..., >8 distinct RRC addrs!
        # 0x0C: bne  a2, x0, -4      (-> 0x08, overflows hazard_consts > 8)
        # 0x10: sw   a1, 0(a0)       <-- MUST fail closed via _HOF_RRC_ANY / _HOF_RRC_AR!
        code_rrc = (
            enc_lui(10, 0x3FFFF000)
            + enc_addi(10, 10, 0x7FC)
            + enc_addi(10, 10, 4)
            + enc_bne(12, 0, -4)
            + enc_sw(11, 10, 0)
        )
        _, fatals_rrc, _ = _audit(code_rrc)
        self.assertTrue(any("overflowed RRC" in f for f in fatals_rrc), fatals_rrc)

        # BIO-BDMA overflow (>8 reaching BIO addresses) fails closed on LW (BLEP-003) and SW w/ 0x80 (BLEP-002).
        code_bio = (
            enc_lui(10, 0x50124000)
            + enc_addi(10, 10, 4)
            + enc_bne(12, 0, -4)
            + enc_lw(13, 10, 0)
            + enc_ori(11, 0, 0x80)
            + enc_sw(11, 10, 0)
        )
        _, fatals_bio, _ = _audit(code_bio)
        self.assertTrue(any("overflowed BIO-BDMA" in f and "BLEP-003" in f for f in fatals_bio), fatals_bio)
        self.assertTrue(any("BLEP-002" in f for f in fatals_bio), fatals_bio)


# ---------------------------------------------------------------------------
# HIGH-02: BLEP-002 Known-Bits RMW Tracking & BLEP-003 Write-Only BIO SFR
# ---------------------------------------------------------------------------

class TestHigh02Blep002AndBlep003(unittest.TestCase):
    def test_blep002_rmw_ori_0x80_fatal(self) -> None:
        code = enc_lui(10, 0x50124000) + enc_lw(11, 10, 0x08) + enc_ori(11, 11, 0x80) + enc_sw(11, 10, 0x08)
        _, fatals, _ = _audit(code)
        self.assertTrue(any("BLEP-002" in f for f in fatals), fatals)

    def test_blep002_rmw_ori_0x40_fatal(self) -> None:
        code = enc_lui(10, 0x50124000) + enc_lw(11, 10, 0x08) + enc_ori(11, 11, 0x40) + enc_sw(11, 10, 0x08)
        _, fatals, _ = _audit(code)
        self.assertTrue(any("BLEP-002" in f for f in fatals), fatals)

    def test_blep002_rmw_rvc_c_li_c_slli_c_or_c_sw_fatal(self) -> None:
        # 16-bit RVC RMW sequence: a0=0x5012_4000, a1=lw 8(a0), a2=1<<6 (0x40), c.or a1, a2, c.sw a1, 8(a0)
        code = (
            enc_lui(10, 0x50124000)
            + enc_c_lw(11, 10, 0x08)
            + enc_c_li(12, 1)
            + enc_c_slli(12, 6)
            + enc_c_or(11, 12)
            + enc_c_sw(11, 10, 0x08)
        )
        _, fatals, _ = _audit(code)
        self.assertTrue(any("BLEP-002" in f for f in fatals), fatals)

    def test_blep002_rmw_32bit_register_or_fatal(self) -> None:
        code = (
            enc_lui(10, 0x50124000)
            + enc_lw(11, 10, 0x08)
            + enc_addi(12, 0, 0xC0)
            + enc_or(11, 11, 12)
            + enc_sw(11, 10, 0x08)
        )
        _, fatals, _ = _audit(code)
        self.assertTrue(any("BLEP-002" in f for f in fatals), fatals)

    def test_blep002_rmw_conditional_branch_sets_bit7_fatal(self) -> None:
        # Only one branch sets bit 7 via ORI 0x80 before merged SW to SFR_CONFIG.
        # 0x00: lui a0, 0x50124
        # 0x04: lw  a1, 8(a0)
        # 0x08: beq a2, x0, +8  (-> 0x10)
        # 0x0C: ori a1, a1, 0x80
        # 0x10: sw  a1, 8(a0)
        code = (
            enc_lui(10, 0x50124000)
            + enc_lw(11, 10, 0x08)
            + enc_beq(12, 0, 8)
            + enc_ori(11, 11, 0x80)
            + enc_sw(11, 10, 0x08)
        )
        _, fatals, _ = _audit(code)
        self.assertTrue(any("BLEP-002" in f for f in fatals), fatals)

    def test_blep002_rmw_clear_then_xori_or_addi_bit6_fatal(self) -> None:
        # ANDI ~0xC0 clears bits [7:6] -> known_zeros includes 0xC0 -> XORI 0x80 sets bit 7!
        code_xor = (
            enc_lui(10, 0x50124000)
            + enc_lw(11, 10, 0x08)
            + enc_andi(11, 11, -0xC1)  # ~0xC0
            + enc_xori(11, 11, 0x80)
            + enc_sw(11, 10, 0x08)
        )
        _, fatals_xor, _ = _audit(code_xor)
        self.assertTrue(any("BLEP-002" in f for f in fatals_xor), fatals_xor)

        # ANDI ~0xFF clears low byte -> ADDI +0x40 sets bit 6!
        code_add = (
            enc_lui(10, 0x50124000)
            + enc_lw(11, 10, 0x08)
            + enc_andi(11, 11, -0x100)  # ~0xFF
            + enc_addi(11, 11, 0x40)
            + enc_sw(11, 10, 0x08)
        )
        _, fatals_add, _ = _audit(code_add)
        self.assertTrue(any("BLEP-002" in f for f in fatals_add), fatals_add)

    def test_blep002_safe_rmw_patterns_pass(self) -> None:
        # 1. Clear [7:6] and set bits [5:0]
        code1 = (
            enc_lui(10, 0x50124000)
            + enc_lw(11, 10, 0x08)
            + enc_andi(11, 11, -0xC1)
            + enc_ori(11, 11, 0x3F)
            + enc_sw(11, 10, 0x08)
        )
        self.assertEqual(_audit(code1)[1], [])

        # 2. Set bit 7 then clear bits [7:6] before store
        code2 = (
            enc_lui(10, 0x50124000)
            + enc_lw(11, 10, 0x08)
            + enc_ori(11, 11, 0x80)
            + enc_andi(11, 11, 0x3F)
            + enc_sw(11, 10, 0x08)
        )
        self.assertEqual(_audit(code2)[1], [])

        # 3. RMW setting only low bits [5:0]
        code3 = enc_lui(10, 0x50124000) + enc_lw(11, 10, 0x08) + enc_ori(11, 11, 0x15) + enc_sw(11, 10, 0x08)
        self.assertEqual(_audit(code3)[1], [])

        # 4. ANDI with 0x3F (explicitly clearing bits [7:6]) passes cleanly
        code4 = enc_lui(10, 0x50124000) + enc_lw(11, 10, 0x08) + enc_andi(11, 11, 0x3F) + enc_sw(11, 10, 0x08)
        self.assertEqual(_audit(code4)[1], [])

        # 5. Direct constant with bits [7:6] == 0
        code5 = enc_lui(10, 0x50124000) + enc_c_li(11, 0x1F) + enc_c_sw(11, 10, 0x08)
        self.assertEqual(_audit(code5)[1], [])

        # 6. C.ANDI clearing bits [7:6]
        code6 = enc_lui(10, 0x50124000) + enc_c_lw(11, 10, 0x08) + enc_c_andi(11, 0x1F) + enc_c_sw(11, 10, 0x08)
        self.assertEqual(_audit(code6)[1], [])

    def test_blep002_may_set_ones_drop_bypasses_blocked(self) -> None:
        # W37-S2-HIGH-01: None of these sequences may drop `may_set_ones`!
        # 1. ORI 0x80 followed by AND with unknown register a2
        code_and_unk = (
            enc_lui(10, 0x50124000)
            + enc_lw(11, 10, 0x08)
            + enc_ori(11, 11, 0x80)
            + enc_and(11, 11, 12)
            + enc_sw(11, 10, 0x08)
        )
        self.assertTrue(any("BLEP-002" in f for f in _audit(code_and_unk)[1]))

        # 2. XORI 0x80 directly on unknown register (can flip bit 7 from 0 -> 1)
        code_xori_unk = (
            enc_lui(10, 0x50124000)
            + enc_lw(11, 10, 0x08)
            + enc_xori(11, 11, 0x80)
            + enc_sw(11, 10, 0x08)
        )
        self.assertTrue(any("BLEP-002" in f for f in _audit(code_xori_unk)[1]))

        # 3. ORI 0x80 followed by ADDI +1 (must preserve may_set_ones!)
        code_ori_addi = (
            enc_lui(10, 0x50124000)
            + enc_lw(11, 10, 0x08)
            + enc_ori(11, 11, 0x80)
            + enc_addi(11, 11, 1)
            + enc_sw(11, 10, 0x08)
        )
        self.assertTrue(any("BLEP-002" in f for f in _audit(code_ori_addi)[1]))

        # 4. ORI 0x80 followed by SUB zero (exact copy) and SUB unknown
        code_sub_zero = (
            enc_lui(10, 0x50124000)
            + enc_lw(11, 10, 0x08)
            + enc_ori(11, 11, 0x80)
            + enc_sub(11, 11, 0)
            + enc_sw(11, 10, 0x08)
        )
        self.assertTrue(any("BLEP-002" in f for f in _audit(code_sub_zero)[1]))

        code_sub_unk = (
            enc_lui(10, 0x50124000)
            + enc_lw(11, 10, 0x08)
            + enc_ori(11, 11, 0x80)
            + enc_sub(11, 11, 12)
            + enc_sw(11, 10, 0x08)
        )
        self.assertTrue(any("BLEP-002" in f for f in _audit(code_sub_unk)[1]))

        # 5. ORI 0x80 followed by non-constant SLL by unknown register a2
        code_sll_unk = (
            enc_lui(10, 0x50124000)
            + enc_lw(11, 10, 0x08)
            + enc_ori(11, 11, 0x80)
            + enc_sll(11, 11, 12)
            + enc_sw(11, 10, 0x08)
        )
        self.assertTrue(any("BLEP-002" in f for f in _audit(code_sll_unk)[1]))

        # 6. Helium #43 HIGH: RV32M DIV/DIVU/REM/REMU/MULH/MULHSU/MULHU must NEVER wipe may_set_ones!
        for name, enc_fn in [
            ("MULH", enc_mulh),
            ("MULHSU", enc_mulhsu),
            ("MULHU", enc_mulhu),
            ("DIV", enc_div),
            ("DIVU", enc_divu),
            ("REM", enc_rem),
            ("REMU", enc_remu),
        ]:
            code_rv32m = (
                enc_lui(10, 0x50124000)
                + enc_lw(11, 10, 0x08)
                + enc_ori(11, 11, 0x80)
                + enc_fn(11, 11, 12)
                + enc_sw(11, 10, 0x08)
            )
            fatals = _audit(code_rv32m)[1]
            self.assertTrue(any("BLEP-002" in f for f in fatals), f"{name} wiped may_set_ones: {fatals}")

    def test_rv32m_exact_semantics_and_hazard_propagation(self) -> None:
        # RV32M div-by-0 and INT_MIN/-1 semantics
        self.assertEqual(mkuf2._rv32m_div(123, 0), 0xFFFFFFFF)
        self.assertEqual(mkuf2._rv32m_div(0x80000000, 0xFFFFFFFF), 0x80000000)
        self.assertEqual(mkuf2._rv32m_div(0xFFFFFFF9, 3), 0xFFFFFFFE)  # -7 / 3 == -2
        self.assertEqual(mkuf2._rv32m_divu(0x80000000, 2), 0x40000000)
        self.assertEqual(mkuf2._rv32m_divu(123, 0), 0xFFFFFFFF)
        self.assertEqual(mkuf2._rv32m_rem(0x80000000, 0xFFFFFFFF), 0)
        self.assertEqual(mkuf2._rv32m_rem(0xFFFFFFF9, 3), 0xFFFFFFFF)  # -7 % 3 == -1
        self.assertEqual(mkuf2._rv32m_rem(0x40000000, 0), 0x40000000)
        self.assertEqual(mkuf2._rv32m_remu(0x40000000, 0), 0x40000000)

        # Constructing 0x4000_0000 via DIVU(0x8000_0000, 2) followed by LW must be caught!
        code_divu_rrc = (
            enc_lui(10, 0x80000000)
            + enc_addi(11, 0, 2)
            + enc_divu(10, 10, 11)
            + enc_lw(12, 10, 0)
        )
        _, fatals, _ = _audit(code_divu_rrc)
        self.assertTrue(any("LOAD from RRC 0x40000000" in f for f in fatals), fatals)

        # Constructing 0x4000_0000 via REM(0x4000_0000, 0) (div-by-0 returns dividend!) must be caught!
        code_rem0_rrc = enc_lui(10, 0x40000000) + enc_rem(10, 10, 0) + enc_lw(12, 10, 0)
        _, fatals_rem0, _ = _audit(code_rem0_rrc)
        self.assertTrue(any("LOAD from RRC 0x40000000" in f for f in fatals_rem0), fatals_rem0)

    def test_eval_binary_overflow_scans_remaining_pairs_for_hazards_and_bits(self) -> None:
        # Helium #43 MED-2: 6 x 6 = 36 pairs (> 16). Last pair hits 0x4000_00F0 (RRC) and sets bit 7 (0x80).
        a_pairs = {(0x3FFF0000 + i * 0x1000, -1) for i in range(5)} | {(0x40000000, -1)}
        b_pairs = {(i * 4, -1) for i in range(5)} | {(0xF0, -1)}
        rv_a = mkuf2._reg_from_pairs(a_pairs, False, 0, 0, 0)
        rv_b = mkuf2._reg_from_pairs(b_pairs, False, 0, 0, 0)
        res = mkuf2._eval_binary(rv_a, rv_b, lambda x, y: x + y, None)
        self.assertTrue(res.consts_overflow)
        self.assertTrue(res.has_unknown)
        self.assertNotEqual(res.hazard_overflow & mkuf2._HOF_RRC_AR, 0)
        self.assertNotEqual(res.may_set_ones & 0x80, 0)

    def test_mkuf2_01_hazard_base_with_unknown_or_non_hazard_overflow_fails_closed(self) -> None:
        # Helium #63 MKUF2-01 (HIGH): Combining a hazard base (0x4000_0000 RRC) with UNKNOWN
        # or with a non-hazard overflowed register MUST latch hazard_overflow instead of dropping it!
        # 1. Assembly test: lui a0, 0x40000; add a0, a0, a1 (a1=UNKNOWN); sw a2, 0(a0) -> FATAL!
        code_add_unk = enc_lui(10, 0x40000000) + enc_add(10, 10, 11) + enc_sw(12, 10, 0)
        _, fatals_unk, _ = _audit(code_add_unk)
        self.assertTrue(any("overflowed RRC" in f for f in fatals_unk), fatals_unk)

        # 2. Symmetric operand order: add a0, a1, a0 (UNKNOWN + RRC) -> lw a2, 0(a0) -> FATAL!
        code_unk_add = enc_lui(10, 0x40000000) + enc_add(10, 11, 10) + enc_lw(12, 10, 0)
        _, fatals_sym, _ = _audit(code_unk_add)
        self.assertTrue(any("overflowed RRC" in f for f in fatals_sym), fatals_sym)

        # 3. Hazard base combined with a non-hazard overflowed register (`consts_overflow=True`, `hazard_consts=()`).
        rv_rrc = mkuf2._reg_const(0x40000000, orig=0)
        rv_non_haz_ovf = mkuf2._RegVal((), (), True, True, 0, 0, 0, 0)
        res = mkuf2._eval_binary(rv_rrc, rv_non_haz_ovf, lambda x, y: x + y, mkuf2._bits_add)
        self.assertNotEqual(res.hazard_overflow & mkuf2._HOF_RRC_ANY, 0)
        self.assertNotEqual(res.hazard_overflow & mkuf2._HOF_RRC_AR, 0)

        # 4. EVC base + dynamic loop counter (non-hazard overflow) -> lw -> FATAL!
        code_evc_loop = (
            enc_lui(10, 0x40044000)
            + enc_addi(11, 0, 0)
            + enc_addi(11, 11, 4)
            + enc_bne(12, 0, -4)  # overflows a1 with non-hazard constants!
            + enc_add(10, 10, 11)
            + enc_lw(13, 10, 0)
        )
        _, fatals_evc, _ = _audit(code_evc_loop)
        self.assertTrue(any("overflowed EVC" in f for f in fatals_evc), fatals_evc)

    def test_mkuf2_02_may_set_ones_with_unknown_in_binary_ops(self) -> None:
        # Helium #63 MKUF2-02 (MED): Combining safe constant with UNKNOWN in OR/ADD/AND must
        # soundly over-approximate UNKNOWN as `may_set_ones = ~known_zeros` (0xFFFFFFFF for UNKNOWN).
        # 1. `0x300 | UNKNOWN` written to BIO SFR_CONFIG -> FATAL BLEP-002!
        code_or_unk = (
            enc_lui(10, 0x50124000)
            + enc_addi(11, 0, 0x300)
            + enc_or(11, 11, 12)  # a2 is UNKNOWN -> may set bits [7:6]
            + enc_sw(11, 10, 0x08)
        )
        _, fatals_or, _ = _audit(code_or_unk)
        self.assertTrue(any("BLEP-002" in f for f in fatals_or), fatals_or)

        # 2. `0x300 + UNKNOWN` written to BIO SFR_CONFIG -> FATAL BLEP-002!
        code_add_unk = (
            enc_lui(10, 0x50124000)
            + enc_addi(11, 0, 0x300)
            + enc_add(11, 11, 12)
            + enc_sw(11, 10, 0x08)
        )
        _, fatals_add, _ = _audit(code_add_unk)
        self.assertTrue(any("BLEP-002" in f for f in fatals_add), fatals_add)

        # 3. `UNKNOWN & 0x3C0` written to BIO SFR_CONFIG -> FATAL BLEP-002!
        code_and_bad = (
            enc_lui(10, 0x50124000)
            + enc_addi(12, 0, 0x3C0)
            + enc_and(11, 11, 12)
            + enc_sw(11, 10, 0x08)
        )
        _, fatals_and_bad, _ = _audit(code_and_bad)
        self.assertTrue(any("BLEP-002" in f for f in fatals_and_bad), fatals_and_bad)

        # 4. `UNKNOWN & 0x300` (known_zeros proves bits [7:6] == 0!) written to BIO SFR_CONFIG -> SAFE!
        code_and_safe = (
            enc_lui(10, 0x50124000)
            + enc_addi(12, 0, 0x300)
            + enc_and(11, 11, 12)
            + enc_sw(11, 10, 0x08)
        )
        _, fatals_and_safe, _ = _audit(code_and_safe)
        self.assertEqual(fatals_and_safe, [], fatals_and_safe)

        # 5. Direct unit check on `_eval_binary`: UNKNOWN | 0x300 yields `may_set_ones == 0xFFFFFFFF`.
        res_or = mkuf2._eval_binary(
            mkuf2._REG_UNKNOWN, mkuf2._reg_const(0x300), lambda x, y: x | y, mkuf2._bits_or
        )
        self.assertEqual(res_or.may_set_ones, 0xFFFFFFFF)
        res_and_safe = mkuf2._eval_binary(
            mkuf2._REG_UNKNOWN, mkuf2._reg_const(0x300), lambda x, y: x & y, mkuf2._bits_and
        )
        self.assertEqual(res_and_safe.may_set_ones & 0xC0, 0)

    def test_neon23_mkuf2_01_shift_overflow_and_unary_consts_overflow(self) -> None:
        # NEON23-MKUF2-01 (HIGH):
        # Witness 1: `slli 16` RRC->RRC on overflowed RRC base (`0x4000_4000 << 16 == 0x4000_0000`)!
        code_slli16_rrc = (
            enc_lui(10, 0x3FFFF000)
            + enc_addi(10, 10, 0x7FC)
            + enc_addi(10, 10, 4)      # loop overflows hazard_consts (>8 RRC addrs -> _HOF_RRC_*)
            + enc_bne(12, 0, -4)
            + enc_slli(10, 10, 16)     # modular interval image maps RRC -> RRC!
            + enc_lw(13, 10, 0)
        )
        _, fatals_slli16, _ = _audit(code_slli16_rrc)
        self.assertTrue(any("overflowed RRC" in f for f in fatals_slli16), fatals_slli16)

        # Direct unit check of exact `slli_overflow_flags`
        rrc_hof = mkuf2._HOF_RRC_ANY | mkuf2._HOF_RRC_AR
        self.assertNotEqual(mkuf2.slli_overflow_flags(rrc_hof, 16) & mkuf2._HOF_RRC_ANY, 0)
        self.assertEqual(mkuf2.slli_overflow_flags(rrc_hof, 1), 0)

        # Witness 2: `slli 1; srli 1` identity round-trip on overflowed RRC base MUST restore hazard_overflow!
        code_slli1_srli1 = (
            enc_lui(10, 0x3FFFF000)
            + enc_addi(10, 10, 0x7FC)
            + enc_addi(10, 10, 4)
            + enc_bne(12, 0, -4)
            + enc_slli(10, 10, 1)      # shifts RRC -> [0x7FFF_F000, 0x8002_1000) (tag recorded)
            + enc_srli(10, 10, 1)      # restores RRC hazard_overflow!
            + enc_sw(11, 10, 0)
        )
        _, fatals_id, _ = _audit(code_slli1_srli1)
        self.assertTrue(any("overflowed RRC" in f for f in fatals_id), fatals_id)

        # Unbounded increment loop (`a0 += 4`) wraps through `0x8000_0000`, so `srli 1` CAN hit
        # `0x4000_0000` (RRC_CR)! Helium #105 HIGH-1 preserves incoming `hof` across `srli`.
        code_srli1_loop_ovf = (
            enc_lui(10, 0x3FFFF000)
            + enc_addi(10, 10, 0x7FC)
            + enc_addi(10, 10, 4)
            + enc_bne(12, 0, -4)
            + enc_srli(10, 10, 1)
            + enc_lw(13, 10, 0)
        )
        _, fatals_srli1_loop_ovf, _ = _audit(code_srli1_loop_ovf)
        self.assertTrue(any("overflowed RRC" in f for f in fatals_srli1_loop_ovf), fatals_srli1_loop_ovf)

        # Direct right-shift of unshifted `hazard_consts` (`hof == 0`) keeps `hof == 0` (0 FPs!).
        code_srli1_safe = enc_lui(10, 0x40000000) + enc_srli(10, 10, 1) + enc_lw(13, 10, 0)
        self.assertEqual(_audit(code_srli1_safe)[1], [])

        # `1 << 30` (shifted benign constant) followed by `srli 1` MUST NOT false-positive!
        code_1_shl_30 = enc_addi(10, 0, 1) + enc_slli(10, 10, 30) + enc_srli(10, 10, 1) + enc_lw(13, 10, 0)
        self.assertEqual(_audit(code_1_shl_30)[1], [])

        # `_eval_unary_imm` with `consts_overflow=True` and reaching `hazard_consts` leaving `_is_hazard_addr`
        # MUST latch `hazard_overflow` so `addi -0x800; addi +0x800` cannot drop the hazard!
        rv_ovf_haz = mkuf2._RegVal((), ((0x40000000, 0),), True, True, 0, 0, 0, 0, 0)
        rv_out = mkuf2._eval_unary_imm(rv_ovf_haz, (-0x800) & 0xFFFFFFFF, lambda v, m: v + m, mkuf2._bits_add)
        self.assertEqual(rv_out.hazard_consts, ((0x3FFFF800, 0),))
        rv_left = mkuf2._eval_unary_imm(rv_out, (-4) & 0xFFFFFFFF, lambda v, m: v + m, mkuf2._bits_add)
        self.assertEqual(rv_left.hazard_consts, ())
        self.assertNotEqual(rv_left.hazard_overflow & mkuf2._HOF_RRC_ANY, 0)
        rv_back = mkuf2._eval_unary_imm(rv_left, 4, lambda v, m: v + m, mkuf2._bits_add)
        self.assertNotEqual(rv_back.hazard_overflow & mkuf2._HOF_RRC_ANY, 0)

    def test_neon27_mkuf2_01_shift_roundtrip_binary_tag_and_split_slli(self) -> None:
        # NEON27-MKUF2-01 (HIGH): Close all 3 verified shift/binary bypass witnesses!
        # Witness 1a: `srli 12; slli 12` on overflowed RRC base -> restores RRC hazard_overflow!
        code_srli12_slli12 = (
            enc_lui(10, 0x3FFFF000)
            + enc_addi(10, 10, 0x7FC)
            + enc_addi(10, 10, 4)      # loop overflows hazard_consts (>8 RRC addrs -> _HOF_RRC_*)
            + enc_bne(12, 0, -4)
            + enc_srli(10, 10, 12)     # hof=0, records (RRC, 12) in rshift_hof_bits
            + enc_slli(10, 10, 12)     # restores RRC hazard_overflow!
            + enc_sw(11, 10, 0)
        )
        _, fatals_w1a, _ = _audit(code_srli12_slli12)
        self.assertTrue(any("overflowed RRC" in f for f in fatals_w1a), fatals_w1a)

        # Witness 1b: `srli 1; slli 1` on overflowed EVC base -> restores EVC hazard_overflow!
        code_srli1_slli1 = (
            enc_lui(10, 0x40044000)
            + enc_addi(10, 10, 4)
            + enc_bne(12, 0, -4)
            + enc_srli(10, 10, 1)
            + enc_slli(10, 10, 1)
            + enc_lw(13, 10, 0)
        )
        _, fatals_w1b, _ = _audit(code_srli1_slli1)
        self.assertTrue(any("overflowed EVC" in f for f in fatals_w1b), fatals_w1b)

        # Witness 1c: Direct `srli 12` of unshifted `hazard_consts` (`hof == 0`, `consts_overflow=True`)
        # keeps `hof == 0` and records `(RRC, 12)` only in `rshift_hof_bits` (0 false positives!).
        rv_unshifted_rrc = mkuf2._RegVal((), ((0x40000000, 0),), True, True, 0, 0, 0, 0, 0, 0)
        rv_srli12 = mkuf2._eval_shift_imm(rv_unshifted_rrc, 12, lambda v, s: v >> s, mkuf2._bits_shr)
        self.assertEqual(rv_srli12.hazard_overflow, 0)
        self.assertNotEqual(rv_srli12.rshift_hof_bits, 0)
        rv_restored12 = mkuf2._eval_shift_imm(rv_srli12, 12, lambda v, s: v << s, mkuf2._bits_shl)
        self.assertNotEqual(rv_restored12.hazard_overflow & mkuf2._HOF_RRC_ANY, 0)

        # Witness 2a: `slli 1; add a0, a0, x0; srli 1` MUST preserve lshift_hof_bits across binary ADD!
        code_slli1_addx0_srli1 = (
            enc_lui(10, 0x3FFFF000)
            + enc_addi(10, 10, 0x7FC)
            + enc_addi(10, 10, 4)
            + enc_bne(12, 0, -4)
            + enc_slli(10, 10, 1)
            + enc_add(10, 10, 0)       # binary ADD with x0 must NOT drop lshift_hof_bits!
            + enc_srli(10, 10, 1)
            + enc_sw(11, 10, 0)
        )
        _, fatals_w2a, _ = _audit(code_slli1_addx0_srli1)
        self.assertTrue(any("overflowed RRC" in f for f in fatals_w2a), fatals_w2a)

        # Witness 2b: `_eval_binary` with `consts_overflow=True` and reaching `hazard_consts` leaving
        # `_is_hazard_addr` (`sub a0, a0, 0x1000`) MUST latch `hazard_overflow`!
        rv_ovf_haz = mkuf2._RegVal((), ((0x40000000, 0),), True, True, 0, 0, 0, 0, 0, 0)
        rv_off = mkuf2._reg_const(0x1000)
        rv_sub = mkuf2._eval_binary(rv_ovf_haz, rv_off, lambda x, y: x - y, None)
        self.assertEqual(rv_sub.hazard_consts, ())
        self.assertNotEqual(rv_sub.hazard_overflow & mkuf2._HOF_RRC_ANY, 0)
        rv_restored = mkuf2._eval_binary(rv_sub, rv_off, lambda x, y: x + y, mkuf2._bits_add)
        self.assertNotEqual(rv_restored.hazard_overflow & mkuf2._HOF_RRC_ANY, 0)

        # Witness 3a: Split `slli 8; slli 8` from overflowed EVC (0x4004_4000 << 16 == 0x4000_0000 RRC)!
        code_evc_split_slli = (
            enc_lui(10, 0x40044000)
            + enc_addi(10, 10, 4)      # overflows EVC hazard_consts
            + enc_bne(12, 0, -4)
            + enc_slli(10, 10, 8)
            + enc_slli(10, 10, 8)      # total shift 16 maps EVC -> RRC!
            + enc_lw(13, 10, 0)
        )
        _, fatals_w3a, _ = _audit(code_evc_split_slli)
        self.assertTrue(any("overflowed RRC" in f for f in fatals_w3a), fatals_w3a)

        # Witness 3b: Split `slli 8; slli 8` from overflowed BIO (0x5012_4000 << 16 == 0x4000_0000 RRC)!
        code_bio_split_slli = (
            enc_lui(10, 0x50124000)
            + enc_addi(10, 10, 4)      # overflows BIO-BDMA hazard_consts
            + enc_bne(12, 0, -4)
            + enc_slli(10, 10, 8)
            + enc_slli(10, 10, 8)      # total shift 16 maps BIO -> RRC!
            + enc_sw(11, 10, 0)
        )
        _, fatals_w3b, _ = _audit(code_bio_split_slli)
        self.assertTrue(any("overflowed RRC" in f for f in fatals_w3b), fatals_w3b)

    def test_helium89_high_nonsingleton_shifts_and_shifted_arith_bypasses(self) -> None:
        # Helium #89 HIGH: Close all 5 shift/arithmetic bypass patterns on hazard-tainted registers!
        # Pattern 1: Non-singleton `SLL`/`SRL`/`SRA` shift sets ({12, 0} or UNKNOWN) on shifted hazard.
        # 1a. Multi-const `SLL` ({12, 0}) restoring `srli 12` overflowed RRC base:
        code_p1a = (
            enc_lui(10, 0x3FFFF000)
            + enc_addi(10, 10, 0x7FC)
            + enc_addi(10, 10, 4)      # overflows RRC hazard_consts
            + enc_bne(12, 0, -4)
            + enc_srli(10, 10, 12)     # hof=0, rshift=(RRC, 12)
            + enc_addi(11, 0, 12)      # a1 = 12
            + enc_beq(14, 0, 8)        # branch: a1 = {12, 0}
            + enc_addi(11, 0, 0)
            + enc_sll(10, 10, 11)      # non-singleton SLL must restore RRC!
            + enc_lw(13, 10, 0)
        )
        _, fatals_p1a, _ = _audit(code_p1a)
        self.assertTrue(any("overflowed RRC" in f for f in fatals_p1a), fatals_p1a)

        # 1b. Multi-const `SRL` ({1, 0}) and `SRA` (UNKNOWN) restoring `slli 1` overflowed RRC base:
        code_p1b = (
            enc_lui(10, 0x3FFFF000)
            + enc_addi(10, 10, 0x7FC)
            + enc_addi(10, 10, 4)
            + enc_bne(12, 0, -4)
            + enc_slli(10, 10, 1)      # hof=0, lshift=(RRC, 1)
            + enc_addi(11, 0, 1)
            + enc_beq(14, 0, 8)
            + enc_addi(11, 0, 0)
            + enc_srl(10, 10, 11)      # non-singleton SRL must restore RRC!
            + enc_sw(15, 10, 0)
        )
        _, fatals_p1b, _ = _audit(code_p1b)
        self.assertTrue(any("overflowed RRC" in f for f in fatals_p1b), fatals_p1b)

        code_p1c = (
            enc_lui(10, 0x3FFFF000)
            + enc_addi(10, 10, 0x7FC)
            + enc_addi(10, 10, 4)
            + enc_bne(12, 0, -4)
            + enc_srli(10, 10, 12)
            + enc_sll(10, 10, 15)      # a5 is UNKNOWN -> feasible sh=12 restores RRC!
            + enc_lw(13, 10, 0)
        )
        _, fatals_p1c, _ = _audit(code_p1c)
        self.assertTrue(any("overflowed RRC" in f for f in fatals_p1c), fatals_p1c)

        code_p1d = (
            enc_lui(10, 0x40044000)
            + enc_addi(10, 10, 4)
            + enc_bne(12, 0, -4)
            + enc_slli(10, 10, 1)      # 0x8008_8000, lshift=(EVC, 1)
            + enc_srl(10, 10, 15)      # a5 is UNKNOWN -> feasible sh=1 restores EVC!
            + enc_lw(13, 10, 0)
        )
        _, fatals_p1d, _ = _audit(code_p1d)
        self.assertTrue(any("overflowed EVC" in f for f in fatals_p1d), fatals_p1d)

        # 1e. Non-singleton `SRA` ({0, 4}) on overflowed EVC base preserves EVC via sh=0!
        code_p1e = (
            enc_lui(10, 0x40044000)
            + enc_addi(10, 10, 4)
            + enc_bne(12, 0, -4)
            + enc_addi(11, 0, 4)
            + enc_beq(14, 0, 8)
            + enc_addi(11, 0, 0)
            + enc_sra(10, 10, 11)      # a1 = {4, 0} -> sh=0 preserves EVC!
            + enc_lw(13, 10, 0)
        )
        _, fatals_p1e, _ = _audit(code_p1e)
        self.assertTrue(any("overflowed EVC" in f for f in fatals_p1e), fatals_p1e)

        # Pattern 2: `ADD(a, a)` and `C.ADD(a, a)` (doubling = SLLI 1) on shifted hazard register!
        code_p2a = (
            enc_lui(10, 0x3FFFF000)
            + enc_addi(10, 10, 0x7FC)
            + enc_addi(10, 10, 4)
            + enc_bne(12, 0, -4)
            + enc_srli(10, 10, 1)      # 0x2000_0000, rshift=(RRC, 1)
            + enc_add(10, 10, 10)      # a0 + a0 == a0 << 1 == 0x4000_0000 (RRC)!
            + enc_lw(13, 10, 0)
        )
        _, fatals_p2a, _ = _audit(code_p2a)
        self.assertTrue(any("overflowed RRC" in f for f in fatals_p2a), fatals_p2a)

        code_p2b = (
            enc_lui(10, 0x3FFFF000)
            + enc_addi(10, 10, 0x7FC)
            + enc_addi(10, 10, 4)
            + enc_bne(12, 0, -4)
            + enc_srli(10, 10, 1)
            + enc_c_add(10, 10)        # 16-bit RVC C.ADD a0, a0!
            + enc_sw(15, 10, 0)
        )
        _, fatals_p2b, _ = _audit(code_p2b)
        self.assertTrue(any("overflowed RRC" in f for f in fatals_p2b), fatals_p2b)

        # Pattern 3: `MUL` of shifted hazard register (`srli 12; mul 4096` and cross-region `slli 8; mul 256`)!
        code_p3a = (
            enc_lui(10, 0x3FFFF000)
            + enc_addi(10, 10, 0x7FC)
            + enc_addi(10, 10, 4)
            + enc_bne(12, 0, -4)
            + enc_srli(10, 10, 12)     # rshift=(RRC, 12)
            + enc_lui(11, 0x00001000)  # 4096 = 1 << 12
            + enc_mul(10, 10, 11)      # restores RRC!
            + enc_lw(13, 10, 0)
        )
        _, fatals_p3a, _ = _audit(code_p3a)
        self.assertTrue(any("overflowed RRC" in f for f in fatals_p3a), fatals_p3a)

        code_p3b = (
            enc_lui(10, 0x50124000)
            + enc_addi(10, 10, 4)      # overflows BIO-BDMA
            + enc_bne(12, 0, -4)
            + enc_slli(10, 10, 8)      # lshift=(BIO, 8)
            + enc_addi(11, 0, 256)     # 1 << 8 -> total << 16 maps BIO -> RRC!
            + enc_mul(10, 10, 11)
            + enc_sw(0, 10, 0)         # store 0 to RRC (must catch RRC, not just BLEP-002!)
        )
        _, fatals_p3b, _ = _audit(code_p3b)
        self.assertTrue(any("overflowed RRC" in f for f in fatals_p3b), fatals_p3b)

        # Pattern 4: `DIVU` / `DIV` of shifted hazard register (`slli 1; divu 2` and `slli 1; div -2`)!
        code_p4a = (
            enc_lui(10, 0x3FFFF000)
            + enc_addi(10, 10, 0x7FC)
            + enc_addi(10, 10, 4)
            + enc_bne(12, 0, -4)
            + enc_slli(10, 10, 1)      # 0x8000_0000, lshift=(RRC, 1)
            + enc_addi(11, 0, 2)
            + enc_divu(10, 10, 11)     # 0x8000_0000 /u 2 == 0x4000_0000 (RRC)!
            + enc_sw(15, 10, 0)
        )
        _, fatals_p4a, _ = _audit(code_p4a)
        self.assertTrue(any("overflowed RRC" in f for f in fatals_p4a), fatals_p4a)

        code_p4b = (
            enc_lui(10, 0x3FFFF000)
            + enc_addi(10, 10, 0x7FC)
            + enc_addi(10, 10, 4)
            + enc_bne(12, 0, -4)
            + enc_slli(10, 10, 1)      # 0x8000_0000 (-2^31)
            + enc_addi(11, 0, -2)
            + enc_div(10, 10, 11)      # (-2^31) / (-2) == +0x4000_0000 (RRC)!
            + enc_lw(13, 10, 0)
        )
        _, fatals_p4b, _ = _audit(code_p4b)
        self.assertTrue(any("overflowed RRC" in f for f in fatals_p4b), fatals_p4b)

        # Pattern 5: `SUB` / `ADD(a, b)` with shifted hazard register (e.g. `sub a1, x0, a0; sub a0, a0, a1`
        # and `add a0, srli(RRC, 1), 0x2000_0000`)!
        code_p5a = (
            enc_lui(10, 0x3FFFF000)
            + enc_addi(10, 10, 0x7FC)
            + enc_addi(10, 10, 4)
            + enc_bne(12, 0, -4)
            + enc_srli(10, 10, 1)      # 0x2000_0000, rshift=(RRC, 1)
            + enc_sub(11, 0, 10)       # -0x2000_0000
            + enc_sub(10, 10, 11)      # 0x2000_0000 - (-0x2000_0000) == 0x4000_0000 (RRC)!
            + enc_lw(13, 10, 0)
        )
        _, fatals_p5a, _ = _audit(code_p5a)
        self.assertTrue(any("overflowed RRC" in f for f in fatals_p5a), fatals_p5a)

        code_p5b = (
            enc_lui(10, 0x3FFFF000)
            + enc_addi(10, 10, 0x7FC)
            + enc_addi(10, 10, 4)
            + enc_bne(12, 0, -4)
            + enc_srli(10, 10, 1)      # 0x2000_0000, rshift=(RRC, 1)
            + enc_lui(11, 0x20000000)  # non-hazard constant 0x2000_0000
            + enc_add(10, 10, 11)      # 0x4000_0000 (RRC)!
            + enc_lw(13, 10, 0)
        )
        _, fatals_p5b, _ = _audit(code_p5b)
        self.assertTrue(any("overflowed RRC" in f for f in fatals_p5b), fatals_p5b)

    def test_helium105_high1_high2_high3_med1_regressions(self) -> None:
        # HIGH-1a: Incoming `hof` preserved across `srli` (`0x4000_0000 + UNKNOWN` can hold
        # `0x8000_0000`, so `srli 1` reaches `0x4000_0000` RRC_CR!).
        code_h1a = (
            enc_lui(10, 0x40000000)
            + enc_add(10, 10, 11)      # a1=UNKNOWN -> hof=_HOF_RRC_*
            + enc_srli(10, 10, 1)      # must preserve incoming hof!
            + enc_lw(12, 10, 0)
        )
        _, fatals_h1a, _ = _audit(code_h1a)
        self.assertTrue(any("overflowed RRC" in f for f in fatals_h1a), fatals_h1a)

        # HIGH-1b: Non-identical register aliases sharing identical provenance (`mv a1, a0; add a0, a0, a1`
        # x16) shifting overflowed BOOT (`0x6000_4000 << 16 == 0x4000_0000` RRC) MUST trigger `check_load`!
        code_h1b = (
            enc_lui(10, 0x60000000)
            + enc_addi(10, 10, 4)
            + enc_bne(12, 0, -4)       # overflows BOOT hazard_consts -> hof=_HOF_BOOT
        )
        for _ in range(16):
            code_h1b += enc_c_mv(11, 10) + enc_add(10, 10, 11)
        code_h1b += enc_lw(13, 10, 0)
        _, fatals_h1b, _ = _audit(code_h1b)
        self.assertTrue(any("overflowed RRC" in f for f in fatals_h1b), fatals_h1b)

        # HIGH-2: Non-power-of-two MUL/DIVU/DIV/REM/REMU on shifted BOOT/OWC operand maps cross-region
        # into RRC (`(0x6000_0000 << 1) /u 3 == 0x4000_0000` RRC_CR!) -> MUST latch `_HOF_ALL` and fail `check_load`!
        code_h2_divu3 = (
            enc_lui(10, 0x60000000)
            + enc_addi(10, 10, 4)
            + enc_bne(12, 0, -4)       # hof=_HOF_BOOT
            + enc_slli(10, 10, 1)      # 0xC000_0000, lshift=(BOOT, 1)
            + enc_addi(11, 0, 3)
            + enc_divu(10, 10, 11)     # 0xC000_0000 /u 3 == 0x4000_0000 (RRC)!
            + enc_lw(13, 10, 0)
        )
        _, fatals_h2_divu, _ = _audit(code_h2_divu3)
        self.assertTrue(any("overflowed RRC" in f for f in fatals_h2_divu), fatals_h2_divu)

        code_h2_mul3 = (
            enc_lui(10, 0x60000000)
            + enc_addi(10, 10, 4)
            + enc_bne(12, 0, -4)       # hof=_HOF_BOOT
            + enc_slli(10, 10, 1)      # lshift=(BOOT, 1)
            + enc_addi(11, 0, 3)
            + enc_mul(10, 10, 11)      # non-pow2 MUL -> _HOF_ALL!
            + enc_lw(13, 10, 0)
        )
        _, fatals_h2_mul, _ = _audit(code_h2_mul3)
        self.assertTrue(any("overflowed RRC" in f for f in fatals_h2_mul), fatals_h2_mul)

        code_h2_remu = (
            enc_lui(10, 0x603DA000)
            + enc_addi(10, 10, 4)
            + enc_bne(12, 0, -4)       # hof=_HOF_OWC
            + enc_srli(10, 10, 1)
            + enc_addi(11, 0, 5)
            + enc_remu(10, 10, 11)
            + enc_lw(13, 10, 0)
        )
        _, fatals_h2_remu, _ = _audit(code_h2_remu)
        self.assertTrue(any("overflowed RRC" in f for f in fatals_h2_remu), fatals_h2_remu)

        # HIGH-3a: Shifted hazard register + UNKNOWN operand in ADD/SUB latches `_HOF_ALL`!
        rv_rsh = mkuf2._eval_shift_imm(
            mkuf2._RegVal((), ((0x40000000, 0),), True, True, 0, 0, 0, 0, 0, 0),
            1,
            lambda v, s: v >> s,
            mkuf2._bits_shr,
        )
        self.assertEqual(rv_rsh.hazard_overflow, 0)
        self.assertNotEqual(rv_rsh.rshift_hof_bits, 0)
        res_add_unk = mkuf2._eval_add_regs(10, 11, rv_rsh, mkuf2._REG_UNKNOWN)
        self.assertEqual(res_add_unk.hazard_overflow, mkuf2._HOF_ALL)

        # HIGH-3b: Two-step constant addition on shifted hazard (`srli 1; +0x1000_0000; +0x1000_0000`)
        # MUST NOT retain stale shift provenance and evade RRC detection!
        res_step1 = mkuf2._eval_add_regs(10, 11, rv_rsh, mkuf2._reg_const(0x10000000))
        self.assertEqual(res_step1.hazard_overflow, mkuf2._HOF_ALL)
        self.assertEqual(res_step1.rshift_hof_bits, 0)
        res_addi = mkuf2._eval_unary_imm(rv_rsh, 4, lambda v, m: v + m, mkuf2._bits_add)
        self.assertEqual(res_addi.hazard_overflow, mkuf2._HOF_ALL)
        self.assertEqual(res_addi.rshift_hof_bits, 0)

        # HIGH-3c: Bitwise ops (`XOR`/`OR`/`AND`/`XORI`/`ORI`/`ANDI`) on shifted hazard latch `_HOF_ALL`!
        for op_fn, bits_fn in (
            (lambda a, b: a ^ b, mkuf2._bits_xor),
            (lambda a, b: a | b, mkuf2._bits_or),
            (lambda a, b: a & b, mkuf2._bits_and),
        ):
            r_reg = mkuf2._eval_bitwise_reg(rv_rsh, mkuf2._reg_const(0x60000000), op_fn, bits_fn)
            self.assertEqual(r_reg.hazard_overflow, mkuf2._HOF_ALL)
            r_imm = mkuf2._eval_unary_imm(rv_rsh, 0x10, op_fn, bits_fn)
            self.assertEqual(r_imm.hazard_overflow, mkuf2._HOF_ALL)

        # End-to-end assembly test for HIGH-3c: `srli(BOOT, 1) ^ 0x7000_0000 -> RRC` via `xor`!
        code_h3_xor = (
            enc_lui(10, 0x60000000)
            + enc_addi(10, 10, 4)
            + enc_bne(12, 0, -4)
            + enc_srli(10, 10, 1)
            + enc_lui(11, 0x70000000)
            + enc_op(0x00, 4, 10, 10, 11)  # XOR a0, a0, a1 -> 0x4000_0000 (RRC)!
            + enc_lw(13, 10, 0)
        )
        _, fatals_h3_xor, _ = _audit(code_h3_xor)
        self.assertTrue(any("overflowed RRC" in f for f in fatals_h3_xor), fatals_h3_xor)

        # MED-1: Partial SB/SH stores to RRC_CR (0x4000_0000) MUST be FATAL (only full-word SW allowed)!
        code_sb_rrc = enc_lui(10, 0x40000000) + enc_sb(11, 10, 0)
        _, fatals_sb, _ = _audit(code_sb_rrc)
        self.assertTrue(any("partial/non-SW store to RRC_CR" in f for f in fatals_sb), fatals_sb)

        code_sh_rrc = enc_lui(10, 0x40000000) + enc_sh(11, 10, 0)
        _, fatals_sh, _ = _audit(code_sh_rrc)
        self.assertTrue(any("partial/non-SW store to RRC_CR" in f for f in fatals_sh), fatals_sh)

        # Full-word SW to RRC_CR (0x4000_0000) remains allowlisted (0 fatals, 1 warning).
        code_sw_rrc = enc_lui(10, 0x40000000) + enc_sw(11, 10, 0)
        _, fatals_sw, warns_sw = _audit(code_sw_rrc)
        self.assertEqual(fatals_sw, [])
        self.assertTrue(any("write-only RRC_CR SW" in w for w in warns_sw), warns_sw)

    def test_neon23_mkuf2_02_shift_add_carry_and_sub_borrow_blep002(self) -> None:
        # NEON23-MKUF2-02 (MED):
        # Witness 3: `slli a1, UNKNOWN, 6` written to BIO SFR_CONFIG -> FATAL BLEP-002!
        code_slli_unk6 = (
            enc_lui(10, 0x50124000)
            + enc_slli(11, 12, 6)      # a2 is UNKNOWN -> bit 0 may be 1 -> shifts into bit 6 (0x40)!
            + enc_sw(11, 10, 0x08)
        )
        _, fatals_slli, _ = _audit(code_slli_unk6)
        self.assertTrue(any("BLEP-002" in f for f in fatals_slli), fatals_slli)

        # Safe shift: `(UNKNOWN & 1) << 5` proves bits [7:6] are known-zero -> SAFE!
        code_slli_safe = (
            enc_lui(10, 0x50124000)
            + enc_andi(11, 12, 1)
            + enc_slli(11, 11, 5)
            + enc_sw(11, 10, 0x08)
        )
        self.assertEqual(_audit(code_slli_safe)[1], [])

        # Witness 4: `(UNKNOWN & 1) + 0x3F` carries into bit 6 (`0x40`) -> FATAL BLEP-002!
        code_add_carry = (
            enc_lui(10, 0x50124000)
            + enc_andi(11, 12, 1)
            + enc_addi(11, 11, 0x3F)
            + enc_sw(11, 10, 0x08)
        )
        _, fatals_carry, _ = _audit(code_add_carry)
        self.assertTrue(any("BLEP-002" in f for f in fatals_carry), fatals_carry)

        # Register ADD form `(UNKNOWN & 1) + 0x3F` -> FATAL BLEP-002!
        code_add_reg_carry = (
            enc_lui(10, 0x50124000)
            + enc_andi(11, 12, 1)
            + enc_addi(13, 0, 0x3F)
            + enc_add(11, 11, 13)
            + enc_sw(11, 10, 0x08)
        )
        _, fatals_reg_carry, _ = _audit(code_add_reg_carry)
        self.assertTrue(any("BLEP-002" in f for f in fatals_reg_carry), fatals_reg_carry)

        # Witness 5: `0 - (UNKNOWN & 1)` borrows into 0xFFFFFFFF (bits [7:6] = 0xC0) -> FATAL BLEP-002!
        code_sub_borrow = (
            enc_lui(10, 0x50124000)
            + enc_andi(11, 12, 1)
            + enc_sub(11, 0, 11)
            + enc_sw(11, 10, 0x08)
        )
        _, fatals_sub, _ = _audit(code_sub_borrow)
        self.assertTrue(any("BLEP-002" in f for f in fatals_sub), fatals_sub)

    def test_sfence_vma_falls_through_unlike_traps(self) -> None:
        # Helium #43 MED-3: SFENCE.VMA (0x12000073) must fall through so a0=0x4000_0000 reaches LW!
        self.assertEqual(mkuf2._decode_direct_branch_info(0x60060400, 4, 0x12000073), ("normal", None))
        for trap_insn in (0x00000073, 0x00100073, 0x30200073, 0x10200073):
            self.assertEqual(mkuf2._decode_direct_branch_info(0x60060400, 4, trap_insn), ("trap", None))
        code = enc_lui(10, 0x40000000) + enc_sfence_vma() + enc_lw(12, 10, 0)
        _, fatals, _ = _audit(code)
        self.assertTrue(any("LOAD from RRC 0x40000000" in f for f in fatals), fatals)

    def test_hazard_region_margin_excludes_bio_imem0(self) -> None:
        # Helium #43 LOW-6: Exact +/- 0x800 margin avoids false positives on BIO_IMEM0 (0x5012_5800+).
        self.assertEqual(mkuf2._hazard_region_flags(0x50125800), 0)
        self.assertEqual(mkuf2._hazard_region_flags(0x50125FFC), 0)
        self.assertEqual(mkuf2._hazard_region_flags(0x501237FC), 0)
        self.assertNotEqual(mkuf2._hazard_region_flags(0x50123800) & mkuf2._HOF_BIO_WO, 0)
        self.assertNotEqual(mkuf2._hazard_region_flags(0x501257FC) & mkuf2._HOF_BIO_WO, 0)

    def test_blep002_sb_and_sh_unaligned_sfr_config_fatal(self) -> None:
        # W37-S2-HIGH-02: BIO-BDMA APB decodes paddr[7:2], so SB at +9 and SH at +10 still hit SFR_CONFIG!
        code_sb = enc_lui(10, 0x50124000) + enc_addi(11, 0, 0x80) + enc_sb(11, 10, 9)
        self.assertTrue(any("BLEP-002" in f and "0x50124009" in f for f in _audit(code_sb)[1]))

        code_sh = enc_lui(10, 0x50124000) + enc_addi(11, 0, 0x40) + enc_sh(11, 10, 10)
        self.assertTrue(any("BLEP-002" in f and "0x5012400a" in f for f in _audit(code_sh)[1]))

    def test_blep002_amo_or_fatal_and_amo_and_safe(self) -> None:
        # AMOOR.W (f5=0x08) on 0x5012_4008 with 0x80 -> FATAL
        code_or = (
            enc_lui(10, 0x50124000)
            + enc_addi(10, 10, 0x08)
            + enc_addi(11, 0, 0x80)
            + enc_amo(0x08, 12, 10, 11)
        )
        _, fatals_or, _ = _audit(code_or)
        self.assertTrue(any("BLEP-002" in f for f in fatals_or), fatals_or)

        # AMOAND.W (f5=0x0C) on 0x5012_4008 with 0xFFFF_FF3F -> safe
        code_and = (
            enc_lui(10, 0x50124000)
            + enc_addi(10, 10, 0x08)
            + enc_addi(11, 0, -0xC1)
            + enc_amo(0x0C, 12, 10, 11)
        )
        self.assertEqual(_audit(code_and)[1], [])

    def test_blep003_bio_write_only_sfr_read_fatal(self) -> None:
        # Direct + across branch + RVC C.LW
        code = (
            enc_lui(10, 0x50124000)
            + enc_beq(11, 0, 8)
            + enc_nop()
            + enc_lw(12, 10, 0x84)
            + enc_addi(10, 10, 0xE0)
            + enc_c_lw(12, 10, 0x04)  # 0x5012_40E4 (WO)
        )
        _, fatals, _ = _audit(code)
        self.assertTrue(any("0x50124084" in f and "BLEP-003" in f for f in fatals), fatals)
        self.assertTrue(any("0x501240e4" in f and "BLEP-003" in f for f in fatals), fatals)

    def test_blep003_bio_readable_sfr_safe(self) -> None:
        code = enc_lui(10, 0x50124000) + enc_lw(11, 10, 0x08) + enc_lw(12, 10, 0x00)
        self.assertEqual(_audit(code)[1], [])

    def test_bits_add_soundness_exhaustive_4bit(self) -> None:
        """Exhaustively verify _bits_add known-ones/zeros soundness over all 4-bit abstract states."""
        mask = 0xF
        states = []
        for o in range(16):
            for z in range(16):
                if (o & z) == 0:
                    states.append((o, z))
        for o1, z1 in states:
            rv1 = mkuf2._RegVal((), (), True, True, o1, z1 | (~mask & 0xFFFFFFFF), o1)
            concrete1 = [x for x in range(16) if (x & o1) == o1 and (x & z1) == 0]
            for o2, z2 in states:
                rv2 = mkuf2._RegVal((), (), True, True, o2, z2 | (~mask & 0xFFFFFFFF), o2)
                ko, kz, _ = mkuf2._bits_add(rv1, rv2)
                ko4, kz4 = ko & mask, kz & mask
                self.assertEqual(ko4 & kz4, 0)
                concrete2 = [y for y in range(16) if (y & o2) == o2 and (y & z2) == 0]
                for x in concrete1:
                    for y in concrete2:
                        s = (x + y) & mask
                        self.assertEqual(s & ko4, ko4, f"unsound ones for ({o1},{z1})+({o2},{z2}): {x}+{y}={s}")
                        self.assertEqual(s & kz4, 0, f"unsound zeros for ({o1},{z1})+({o2},{z2}): {x}+{y}={s}")


# ---------------------------------------------------------------------------
# MED-05 & MED-06: Strict verify_uf2 & ELF Bounds Tests
# ---------------------------------------------------------------------------

class TestMed05Med06VerifyUf2AndBounds(unittest.TestCase):
    def test_valid_uf2_roundtrip(self) -> None:
        uf2 = _build_valid_uf2()
        _verify_bytes(bytes(uf2))

    def test_rejects_nonzero_block_trailing_padding(self) -> None:
        uf2 = _build_valid_uf2()
        # Offset 32 + 256 = 288 is the start of data[payload_size..476] padding in block 0.
        uf2[288] = 0xAA
        with self.assertRaisesRegex(ValueError, "non-zero trailing padding"):
            _verify_bytes(bytes(uf2))

        # Last byte of padding before magicEnd (offset 507) in final block.
        uf2_last = _build_valid_uf2()
        uf2_last[-5] = 0x01
        with self.assertRaisesRegex(ValueError, "non-zero trailing padding"):
            _verify_bytes(bytes(uf2_last))

    def test_rejects_bad_magic_flags_and_family_id(self) -> None:
        # Bad magicStart0
        u = _build_valid_uf2()
        struct.pack_into("<I", u, 0, 0xDEADBEEF)
        with self.assertRaisesRegex(ValueError, "bad UF2 magic"):
            _verify_bytes(bytes(u))

        # Bad magicStart1
        u = _build_valid_uf2()
        struct.pack_into("<I", u, 4, 0xDEADBEEF)
        with self.assertRaisesRegex(ValueError, "bad UF2 magic"):
            _verify_bytes(bytes(u))

        # Bad magicEnd
        u = _build_valid_uf2()
        struct.pack_into("<I", u, 508, 0xDEADBEEF)
        with self.assertRaisesRegex(ValueError, "bad UF2 magic"):
            _verify_bytes(bytes(u))

        # Bad flags (extra NOT_MAIN_FLASH bit)
        u = _build_valid_uf2()
        struct.pack_into("<I", u, 8, mkuf2.UF2_FLAG_FAMILY_ID_PRESENT | 0x1)
        with self.assertRaisesRegex(ValueError, "unexpected flags"):
            _verify_bytes(bytes(u))

        # Bad family ID
        u = _build_valid_uf2()
        struct.pack_into("<I", u, 28, 0x12345678)
        with self.assertRaisesRegex(ValueError, "wrong family_id"):
            _verify_bytes(bytes(u))

    def test_rejects_non_monotonic_and_duplicate_block_no(self) -> None:
        # Duplicate block_no (block 1 claims block_no=0)
        u = _build_valid_uf2()
        struct.pack_into("<I", u, 512 + 20, 0)
        with self.assertRaisesRegex(ValueError, "duplicate block_no"):
            _verify_bytes(bytes(u))

        # Non-monotonic block_no (block 1 claims block_no=2)
        u = _build_valid_uf2()
        struct.pack_into("<I", u, 512 + 20, 2)
        with self.assertRaisesRegex(ValueError, "non-monotonic"):
            _verify_bytes(bytes(u))

    def test_rejects_duplicate_and_overlapping_addresses(self) -> None:
        # Duplicate address (block 1 targets same address as block 0)
        u = _build_valid_uf2()
        struct.pack_into("<I", u, 512 + 12, mkuf2.BAREMETAL_START)
        with self.assertRaisesRegex(ValueError, "duplicate block address"):
            _verify_bytes(bytes(u))

        # Overlapping address (block 1 starts 128 bytes before block 0 ends)
        u = _build_valid_uf2()
        struct.pack_into("<I", u, 512 + 12, mkuf2.BAREMETAL_START + 128)
        with self.assertRaisesRegex(ValueError, "overlapping payload range"):
            _verify_bytes(bytes(u))

        # Non-contiguous gap (block 1 skips 256 bytes)
        u = _build_valid_uf2()
        struct.pack_into("<I", u, 512 + 12, mkuf2.BAREMETAL_START + 512)
        with self.assertRaisesRegex(ValueError, "non-contiguous address"):
            _verify_bytes(bytes(u))

    def test_rejects_num_blocks_mismatch_and_trailing_data(self) -> None:
        # Trailing unaligned byte after num_blocks * 512
        u = _build_valid_uf2() + b"\x00"
        with self.assertRaisesRegex(ValueError, "not a positive multiple of 512"):
            _verify_bytes(bytes(u))

        # Extra 512-byte UF2 block appended without updating num_blocks
        u = _build_valid_uf2()
        nblocks = len(u) // 512
        extra_addr = mkuf2.BAREMETAL_START + nblocks * mkuf2.UF2_PAYLOAD_SIZE
        extra_blk = (
            struct.pack(
                "<IIIIIIII",
                mkuf2.UF2_MAGIC_START0,
                mkuf2.UF2_MAGIC_START1,
                mkuf2.UF2_FLAG_FAMILY_ID_PRESENT,
                extra_addr,
                mkuf2.UF2_PAYLOAD_SIZE,
                nblocks,
                nblocks,  # stale num_blocks
                mkuf2.BAOCHIP_1X_UF2_FAMILY,
            )
            + bytes(476)
            + struct.pack("<I", mkuf2.UF2_MAGIC_END)
        )
        with self.assertRaisesRegex(ValueError, "num_blocks mismatch"):
            _verify_bytes(bytes(u + extra_blk))

        # Extra UF2 block appended AND num_blocks incremented in ALL headers (smuggled past signed_len!)
        u2 = bytearray(u + extra_blk)
        new_n = nblocks + 1
        for i in range(new_n):
            struct.pack_into("<I", u2, i * 512 + 24, new_n)
        with self.assertRaisesRegex(ValueError, "Unauthenticated trailing UF2 block"):
            _verify_bytes(bytes(u2))

        # Non-zero byte in unauthenticated tail of final block past signed_len
        u3 = _build_valid_uf2(code_len=0x180)  # leaves 0x80 trailing zero bytes in last block
        u3[-512 + 32 + 255] = 0x55
        with self.assertRaisesRegex(ValueError, "Non-zero unauthenticated trailing bytes"):
            _verify_bytes(bytes(u3))

    def test_rejects_sigblock_tampering_and_oob(self) -> None:
        # Non-zero unsigned AAD byte [0x48..0x84) when aad_len == 0
        u = _build_valid_uf2()
        u[32 + 0x48] = 0x42
        with self.assertRaisesRegex(ValueError, "unsigned sigblock AAD"):
            _verify_bytes(bytes(u))

        # Tampered Ed25519ph signature
        u = _build_valid_uf2()
        u[32 + 4] ^= 0x01
        with self.assertRaisesRegex(ValueError, "Ed25519ph signature verification FAILED"):
            _verify_bytes(bytes(u))

        # Bad sigblock version
        u = _build_valid_uf2()
        struct.pack_into("<I", u, 32 + mkuf2.UNSIGNED_LEN, 0x00000200)
        with self.assertRaisesRegex(ValueError, "Bad sigblock version/magic"):
            _verify_bytes(bytes(u))

        # OOB block address exceeding max_addr
        u = _build_valid_uf2()
        with self.assertRaisesRegex(ValueError, "ANTI-BRICK VIOLATION"):
            _verify_bytes(bytes(u), max_addr=mkuf2.BAREMETAL_START + 0x400)

    def test_verify_uf2_rejects_bad_trampoline_and_erased_start(self) -> None:
        # W37-S2-LOW-02: Bad trampoline @ +0x300 (even with valid Ed25519ph signature!) must be rejected.
        bad_tramp = enc_nop() + bytes(0x100 - 4) + enc_nop() * (0x100 // 4)
        uf2_tramp = mkuf2.pack_uf2(mkuf2.build_sigblock(bad_tramp, sign=True) + bad_tramp, mkuf2.BAREMETAL_START)
        with self.assertRaisesRegex(ValueError, "Unexpected legacy trampoline at \\+0x300"):
            _verify_bytes(uf2_tramp)

        # Erased/zeroed _start @ +0x400 (including low halfword 0x0000 / 0xFFFF) and WFI must be rejected.
        for bad_start_word in (0x00000000, 0xFFFFFFFF, 0x12340000, 0x1234FFFF):
            bad_code = mkuf2.make_jal_x0(0x100) + bytes(0x100 - 4) + struct.pack("<I", bad_start_word) + bytes(0xFC)
            uf2_start = mkuf2.pack_uf2(mkuf2.build_sigblock(bad_code, sign=True) + bad_code, mkuf2.BAREMETAL_START)
            with self.assertRaisesRegex(ValueError, "Invalid/uninitialized _start instruction"):
                _verify_bytes(uf2_start)

        wfi_code = mkuf2.make_jal_x0(0x100) + bytes(0x100 - 4) + enc_wfi() + bytes(0xFC)
        uf2_wfi = mkuf2.pack_uf2(mkuf2.build_sigblock(wfi_code, sign=True) + wfi_code, mkuf2.BAREMETAL_START)
        with self.assertRaisesRegex(ValueError, "Forbidden WFI instruction at _start"):
            _verify_bytes(uf2_wfi)

    def test_verify_uf2_bad_sig_does_not_print_ok_and_arb_bounds(self) -> None:
        # Bad signature must raise BEFORE printing "UF2 VERIFY OK".
        u = _build_valid_uf2()
        u[32 + 4] ^= 0xFF
        with tempfile.NamedTemporaryFile(suffix=".uf2") as tf:
            p = Path(tf.name)
            p.write_bytes(bytes(u))
            buf = io.StringIO()
            with redirect_stdout(buf):
                with self.assertRaisesRegex(ValueError, "Ed25519ph signature verification FAILED"):
                    mkuf2.verify_uf2(p)
            self.assertNotIn("UF2 VERIFY OK", buf.getvalue())

        # Anti-rollback bounds enforcement.
        code = mkuf2.make_jal_x0(0x100) + bytes(0x100 - 4) + enc_nop() * (0x100 // 4)
        with self.assertRaisesRegex(ValueError, "anti_rollback"):
            mkuf2.build_sigblock(code, sign=False, anti_rollback=0)
        with self.assertRaisesRegex(ValueError, "anti_rollback"):
            mkuf2.build_sigblock(code, sign=False, anti_rollback=0x100000000)

    def test_audit_elf_safety_non_alloc_sections_and_entry_checks(self) -> None:
        # W37-S2-LOW-01: ELF with only non-SHF_ALLOC SHT_PROGBITS sections (e.g. .comment) fails closed.
        seg_ok = mkuf2.ElfSegment(
            p_paddr=0x60060300,
            p_vaddr=0x60060300,
            p_offset=0x1000,
            p_filesz=0x200,
            p_memsz=0x200,
            p_flags=mkuf2.PF_X,
            data=enc_nop() * (0x200 // 4),
        )
        sec_comment = mkuf2.ElfSection(
            name=".comment",
            sh_type=mkuf2.SHT_PROGBITS,
            sh_flags=0,  # NOT SHF_ALLOC!
            sh_addr=0,
            sh_offset=0x2000,
            sh_size=16,
            data=b"GCC: (test)\x00\x00\x00\x00\x00",
        )
        _, fatals_no_alloc, _ = mkuf2.audit_elf_safety([seg_ok], [sec_comment], "rram-uf2", e_entry=0x60060400)
        self.assertTrue(any("no SHT_PROGBITS|SHF_ALLOC" in f for f in fatals_no_alloc), fatals_no_alloc)

        # W37-S2-LOW-01: Entry point outside any scanned executable region fails closed.
        sec_text_only = mkuf2.ElfSection(
            name=".text",
            sh_type=mkuf2.SHT_PROGBITS,
            sh_flags=mkuf2.SHF_ALLOC | mkuf2.SHF_EXECINSTR,
            sh_addr=0x60060300,
            sh_offset=0x1000,
            sh_size=0x100,
            data=enc_nop() * (0x100 // 4),
        )
        seg_narrow = mkuf2.ElfSegment(
            p_paddr=0x60060300,
            p_vaddr=0x60060300,
            p_offset=0x1000,
            p_filesz=0x100,
            p_memsz=0x100,
            p_flags=mkuf2.PF_X,
            data=sec_text_only.data,
        )
        _, fatals_entry, _ = mkuf2.audit_elf_safety([seg_narrow], [sec_text_only], "rram-uf2", e_entry=0x60060400)
        self.assertTrue(any("ELF entry point 0x60060400" in f for f in fatals_entry), fatals_entry)

        # Unaligned (odd) e_entry and e_entry at hi - 1 (e_entry + 2 > hi) must fail closed.
        _, fatals_odd, _ = mkuf2.audit_elf_safety([seg_narrow], [sec_text_only], "rram-uf2", e_entry=0x60060301)
        self.assertTrue(any("ELF entry point 0x60060301" in f for f in fatals_odd), fatals_odd)
        _, fatals_tail, _ = mkuf2.audit_elf_safety([seg_narrow], [sec_text_only], "rram-uf2", e_entry=0x600603FF)
        self.assertTrue(any("ELF entry point 0x600603ff" in f for f in fatals_tail), fatals_tail)

    def test_audit_elf_safety_oob_rram_segment_fatal(self) -> None:
        # Segment reaching Vault >= 0x603B_0000
        seg_oob = mkuf2.ElfSegment(
            p_paddr=0x603AF000,
            p_vaddr=0x603AF000,
            p_offset=0x1000,
            p_filesz=0x2000,
            p_memsz=0x2000,
            p_flags=mkuf2.PF_X,
            data=enc_nop() * (0x2000 // 4),
        )
        sec_oob = mkuf2.ElfSection(
            name=".text",
            sh_type=mkuf2.SHT_PROGBITS,
            sh_flags=mkuf2.SHF_ALLOC | mkuf2.SHF_EXECINSTR,
            sh_addr=0x603AF000,
            sh_offset=0x1000,
            sh_size=0x2000,
            data=seg_oob.data,
        )
        _, fatals, _ = mkuf2.audit_elf_safety([seg_oob], [sec_oob], "rram-uf2")
        self.assertTrue(any("Vault/OWC" in f or "hard Vault ceiling" in f for f in fatals), fatals)

        # Segment touching boot1 < 0x6006_0000
        seg_boot = mkuf2.ElfSegment(
            p_paddr=0x6005F000,
            p_vaddr=0x6005F000,
            p_offset=0x1000,
            p_filesz=0x1000,
            p_memsz=0x1000,
            p_flags=mkuf2.PF_X,
            data=enc_nop() * (0x1000 // 4),
        )
        sec_boot = mkuf2.ElfSection(
            name=".text",
            sh_type=mkuf2.SHT_PROGBITS,
            sh_flags=mkuf2.SHF_ALLOC | mkuf2.SHF_EXECINSTR,
            sh_addr=0x6005F000,
            sh_offset=0x1000,
            sh_size=0x1000,
            data=seg_boot.data,
        )
        _, fatals_boot, _ = mkuf2.audit_elf_safety([seg_boot], [sec_boot], "rram-uf2")
        self.assertTrue(any("boot0/boot1" in f for f in fatals_boot), fatals_boot)


# ---------------------------------------------------------------------------
# Real bao1x-httpd Binary Integration Tests (Zero False Positives)
# ---------------------------------------------------------------------------

class TestRealBao1xHttpdArtifacts(unittest.TestCase):
    def test_real_bao1x_httpd_uf2_verifies(self) -> None:
        uf2_path = REPO_ROOT / "bins/bao1x-httpd/target/bao1x_httpd_prod_src.uf2"
        if not uf2_path.exists():
            self.skipTest(f"Missing real UF2 artifact: {uf2_path}")
        buf = io.StringIO()
        with redirect_stdout(buf):
            mkuf2.verify_uf2(uf2_path)
        self.assertIn("UF2 VERIFY OK", buf.getvalue())

    def test_real_bao1x_httpd_elf_zero_fatals(self) -> None:
        elf_path = REPO_ROOT / "bins/bao1x-httpd/target/riscv32imac-unknown-none-elf/release/bao1x-httpd"
        if not elf_path.exists():
            self.skipTest(f"Missing real ELF artifact: {elf_path}")
        e_entry, segs, secs = mkuf2.parse_elf32(elf_path)
        wfi_count, fatals, warnings = mkuf2.audit_elf_safety(segs, secs, "rram-uf2", e_entry=e_entry)
        self.assertEqual(wfi_count, 0)
        self.assertEqual(fatals, [], f"Unexpected false positives on real ELF: {fatals}")
        # Verify CFG propagation actually tracked the real write-only RRC_CR SW across branches/loops.
        self.assertTrue(any("write-only RRC_CR SW" in w for w in warnings), warnings)


if __name__ == "__main__":
    unittest.main()
