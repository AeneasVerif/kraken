#!/usr/bin/env python3
"""
Self-Contained TTIHP27a Silicon Bench Bring-Up Self-Test ROM Generator
for `tt_um_tv0bio_harvard` (`Patch 09 split685` + `uartRxSel = 3` on `ui_in[3]`).

Zero external path dependencies; writes outputs to `--out-dir` (default: script directory).
Produces:
  1. `bringup_stage0_safeboot.{hex,bin}` — SRAM-free Stage 0 heartbeat (`bootPort = 2'b11`)
  2. `bringup_self_test.{hex,bin}`       — Full 5-stage diagnostic ROM (`bootPort = 2'b00`),
     verifying `IO_CFG[5:3] == 3` (`uartRxSel = 3` hardware default on `ui_in[3]`),
     UART loopback, `u_sram` March-C + `A_BM[0..31]`, `685`-latch GPR + 8-cycle MulDiv +
     Bitmanip/Zicond golden CRC (`0xA2293E31`), Early-Restart Quad `0xEB` + `FENCE.I`,
     `MixedSig`, `WFE` sleep/wake, and `WDT` valid-pet!
"""
import argparse
import json
from pathlib import Path

MMIO_BASE          = 0x00800000
DTCM_BASE          = 0x20000000
OFF_UART_DATA      = 0x00
OFF_UART_CTRL      = 0x04
OFF_CYCLE_CNT      = 0x08
OFF_WFE_CFG        = 0x10
OFF_WFE_TARGET     = 0x14
OFF_QSPI_CACHE_CFG = 0x20
OFF_IO_CFG         = 0x24
OFF_WDT_CFG        = 0x2C
OFF_DAC_CFG        = 0x30


def rv_clmul(a, b):
    a &= 0xFFFFFFFF; b &= 0xFFFFFFFF; r = 0
    for i in range(32):
        if (b >> i) & 1:
            r ^= (a << i)
    return r & 0xFFFFFFFF


def rv_clmulh(a, b):
    a &= 0xFFFFFFFF; b &= 0xFFFFFFFF; r = 0
    for i in range(1, 32):
        if (b >> i) & 1:
            r ^= (a >> (32 - i))
    return r & 0xFFFFFFFF


class MiniQuartzAsm:
    """Minimal self-contained RV32EMC+Bitmanip+CSR+BIO-Light assembler."""
    def __init__(self):
        self.words = []
        self.labels = {}
        self.fixups = []

    def pc(self): return len(self.words) * 4
    def label(self, name): self.labels[name] = self.pc()
    def emit(self, w): self.words.append(w & 0xFFFFFFFF)
    def nop(self): self.addi(0, 0, 0)
    def pad_to(self, byte_addr):
        assert self.pc() <= byte_addr, f"PC 0x{self.pc():x} > 0x{byte_addr:x}"
        while self.pc() < byte_addr:
            self.nop()

    def rtype(self, f7, rs2, rs1, f3, rd, opc=0x33):
        self.emit(((f7 & 0x7F) << 25) | ((rs2 & 31) << 20) | ((rs1 & 31) << 15) |
                  ((f3 & 7) << 12) | ((rd & 31) << 7) | (opc & 0x7F))
    def itype(self, imm, rs1, f3, rd, opc=0x13):
        self.emit(((imm & 0xFFF) << 20) | ((rs1 & 31) << 15) |
                  ((f3 & 7) << 12) | ((rd & 31) << 7) | (opc & 0x7F))
    def stype(self, imm, rs2, rs1, f3, opc=0x23):
        self.emit((((imm >> 5) & 0x7F) << 25) | ((rs2 & 31) << 20) | ((rs1 & 31) << 15) |
                  ((f3 & 7) << 12) | ((imm & 0x1F) << 7) | (opc & 0x7F))
    def utype(self, imm20, rd, opc=0x37):
        self.emit(((imm20 & 0xFFFFF) << 12) | ((rd & 31) << 7) | (opc & 0x7F))

    def jal(self, rd, lbl):
        self.fixups.append((len(self.words), "J", rd, lbl)); self.emit(0)
    def jalr(self, rd, rs1, imm=0): self.itype(imm, rs1, 0, rd, 0x67)
    def btype(self, f3, rs1, rs2, lbl):
        self.fixups.append((len(self.words), "B", (f3, rs1, rs2), lbl)); self.emit(0)

    def beq(self, rs1, rs2, lbl): self.btype(0, rs1, rs2, lbl)
    def bne(self, rs1, rs2, lbl): self.btype(1, rs1, rs2, lbl)
    def blt(self, rs1, rs2, lbl): self.btype(4, rs1, rs2, lbl)
    def bge(self, rs1, rs2, lbl): self.btype(5, rs1, rs2, lbl)

    def li(self, rd, val):
        val &= 0xFFFFFFFF
        lo = val & 0xFFF
        if lo >= 0x800: lo -= 0x1000
        hi = ((val - lo) >> 12) & 0xFFFFF
        if hi != 0:
            self.utype(hi, rd, 0x37)
            if lo != 0: self.itype(lo, rd, 0, rd, 0x13)
        else:
            self.itype(lo, 0, 0, rd, 0x13)

    def addi(self, rd, rs1, imm): self.itype(imm, rs1, 0, rd, 0x13)
    def xori(self, rd, rs1, imm): self.itype(imm, rs1, 4, rd, 0x13)
    def ori(self, rd, rs1, imm):  self.itype(imm, rs1, 6, rd, 0x13)
    def andi(self, rd, rs1, imm): self.itype(imm, rs1, 7, rd, 0x13)
    def slli(self, rd, rs1, sh):  self.itype(sh & 31, rs1, 1, rd, 0x13)
    def srli(self, rd, rs1, sh):  self.itype(sh & 31, rs1, 5, rd, 0x13)
    def add(self, rd, rs1, rs2):  self.rtype(0x00, rs2, rs1, 0, rd)
    def xor(self, rd, rs1, rs2):  self.rtype(0x00, rs2, rs1, 4, rd)
    def or_(self, rd, rs1, rs2):  self.rtype(0x00, rs2, rs1, 6, rd)
    def and_(self, rd, rs1, rs2): self.rtype(0x00, rs2, rs1, 7, rd)

    def lb(self, rd, off, rs1):   self.itype(off, rs1, 0, rd, 0x03)
    def lh(self, rd, off, rs1):   self.itype(off, rs1, 1, rd, 0x03)
    def lw(self, rd, off, rs1):   self.itype(off, rs1, 2, rd, 0x03)
    def lbu(self, rd, off, rs1):  self.itype(off, rs1, 4, rd, 0x03)
    def lhu(self, rd, off, rs1):  self.itype(off, rs1, 5, rd, 0x03)
    def sb(self, rs2, off, rs1):  self.stype(off, rs2, rs1, 0)
    def sh(self, rs2, off, rs1):  self.stype(off, rs2, rs1, 1)
    def sw(self, rs2, off, rs1):  self.stype(off, rs2, rs1, 2)

    def mul(self, rd, rs1, rs2):    self.rtype(0x01, rs2, rs1, 0, rd)
    def mulh(self, rd, rs1, rs2):   self.rtype(0x01, rs2, rs1, 1, rd)
    def mulhu(self, rd, rs1, rs2):  self.rtype(0x01, rs2, rs1, 3, rd)
    def div(self, rd, rs1, rs2):    self.rtype(0x01, rs2, rs1, 4, rd)
    def divu(self, rd, rs1, rs2):   self.rtype(0x01, rs2, rs1, 5, rd)
    def rem(self, rd, rs1, rs2):    self.rtype(0x01, rs2, rs1, 6, rd)
    def remu(self, rd, rs1, rs2):   self.rtype(0x01, rs2, rs1, 7, rd)
    def clmul(self, rd, rs1, rs2):  self.rtype(0x05, rs2, rs1, 1, rd)
    def clmulh(self, rd, rs1, rs2): self.rtype(0x05, rs2, rs1, 3, rd)

    def sh1add(self, rd, rs1, rs2): self.rtype(0x10, rs2, rs1, 2, rd)
    def sh2add(self, rd, rs1, rs2): self.rtype(0x10, rs2, rs1, 4, rd)
    def sh3add(self, rd, rs1, rs2): self.rtype(0x10, rs2, rs1, 6, rd)
    def clz(self, rd, rs1):         self.itype(0x600, rs1, 1, rd, 0x13)
    def ctz(self, rd, rs1):         self.itype(0x601, rs1, 1, rd, 0x13)
    def cpop(self, rd, rs1):        self.itype(0x602, rs1, 1, rd, 0x13)
    def rev8(self, rd, rs1):        self.itype(0x698, rs1, 5, rd, 0x13)
    def rol(self, rd, rs1, rs2):    self.rtype(0x30, rs2, rs1, 1, rd)
    def ror(self, rd, rs1, rs2):    self.rtype(0x30, rs2, rs1, 5, rd)
    def maxu(self, rd, rs1, rs2):   self.rtype(0x05, rs2, rs1, 7, rd)
    def minu(self, rd, rs1, rs2):   self.rtype(0x05, rs2, rs1, 5, rd)
    def bseti(self, rd, rs1, sh):   self.itype(0x280 | (sh & 31), rs1, 1, rd, 0x13)
    def bclri(self, rd, rs1, sh):   self.itype(0x480 | (sh & 31), rs1, 1, rd, 0x13)
    def binvi(self, rd, rs1, sh):   self.itype(0x680 | (sh & 31), rs1, 1, rd, 0x13)
    def bexti(self, rd, rs1, sh):   self.itype(0x480 | (sh & 31), rs1, 5, rd, 0x13)
    def pack(self, rd, rs1, rs2):   self.rtype(0x04, rs2, rs1, 4, rd)
    def brev8(self, rd, rs1):       self.itype(0x687, rs1, 5, rd, 0x13)
    def czero_eqz(self, rd, rs1, rs2): self.rtype(0x07, rs2, rs1, 5, rd)
    def czero_nez(self, rd, rs1, rs2): self.rtype(0x07, rs2, rs1, 7, rd)

    def fence_i(self):              self.emit(0x0000100F)
    def wfi(self):                  self.emit(0x10500073)
    def illegal_halt(self):         self.emit(0x00000000)
    def csrrs(self, rd, csr, rs1):  self.itype(csr, rs1, 2, rd, 0x73)

    def stage(self, code):
        self.li(14, code)
        self.add(21, 14, 0)

    def check_eq(self, reg, expected, fail_lbl="fail"):
        self.li(14, expected)
        self.bne(reg, 14, fail_lbl)

    def link(self):
        for idx, kind, info, lbl in self.fixups:
            off = self.labels[lbl] - idx * 4
            if kind == "J":
                rd = info; imm = off & 0x1FFFFF
                w = (((imm >> 20) & 1) << 31) | (((imm >> 1) & 0x3FF) << 21) | \
                    (((imm >> 11) & 1) << 20) | (((imm >> 12) & 0xFF) << 12) | \
                    ((rd & 31) << 7) | 0x6F
                self.words[idx] = w
            elif kind == "B":
                f3, rs1, rs2 = info; imm = off & 0x1FFF
                w = (((imm >> 12) & 1) << 31) | (((imm >> 5) & 0x3F) << 25) | \
                    ((rs2 & 31) << 20) | ((rs1 & 31) << 15) | ((f3 & 7) << 12) | \
                    (((imm >> 1) & 0xF) << 8) | (((imm >> 11) & 1) << 7) | 0x63
                self.words[idx] = w

    def to_byte_hex(self, total_bytes=4096):
        self.link()
        out = []
        for w in self.words:
            for s in (0, 8, 16, 24):
                out.append(f"{(w >> s) & 0xFF:02x}")
        while len(out) < total_bytes:
            out.append("00")
        return "\n".join(out) + "\n"


def compute_stage3_golden_crc() -> int:
    def u32(x): return x & 0xFFFFFFFF
    def s32(x):
        x &= 0xFFFFFFFF
        return x - 0x100000000 if x >= 0x80000000 else x

    acc = 0x12345678
    a_val = 0xA55A3CC3
    b_val = 0x13579BDF

    acc = u32(acc ^ u32(a_val * b_val))
    acc = u32(acc ^ u32((a_val * b_val) >> 32))
    acc = u32(acc ^ u32((s32(a_val) * s32(b_val)) >> 32))
    acc = u32(acc ^ u32(a_val // 0x12345))
    acc = u32(acc ^ u32(a_val % 0x12345))
    acc = u32(acc ^ u32(-14285))
    acc = u32(acc ^ u32(-5))

    acc = u32(acc ^ u32((b_val << 1) + a_val))
    acc = u32(acc ^ u32((b_val << 2) + a_val))
    acc = u32(acc ^ u32((b_val << 3) + a_val))

    clz_v = 0 if (a_val & 0x80000000) else (32 - a_val.bit_length())
    ctz_v = (b_val & -b_val).bit_length() - 1
    cpop_v = bin(a_val).count("1")
    rev8_v = ((a_val & 0xFF) << 24) | ((a_val & 0xFF00) << 8) | ((a_val >> 8) & 0xFF00) | ((a_val >> 24) & 0xFF)
    rol_v = u32((a_val << 7) | (a_val >> 25))
    ror_v = u32((b_val >> 11) | (b_val << 21))
    acc = u32(acc ^ clz_v ^ (ctz_v << 8) ^ (cpop_v << 16) ^ rev8_v ^ rol_v ^ ror_v)
    acc = u32(acc ^ max(a_val, b_val) ^ min(a_val, b_val))

    acc = u32(acc ^ u32(a_val | (1 << 12)))
    acc = u32(acc ^ u32(a_val & ~(1 << 31)))
    acc = u32(acc ^ u32(b_val ^ (1 << 5)))
    acc = u32(acc ^ ((a_val >> 15) & 1))

    pack_v = (a_val & 0xFFFF) | ((b_val & 0xFFFF) << 16)
    brev8_v = 0
    for byte_i in range(4):
        bv = (a_val >> (8 * byte_i)) & 0xFF
        rb = int(f"{bv:08b}"[::-1], 2)
        brev8_v |= (rb << (8 * byte_i))
    acc = u32(acc ^ pack_v ^ brev8_v)
    acc = u32(acc ^ rv_clmul(a_val, b_val) ^ rv_clmulh(a_val, b_val))
    acc = u32(acc ^ 0 ^ a_val ^ 0 ^ b_val)
    return acc


def build_stage0_safeboot_rom() -> MiniQuartzAsm:
    a = MiniQuartzAsm()
    a.li(1, 0xFF); a.add(24, 1, 0); a.add(25, 1, 0)
    for code in (0x55, 0xAA, 0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80, 0x8E):
        a.stage(code)
    a.illegal_halt()
    return a


def build_bringup_self_test_rom() -> MiniQuartzAsm:
    golden_crc = compute_stage3_golden_crc()
    a = MiniQuartzAsm()
    a.jal(0, "start")

    a.label("fail")
    a.stage(0xEE)
    a.illegal_halt()

    # Stage 0 (0x01): Power / Reset / CSR / Boot-Strap / uartRxSel=3 Sanity
    a.label("start")
    a.li(15, MMIO_BASE)
    a.li(13, DTCM_BASE)
    a.li(1, 0xFF); a.add(24, 1, 0); a.add(25, 1, 0)
    a.stage(0x01)

    a.csrrs(2, 0xF13, 0); a.check_eq(2, 0x54563048)
    a.csrrs(2, 0x301, 0); a.check_eq(2, 0x40001014)
    a.lw(2, OFF_QSPI_CACHE_CFG, 15); a.check_eq(2, 0x0002)
    a.lw(2, OFF_IO_CFG, 15)
    # Check bootPort == 00 in IO_CFG[20:19] AND hardware default uartRxSel == 3 in IO_CFG[5:3]!
    a.srli(3, 2, 19); a.andi(3, 3, 3); a.check_eq(3, 0)
    a.srli(3, 2, 3);  a.andi(3, 3, 7); a.check_eq(3, 3)

    # Stage 1 (0x10): UART Loopback & Baud Divider Sweep
    a.stage(0x10)
    a.li(1, 0x0001); a.sw(1, OFF_QSPI_CACHE_CFG, 15)  # Quad 0xEB (/2)

    for div_idx, (bdiv, test_byte) in enumerate([(4, 0x55), (16, 0xAA), (49, 0x3C)]):
        a.li(1, 0x1000 | bdiv); a.sw(1, OFF_UART_CTRL, 15)
        a.li(2, test_byte); a.sw(2, OFF_UART_DATA, 15)
        lbl = f"s1_wait_{div_idx}"
        a.label(lbl)
        a.lw(3, OFF_UART_CTRL, 15)
        a.andi(4, 3, 0x100)
        a.beq(4, 0, lbl)
        a.lw(5, OFF_UART_DATA, 15); a.andi(5, 5, 0xFF); a.check_eq(5, test_byte)

    a.li(1, 0x0004); a.sw(1, OFF_UART_CTRL, 15)

    # Stage 2 (0x20): u_sram 512B March-C + A_BM[0..31] Byte-Mask Stress
    a.stage(0x20)
    a.li(3, 512); a.li(2, 0)
    a.label("s2_w0")
    a.add(5, 13, 2); a.sw(0, 0, 5)
    a.addi(2, 2, 4); a.blt(2, 3, "s2_w0")

    a.li(2, 0); a.li(4, 0xA55A3CC3)
    a.label("s2_r0w1")
    a.add(5, 13, 2); a.lw(6, 0, 5); a.bne(6, 0, "fail")
    a.xor(7, 4, 2); a.sw(7, 0, 5)
    a.addi(2, 2, 4); a.blt(2, 3, "s2_r0w1")

    a.li(2, 508); a.li(8, 0x5A); a.li(9, 0x00FFFFFF); a.li(10, 0x5A000000)
    a.label("s2_r1_sb3")
    a.add(5, 13, 2); a.lw(6, 0, 5); a.xor(7, 4, 2); a.bne(6, 7, "fail")
    a.sb(8, 3, 5); a.sb(8, 0, 5)
    a.lw(6, 0, 5)
    a.and_(7, 7, 9); a.or_(7, 7, 10)
    a.li(11, 0xFFFFFF00); a.and_(7, 7, 11); a.ori(7, 7, 0x5A)
    a.bne(6, 7, "fail")
    a.addi(2, 2, -4); a.bge(2, 0, "s2_r1_sb3")

    a.li(4, 0xDEADCAFE); a.sw(4, 0, 13)
    a.li(5, 0x8001); a.sh(5, 2, 13)
    a.li(6, 0x1234); a.sh(6, 0, 13)
    a.lw(7, 0, 13); a.check_eq(7, 0x80011234)
    a.lb(7, 3, 13);  a.check_eq(7, 0xFFFFFF80)
    a.lbu(7, 3, 13); a.check_eq(7, 0x00000080)
    a.lh(7, 2, 13);  a.check_eq(7, 0xFFFF8001)
    a.lhu(7, 2, 13); a.check_eq(7, 0x00008001)

    # Stage 3 (0x30): 685-Latch dlhrq_1 + FastMulDiv8Slim + Bitmanip/Zicond Golden CRC
    a.stage(0x30)
    for r in range(1, 14):
        a.li(r, 0x55555555 if (r & 1) else 0xAAAAAAAA)
    for r in range(1, 14):
        a.xori(r, r, -1)
    for r in range(1, 14):
        a.check_eq(r, 0xAAAAAAAA if (r & 1) else 0x55555555)

    a.li(1, 0x12345678); a.li(2, 0xA55A3CC3); a.li(3, 0x13579BDF)
    a.mul(4, 2, 3);    a.xor(1, 1, 4)
    a.mulhu(4, 2, 3);  a.xor(1, 1, 4)
    a.mulh(4, 2, 3);   a.xor(1, 1, 4)
    a.li(5, 0x12345)
    a.divu(4, 2, 5);   a.xor(1, 1, 4)
    a.remu(4, 2, 5);   a.xor(1, 1, 4)
    a.li(6, -100000);  a.li(7, 7)
    a.div(4, 6, 7);    a.xor(1, 1, 4)
    a.rem(4, 6, 7);    a.xor(1, 1, 4)
    a.sh1add(4, 3, 2); a.xor(1, 1, 4)
    a.sh2add(4, 3, 2); a.xor(1, 1, 4)
    a.sh3add(4, 3, 2); a.xor(1, 1, 4)
    a.clz(4, 2);       a.xor(1, 1, 4)
    a.ctz(4, 3);       a.slli(4, 4, 8);  a.xor(1, 1, 4)
    a.cpop(4, 2);      a.slli(4, 4, 16); a.xor(1, 1, 4)
    a.rev8(4, 2);      a.xor(1, 1, 4)
    a.li(8, 7);  a.rol(4, 2, 8); a.xor(1, 1, 4)
    a.li(8, 11); a.ror(4, 3, 8); a.xor(1, 1, 4)
    a.maxu(4, 2, 3);   a.xor(1, 1, 4)
    a.minu(4, 2, 3);   a.xor(1, 1, 4)
    a.bseti(4, 2, 12); a.xor(1, 1, 4)
    a.bclri(4, 2, 31); a.xor(1, 1, 4)
    a.binvi(4, 3, 5);  a.xor(1, 1, 4)
    a.bexti(4, 2, 15); a.xor(1, 1, 4)
    a.pack(4, 2, 3);   a.xor(1, 1, 4)
    a.brev8(4, 2);     a.xor(1, 1, 4)
    a.clmul(4, 2, 3);  a.xor(1, 1, 4)
    a.clmulh(4, 2, 3); a.xor(1, 1, 4)
    a.czero_eqz(4, 2, 0); a.xor(1, 1, 4)
    a.czero_eqz(4, 2, 3); a.xor(1, 1, 4)
    a.czero_nez(4, 3, 3); a.xor(1, 1, 4)
    a.czero_nez(4, 3, 0); a.xor(1, 1, 4)
    a.check_eq(1, golden_crc)

    # Stage 4 (0x40): Early-Restart Quad 0xEB + FENCE.I + MixedSig + WFE + WDT Pet
    a.stage(0x40)
    a.li(10, 0)
    a.jal(1, "s4_ic_a"); a.jal(1, "s4_ic_b"); a.check_eq(10, 0x33)
    a.fence_i()
    a.jal(1, "s4_ic_a"); a.jal(1, "s4_ic_b"); a.check_eq(10, 0x66)

    a.li(1, 0x00A5); a.sw(1, OFF_DAC_CFG, 15); a.sw(0, OFF_DAC_CFG, 15)

    a.li(2, 0xCAFEBABE); a.li(3, 0xDEADBEEF)
    a.lw(4, OFF_CYCLE_CNT, 15); a.addi(4, 4, 100); a.sw(4, OFF_WFE_TARGET, 15)
    a.li(5, 0x0000000B); a.sw(5, OFF_WFE_CFG, 15)
    a.wfi()
    a.check_eq(2, 0xCAFEBABE); a.check_eq(3, 0xDEADBEEF)

    # WDT valid pet (note: winHi=0x00 is also warm-reset safe on Patch 09!)
    a.li(1, (4 << 16) | (0 << 8) | 1); a.sw(1, OFF_WDT_CFG, 15)
    a.li(1, (1 << 24) | (4 << 16) | 1); a.sw(1, OFF_WDT_CFG, 15)
    a.sw(0, OFF_WDT_CFG, 15)

    a.stage(0x8E)
    a.illegal_halt()

    a.pad_to(0x600)
    a.label("s4_ic_a")
    a.addi(10, 10, 0x11); a.jalr(0, 1, 0)

    a.pad_to(0x680)
    a.label("s4_ic_b")
    a.addi(10, 10, 0x22); a.jalr(0, 1, 0)
    return a


def write_rom(name: str, asm: MiniQuartzAsm, out_dir: Path, size_bytes: int = 4096):
    hex_str = asm.to_byte_hex(size_bytes)
    (out_dir / f"{name}.hex").write_text(hex_str)
    raw = bytes(int(tok, 16) for tok in hex_str.split())
    (out_dir / f"{name}.bin").write_bytes(raw)
    print(f"[BRINGUP-ROM] {name}: {len(asm.words)*4}B -> {out_dir}/{name}.{{hex,bin}}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out-dir", default=str(Path(__file__).resolve().parent))
    args = ap.parse_args()
    out_dir = Path(args.out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    golden = compute_stage3_golden_crc()
    write_rom("bringup_stage0_safeboot", build_stage0_safeboot_rom(), out_dir)
    write_rom("bringup_self_test", build_bringup_self_test_rom(), out_dir)
    (out_dir / "bringup_vectors.json").write_text(json.dumps({
        "target": "tt_um_tv0bio_harvard (Patch 09 split685 + uartRxSel=3)",
        "stage3_golden_crc32": f"0x{golden:08X}",
        "default_uart_rx_pin": "ui_in[3] (IO_CFG[5:3] == 3)",
        "stage_codes": {
            "0x01": "Stage 0: CSRs, bootPort=00, and hardware default uartRxSel=3 check",
            "0x10": "Stage 1: Quad 0xEB + UART loopback & baud-divider sweep",
            "0x20": "Stage 2: u_sram 512B March-C + A_BM[0..31] byte-mask stress",
            "0x30": "Stage 3: 685-latch dlhrq_1 + FastMulDiv8Slim + Bitmanip/Zicond CRC",
            "0x40": "Stage 4: Early-Restart Quad 0xEB + FENCE.I + MixedSig + WFE + WDT pet",
            "0x8E": "ALL BRING-UP SELF-TEST STAGES PASSED",
            "0xEE": "FAILURE (halt)",
        },
    }, indent=2) + "\n")


if __name__ == "__main__":
    main()
