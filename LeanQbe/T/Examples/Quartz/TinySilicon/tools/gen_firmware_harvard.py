#!/usr/bin/env python3
"""
Upgraded Firmware Assembler & Full-Risk Verification Suite Generator for Lean-Verified Quartz
TV0Bio-Harvard (`SocHarvard.lean` / `tt_um_tv0bio_harvard` v2, post-5-review fixes).

Exact Hardware Map (verified directly against SocHarvard.lean / PeriphsHarvard.lean / WfePatAon.lean):
  - Flash XIP      : 0x0000_0000 .. 0x001F_FFFF (4x128B I-Cache in u_sram[0..127]; Flash .rodata data reads uncached!)
  - D-TCM          : 0x2000_0000 .. 0x2000_01FF (512B in u_sram[128..255], [31:9] == 0x100000)
  - PSRAM          : 0x0040_0000 .. 0x005F_FFFF ([31:21] == 2)
  - MMIO           : 0x0080_0000 .. 0x0080_003F ([31:8] == 0x008000, word off = [5:2]):
      +0x00 (0) UART_DATA      W: txData[7:0] | R: {20'b0, txReady[11], ovf[10], cnt[9], valid[8], rxData[7:0]} (pops!)
      +0x04 (1) UART_CTRL      W: {clrOvf[13], loopback[12], baudDiv[11:0]} | R: non-destructive uartStatWord!
      +0x08 (2) CYCLE_CNT      R: cycleCnt[31:0]
      +0x10 (4) WFE_CFG        W: {dlPer[31:12], pinMask[11:4], clrCause[3], dlWait[2], tmrEn[1], sleep[0]}
                               R: {25'b0, dlMissed[6], 1'b0, wakeCause[4:1], sleeping[0]}
      +0x14 (5) WFE_TARGET     W: wakeTarget[23:0]
      +0x20 (8) QSPI_CACHE_CFG W/R: {icFrz[8], icMode[7:6], rawCpha[5], rawCpol[4], rawCs2[3], rawEn[2], slowDiv[1], quadEn[0]}
      +0x24 (9) IO_CFG         W/R: {bootPort[20:19](RO), ioLock[18], bioInSrc[17], uioBioEn[16:9], faultSel[8:6], uartRxSel[5:3], 1'b0, uoFunc[1:0]}
      +0x28 (10) RAW_SPI       W: rawSpiTx[31:0] | R: qspiRdata[31:0]
      +0x2C (11) WDT_CFG       W: {wdtPet[24], winHi[23:16], winLo[15:8], ..., wdtLock[1], wdtEn[0]}

  - CSRs (`PeriphsHarvard.lean`):
      0x300 mstatus  (bit 3=MIE, bit 7=MPIE)
      0x301 misa     (RO: 0x40001014 = RV32EC + M)
      0x304 mie      (bits [3:0]: 0=Timer, 1=UartRx, 2=Fault, 3=Sdtrig)
      0x305 mtvec    ([20:6]=64B base, [0]=vectored)
      0x341 mepc     ([23:1])
      0x342 mcause   ([2:0])
      0x344 mip      (RO: [3:0] masked pending)
      0x7A1 tdata1   ([4]=dbgEn)
      0x7C0 bringup  (W1C, survives WDT warm reset!: [1]=safeguardTripped, [0]=wdtFired)
      0xB00 mcycle / 0xC00 cycle (RO: cycleCnt)
      0xF11/0xF12/0xF14 mvendorid/marchid/mhartid (RO: 0)
      0xF13 mimpid   (RO: 0x54563048 "TV0H")
"""
import argparse
from pathlib import Path

MMIO_BASE  = 0x00800000
PSRAM_BASE = 0x00400000
DTCM_BASE  = 0x20000000

OFF_UART_DATA      = 0x00
OFF_UART_CTRL      = 0x04
OFF_CYCLE_CNT      = 0x08
OFF_WFE_CFG        = 0x10
OFF_WFE_TARGET     = 0x14
OFF_QSPI_CACHE_CFG = 0x20
OFF_IO_CFG         = 0x24
OFF_RAW_SPI        = 0x28
OFF_WDT_CFG        = 0x2C


def rv_clmul(a, b):
    a &= 0xFFFFFFFF; b &= 0xFFFFFFFF; r = 0
    for i in range(32):
        if (b >> i) & 1: r ^= (a << i)
    return r & 0xFFFFFFFF

def rv_clmulh(a, b):
    a &= 0xFFFFFFFF; b &= 0xFFFFFFFF; r = 0
    for i in range(1, 32):
        if (b >> i) & 1: r ^= (a >> (32 - i))
    return r & 0xFFFFFFFF

def s32(x):
    x &= 0xFFFFFFFF
    return x - 0x100000000 if (x & 0x80000000) else x

def rv_mulh(a, b):   return ((s32(a) * s32(b)) >> 32) & 0xFFFFFFFF
def rv_mulhsu(a, b): return ((s32(a) * (b & 0xFFFFFFFF)) >> 32) & 0xFFFFFFFF
def rv_mulhu(a, b):  return (((a & 0xFFFFFFFF) * (b & 0xFFFFFFFF)) >> 32) & 0xFFFFFFFF

def rv_div(a, b):
    sa, sb = s32(a), s32(b)
    if sb == 0: return 0xFFFFFFFF
    if sa == -0x80000000 and sb == -1: return 0x80000000
    return int(sa / sb) & 0xFFFFFFFF

def rv_rem(a, b):
    sa, sb = s32(a), s32(b)
    if sb == 0: return a & 0xFFFFFFFF
    if sa == -0x80000000 and sb == -1: return 0
    return (sa - int(sa / sb) * sb) & 0xFFFFFFFF

def rv_divu(a, b):
    a &= 0xFFFFFFFF; b &= 0xFFFFFFFF
    return 0xFFFFFFFF if b == 0 else (a // b) & 0xFFFFFFFF

def rv_remu(a, b):
    a &= 0xFFFFFFFF; b &= 0xFFFFFFFF
    return a if b == 0 else (a % b) & 0xFFFFFFFF


# --- Compressed Zcb & RV32C encoders ---
def c_nop(): return 0x0001
def c_lbu(rd, rs1, uimm):
    return (0b100000 << 10) | (((rs1 - 8) & 7) << 7) | ((uimm & 1) << 6) | (((uimm >> 1) & 1) << 5) | (((rd - 8) & 7) << 2) | 0b00
def c_lhu(rd, rs1, uimm2):
    return (0b100001 << 10) | (((rs1 - 8) & 7) << 7) | (0 << 6) | (((uimm2 >> 1) & 1) << 5) | (((rd - 8) & 7) << 2) | 0b00
def c_lh(rd, rs1, uimm2):
    return (0b100001 << 10) | (((rs1 - 8) & 7) << 7) | (1 << 6) | (((uimm2 >> 1) & 1) << 5) | (((rd - 8) & 7) << 2) | 0b00
def c_sb(rs2, rs1, uimm):
    return (0b100010 << 10) | (((rs1 - 8) & 7) << 7) | ((uimm & 1) << 6) | (((uimm >> 1) & 1) << 5) | (((rs2 - 8) & 7) << 2) | 0b00
def c_sh(rs2, rs1, uimm2):
    return (0b100011 << 10) | (((rs1 - 8) & 7) << 7) | (0 << 6) | (((uimm2 >> 1) & 1) << 5) | (((rs2 - 8) & 7) << 2) | 0b00
def c_mul(rd, rs2):
    return (0b100111 << 10) | (((rd - 8) & 7) << 7) | (0b10 << 5) | (((rs2 - 8) & 7) << 2) | 0b01
def c_zext_b(rd):
    return (0b100111 << 10) | (((rd - 8) & 7) << 7) | (0b11 << 5) | (0 << 2) | 0b01
def c_sext_b(rd):
    return (0b100111 << 10) | (((rd - 8) & 7) << 7) | (0b11 << 5) | (1 << 2) | 0b01
def c_zext_h(rd):
    return (0b100111 << 10) | (((rd - 8) & 7) << 7) | (0b11 << 5) | (2 << 2) | 0b01
def c_sext_h(rd):
    return (0b100111 << 10) | (((rd - 8) & 7) << 7) | (0b11 << 5) | (3 << 2) | 0b01
def c_not(rd):
    return (0b100111 << 10) | (((rd - 8) & 7) << 7) | (0b11 << 5) | (5 << 2) | 0b01


class QuartzAsm:
    """RV32EMC + Zcb + Zba/Zbb/Zbs/Zbkb/Zbkc + Zicond + Zifencei + BIO-Light + CSR assembler."""
    def __init__(self):
        self.words = []
        self.labels = {}
        self.fixups = []

    def pc(self): return len(self.words) * 4
    def label(self, name): self.labels[name] = self.pc()
    def align_to(self, byte_align):
        while (self.pc() % byte_align) != 0: self.nop()
    def pad_to(self, byte_addr):
        assert self.pc() <= byte_addr, f"PC 0x{self.pc():x} exceeded target 0x{byte_addr:x}"
        while self.pc() < byte_addr: self.nop()
    def emit(self, w): self.words.append(w & 0xFFFFFFFF)
    def emit_pair(self, c_lo, c_hi): self.emit(((c_hi & 0xFFFF) << 16) | (c_lo & 0xFFFF))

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

    def jal(self, rd, target_label):
        self.fixups.append((len(self.words), "J", rd, target_label)); self.emit(0)
    def jalr(self, rd, rs1, imm=0): self.itype(imm, rs1, 0, rd, 0x67)
    def btype(self, f3, rs1, rs2, target_label):
        self.fixups.append((len(self.words), "B", (f3, rs1, rs2), target_label)); self.emit(0)

    def beq(self, rs1, rs2, lbl):  self.btype(0, rs1, rs2, lbl)
    def bne(self, rs1, rs2, lbl):  self.btype(1, rs1, rs2, lbl)
    def blt(self, rs1, rs2, lbl):  self.btype(4, rs1, rs2, lbl)
    def bge(self, rs1, rs2, lbl):  self.btype(5, rs1, rs2, lbl)
    def bltu(self, rs1, rs2, lbl): self.btype(6, rs1, rs2, lbl)
    def bgeu(self, rs1, rs2, lbl): self.btype(7, rs1, rs2, lbl)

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

    # Base integer
    def addi(self, rd, rs1, imm): self.itype(imm, rs1, 0, rd, 0x13)
    def slti(self, rd, rs1, imm): self.itype(imm, rs1, 2, rd, 0x13)
    def sltiu(self, rd, rs1, imm): self.itype(imm, rs1, 3, rd, 0x13)
    def xori(self, rd, rs1, imm): self.itype(imm, rs1, 4, rd, 0x13)
    def ori(self, rd, rs1, imm):  self.itype(imm, rs1, 6, rd, 0x13)
    def andi(self, rd, rs1, imm): self.itype(imm, rs1, 7, rd, 0x13)
    def slli(self, rd, rs1, sh):  self.itype(sh & 31, rs1, 1, rd, 0x13)
    def srli(self, rd, rs1, sh):  self.itype(sh & 31, rs1, 5, rd, 0x13)
    def srai(self, rd, rs1, sh):  self.itype(0x400 | (sh & 31), rs1, 5, rd, 0x13)
    def add(self, rd, rs1, rs2):  self.rtype(0x00, rs2, rs1, 0, rd)
    def sub(self, rd, rs1, rs2):  self.rtype(0x20, rs2, rs1, 0, rd)
    def sll(self, rd, rs1, rs2):  self.rtype(0x00, rs2, rs1, 1, rd)
    def slt(self, rd, rs1, rs2):  self.rtype(0x00, rs2, rs1, 2, rd)
    def sltu(self, rd, rs1, rs2): self.rtype(0x00, rs2, rs1, 3, rd)
    def xor(self, rd, rs1, rs2):  self.rtype(0x00, rs2, rs1, 4, rd)
    def srl(self, rd, rs1, rs2):  self.rtype(0x00, rs2, rs1, 5, rd)
    def sra(self, rd, rs1, rs2):  self.rtype(0x20, rs2, rs1, 5, rd)
    def or_(self, rd, rs1, rs2):  self.rtype(0x00, rs2, rs1, 6, rd)
    def and_(self, rd, rs1, rs2): self.rtype(0x00, rs2, rs1, 7, rd)
    def nop(self):                self.addi(0, 0, 0)

    # Load/Store
    def lb(self, rd, off, rs1):   self.itype(off, rs1, 0, rd, 0x03)
    def lh(self, rd, off, rs1):   self.itype(off, rs1, 1, rd, 0x03)
    def lw(self, rd, off, rs1):   self.itype(off, rs1, 2, rd, 0x03)
    def lbu(self, rd, off, rs1):  self.itype(off, rs1, 4, rd, 0x03)
    def lhu(self, rd, off, rs1):  self.itype(off, rs1, 5, rd, 0x03)
    def sb(self, rs2, off, rs1):  self.stype(off, rs2, rs1, 0)
    def sh(self, rs2, off, rs1):  self.stype(off, rs2, rs1, 1)
    def sw(self, rs2, off, rs1):  self.stype(off, rs2, rs1, 2)

    # RV32M + Zbkc
    def mul(self, rd, rs1, rs2):    self.rtype(0x01, rs2, rs1, 0, rd)
    def mulh(self, rd, rs1, rs2):   self.rtype(0x01, rs2, rs1, 1, rd)
    def mulhsu(self, rd, rs1, rs2): self.rtype(0x01, rs2, rs1, 2, rd)
    def mulhu(self, rd, rs1, rs2):  self.rtype(0x01, rs2, rs1, 3, rd)
    def div(self, rd, rs1, rs2):    self.rtype(0x01, rs2, rs1, 4, rd)
    def divu(self, rd, rs1, rs2):   self.rtype(0x01, rs2, rs1, 5, rd)
    def rem(self, rd, rs1, rs2):    self.rtype(0x01, rs2, rs1, 6, rd)
    def remu(self, rd, rs1, rs2):   self.rtype(0x01, rs2, rs1, 7, rd)
    def clmul(self, rd, rs1, rs2):  self.rtype(0x05, rs2, rs1, 1, rd)
    def clmulh(self, rd, rs1, rs2): self.rtype(0x05, rs2, rs1, 3, rd)

    # Zba
    def sh1add(self, rd, rs1, rs2): self.rtype(0x10, rs2, rs1, 2, rd)
    def sh2add(self, rd, rs1, rs2): self.rtype(0x10, rs2, rs1, 4, rd)
    def sh3add(self, rd, rs1, rs2): self.rtype(0x10, rs2, rs1, 6, rd)

    # Zbb
    def andn(self, rd, rs1, rs2):   self.rtype(0x20, rs2, rs1, 7, rd)
    def orn(self, rd, rs1, rs2):    self.rtype(0x20, rs2, rs1, 6, rd)
    def xnor(self, rd, rs1, rs2):   self.rtype(0x20, rs2, rs1, 4, rd)
    def clz(self, rd, rs1):         self.itype(0x600, rs1, 1, rd, 0x13)
    def ctz(self, rd, rs1):         self.itype(0x601, rs1, 1, rd, 0x13)
    def cpop(self, rd, rs1):        self.itype(0x602, rs1, 1, rd, 0x13)
    def sext_b(self, rd, rs1):      self.itype(0x604, rs1, 1, rd, 0x13)
    def sext_h(self, rd, rs1):      self.itype(0x605, rs1, 1, rd, 0x13)
    def zext_h(self, rd, rs1):      self.rtype(0x04, 0, rs1, 4, rd)
    def min_(self, rd, rs1, rs2):   self.rtype(0x05, rs2, rs1, 4, rd)
    def minu(self, rd, rs1, rs2):   self.rtype(0x05, rs2, rs1, 5, rd)
    def max_(self, rd, rs1, rs2):   self.rtype(0x05, rs2, rs1, 6, rd)
    def maxu(self, rd, rs1, rs2):   self.rtype(0x05, rs2, rs1, 7, rd)
    def rol(self, rd, rs1, rs2):    self.rtype(0x30, rs2, rs1, 1, rd)
    def ror(self, rd, rs1, rs2):    self.rtype(0x30, rs2, rs1, 5, rd)
    def rori(self, rd, rs1, sh):    self.itype(0x600 | (sh & 31), rs1, 5, rd, 0x13)
    def orc_b(self, rd, rs1):       self.itype(0x287, rs1, 5, rd, 0x13)
    def rev8(self, rd, rs1):        self.itype(0x698, rs1, 5, rd, 0x13)

    # Zbs
    def bset(self, rd, rs1, rs2):   self.rtype(0x14, rs2, rs1, 1, rd)
    def bclr(self, rd, rs1, rs2):   self.rtype(0x24, rs2, rs1, 1, rd)
    def binv(self, rd, rs1, rs2):   self.rtype(0x34, rs2, rs1, 1, rd)
    def bext(self, rd, rs1, rs2):   self.rtype(0x24, rs2, rs1, 5, rd)
    def bseti(self, rd, rs1, sh):   self.itype(0x280 | (sh & 31), rs1, 1, rd, 0x13)
    def bclri(self, rd, rs1, sh):   self.itype(0x480 | (sh & 31), rs1, 1, rd, 0x13)
    def binvi(self, rd, rs1, sh):   self.itype(0x680 | (sh & 31), rs1, 1, rd, 0x13)
    def bexti(self, rd, rs1, sh):   self.itype(0x480 | (sh & 31), rs1, 5, rd, 0x13)

    # Zbkb
    def brev8(self, rd, rs1):       self.itype(0x687, rs1, 5, rd, 0x13)
    def zip_(self, rd, rs1):        self.itype(0x08F, rs1, 1, rd, 0x13)
    def unzip(self, rd, rs1):       self.itype(0x08F, rs1, 5, rd, 0x13)
    def pack(self, rd, rs1, rs2):   self.rtype(0x04, rs2, rs1, 4, rd)
    def packh(self, rd, rs1, rs2):  self.rtype(0x04, rs2, rs1, 7, rd)

    # Zicond
    def czero_eqz(self, rd, rs1, rs2): self.rtype(0x07, rs2, rs1, 5, rd)
    def czero_nez(self, rd, rs1, rs2): self.rtype(0x07, rs2, rs1, 7, rd)

    # System / Fence / CSR
    def fence(self):                  self.emit(0x0000000F)
    def fence_i(self):                self.emit(0x0000100F)
    def mret(self):                   self.emit(0x30200073)
    def ebreak(self):                 self.emit(0x00100073)
    def wfi(self):                    self.emit(0x10500073)
    def illegal_halt(self):           self.emit(0x00000000)
    def csrrw(self, rd, csr, rs1):    self.itype(csr, rs1, 1, rd, 0x73)
    def csrrs(self, rd, csr, rs1):    self.itype(csr, rs1, 2, rd, 0x73)
    def csrrc(self, rd, csr, rs1):    self.itype(csr, rs1, 3, rd, 0x73)
    def csrrwi(self, rd, csr, uimm):  self.itype(csr, uimm, 5, rd, 0x73)
    def csrrsi(self, rd, csr, uimm):  self.itype(csr, uimm, 6, rd, 0x73)
    def csrrci(self, rd, csr, uimm):  self.itype(csr, uimm, 7, rd, 0x73)

    def stage(self, code):
        self.li(14, code)
        self.add(21, 14, 0)

    def check_eq(self, reg, expected, fail_lbl="fail"):
        self.li(14, expected)
        self.bne(reg, 14, fail_lbl)

    def link(self):
        for idx, kind, info, lbl in self.fixups:
            if lbl not in self.labels:
                raise KeyError(f"Undefined label: {lbl}")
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

    def to_byte_hex(self, total_bytes=8192):
        self.link()
        out = []
        for w in self.words:
            for s in (0, 8, 16, 24):
                out.append(f"{(w >> s) & 0xFF:02x}")
        while len(out) < total_bytes:
            out.append("00")
        return "\n".join(out) + "\n"


def build_full_soc_rom():
    """
    Comprehensive full-SoC + post-5-review regression firmware (`quartz_full_soc.hex`):
      - Checks CSR 0x7C0[0] (wdtFired) at entry:
        * Cold boot (wdtFired==0): executes Stages 1..11, ending with WDT timeout warm-reset!
        * WDT warm-reset recovery (wdtFired==1): verifies bootPort==00, wdtLock==1 (dbgEn killed!),
          ioLock==1, QSPI slowDiv==1 restored, clears wdtFired via W1C, outputs 0x8E (ALL PASS) + HALT!
      - Stage 0x01: Boot on slowDiv=1 (/4 SCK), verify QSPI_CACHE_CFG==0x02 & bootPort==00, BIO-Light,
                    switch to 0xEB Quad (/2 SCK)
      - Stage 0x02: All 11 Zcb compressed ops + RV32C
      - Stage 0x03: Zba(3)+Zbb(18)+Zbs(8)+Zbkb(5)+Zicond(2)+Zbkc(2)+RV32M(8)+FENCE.I
      - Stage 0x04: Flash .rodata data reads (lw/lh/lhu/lb/lbu @ 0x1000) + *NULL/unmapped safety +
                    PSRAM SW/LW + PSRAM SB (+0..+3) & SH (+0,+2) sub-word stores!
      - Stage 0x05: CSRs (misa=0x40001014, mvendorid/marchid/mhartid=0, mimpid="TV0H", mcycle/cycle)
                    + EBREAK with dbgEn=1 AND mie[3]=0 + Vectored Timer IRQ + MRET!
      - Stage 0x06: UART non-destructive UART_CTRL txReady poll + loopback + real external RX byte +
                    rxOverrun latch & clrOverrun!
      - Stage 0x08: WFI lost-wake-up test (timer expires before WFI -> no hang!) +
                    `sw psram; wfi` quiescence + recurring deadlinewait + pin-edge wake!
      - Stage 0x09: Raw SPI Modes 0-3 on CS2# + Mode 0 on CS1# + MISO readback check!
      - Stage 0x0A: ioLock freeze on ALL 6 fields + SafeGuard fault latch + W1C clear!
      - Stage 0x0B: WDT valid-pet inside window + WDT lock T3 kill-switch + WDT timeout warm-reset!
    """
    a = QuartzAsm()
    a.jal(0, "start")

    # 64B-aligned vectored trap table at 0x0040
    a.pad_to(0x40)
    a.label("vec_table")
    a.jal(0, "isr_timer")    # cause 0 (+0x00)
    a.jal(0, "isr_uart")     # cause 1 (+0x04)
    a.jal(0, "fail")         # cause 2 (+0x08, unused)
    a.jal(0, "isr_fault")    # cause 3 (+0x0C)
    a.jal(0, "isr_sdtrig")   # cause 4 (+0x10)

    a.label("isr_timer")
    a.csrrs(10, 0x342, 0); a.check_eq(10, 0)
    a.li(11, 1 << 3); a.sw(11, OFF_WFE_CFG, 15)     # clearCause
    a.lw(10, 0, 13); a.addi(10, 10, 1); a.sw(10, 0, 13)
    a.mret()

    a.label("isr_uart")
    a.csrrs(10, 0x342, 0); a.check_eq(10, 1)
    a.lw(11, OFF_UART_DATA, 15); a.sw(11, 20, 13)
    a.lw(10, 4, 13); a.addi(10, 10, 1); a.sw(10, 4, 13)
    a.mret()

    a.label("isr_fault")
    a.csrrs(10, 0x342, 0); a.check_eq(10, 3)
    a.csrrci(0, 0x304, 4)
    a.lw(10, 12, 13); a.addi(10, 10, 1); a.sw(10, 12, 13)
    a.mret()

    a.label("isr_sdtrig")
    a.csrrs(10, 0x342, 0); a.check_eq(10, 4)
    a.csrrw(0, 0x7A1, 0)
    a.lw(10, 16, 13); a.addi(10, 10, 1); a.sw(10, 16, 13)
    a.csrrs(10, 0x341, 0); a.addi(10, 10, 4); a.csrrw(0, 0x341, 10)
    a.mret()

    # =========================================================================
    # MAIN ENTRY (handles both cold boot AND WDT warm-reset recovery!)
    # =========================================================================
    a.label("start")
    a.li(15, MMIO_BASE)
    a.li(13, DTCM_BASE)
    a.li(12, PSRAM_BASE)
    a.li(1, 0xFF); a.add(24, 1, 0); a.add(25, 1, 0) # bioDir=0xFF, bioMask=0xFF

    # Verify boot-safe default QSPI_CACHE_CFG == 0x0002 (slowDiv=1, quadEn=0, icFrz=0)
    a.lw(2, OFF_QSPI_CACHE_CFG, 15)
    a.check_eq(2, 0x0002)

    # Check if we just recovered from WDT warm reset (CSR 0x7C0 bit 0 == 1)!
    a.csrrs(2, 0x7C0, 0)
    a.andi(3, 2, 1)
    a.beq(3, 0, "cold_boot_start")

    # =========================================================================
    # WDT WARM-RESET RECOVERY VERIFICATION (kept right at entry so slowDiv=1
    # recovery completes in ~12k cycles, well inside winHi=4 = 20,464 cycles!)
    # =========================================================================
    a.label("wdt_recovery_verify")
    # 1. Verify ioLock & bootPort==00 survived WDT warm reset!
    a.lw(2, OFF_IO_CFG, 15)
    a.check_eq(2, (1 << 18) | (5 << 6) | (4 << 3))
    # 2. Verify wdtLock survived WDT warm reset (dbgEn stays killed!)
    a.li(1, 0x10); a.csrrw(0, 0x7A1, 1)
    a.csrrs(2, 0x7A1, 0); a.andi(2, 2, 0x10); a.check_eq(2, 0)
    # 3. W1C clear wdtFired in CSR 0x7C0 and verify cleared!
    a.li(1, 1); a.csrrw(0, 0x7C0, 1)
    a.csrrs(2, 0x7C0, 0); a.andi(2, 2, 1); a.check_eq(2, 0)
    # ALL PASS!
    a.stage(0x8E)
    a.illegal_halt()

    a.label("cold_boot_start")

    # =========================================================================
    # STAGE 1: Boot-strap check + BIO-Light + switch to Quad 0xEB
    # =========================================================================
    # Verify bootPort == 00 in IO_CFG[20:19]
    a.lw(2, OFF_IO_CFG, 15)
    a.srli(2, 2, 19); a.andi(2, 2, 3); a.check_eq(2, 0)

    a.li(1, 0x0F); a.add(25, 1, 0)                  # bioMask = 0x0F
    a.li(1, 0xA5); a.add(21, 1, 0)                  # bioOut = 0x05
    a.add(2, 22, 0); a.check_eq(2, 0x05)
    a.li(1, 0x02); a.add(22, 1, 0)                  # masked set -> 0x07
    a.add(2, 22, 0); a.check_eq(2, 0x07)
    a.li(1, 0x0B); a.add(23, 1, 0)                  # masked AND -> 0x03
    a.add(2, 22, 0); a.check_eq(2, 0x03)
    a.li(1, 0xFF); a.add(25, 1, 0)                  # restore bioMask = 0xFF

    # Switch QSPI to Quad 0xEB (/2 SCK) & verify readback
    a.li(1, 0x0001); a.sw(1, OFF_QSPI_CACHE_CFG, 15)
    a.lw(2, OFF_QSPI_CACHE_CFG, 15); a.check_eq(2, 0x0001)
    a.stage(0x01)

    # =========================================================================
    # STAGE 2: All 11 Zcb compressed ops + RV32C
    # =========================================================================
    a.li(8, 0x1234AB85); a.li(9, 0x0000807F)
    a.emit_pair(c_sb(8, 13, 3), c_sh(9, 13, 0))
    a.emit_pair(c_sb(9, 13, 2), c_lbu(10, 13, 3))
    a.check_eq(10, 0x00000085)
    a.emit_pair(c_lhu(10, 13, 0), c_lh(11, 13, 0))
    a.check_eq(10, 0x0000807F); a.check_eq(11, 0xFFFF807F)
    a.li(8, 0x0000F123)
    a.emit_pair(c_sh(8, 13, 2), c_lh(10, 13, 2))
    a.check_eq(10, 0xFFFFF123)
    a.li(8, 0xDEADBEEF); a.li(9, 0xDEADBEEF)
    a.emit_pair(c_zext_b(8), c_sext_b(9))
    a.check_eq(8, 0x000000EF); a.check_eq(9, 0xFFFFFFEF)
    a.li(8, 0xDEAD8123); a.li(9, 0xDEAD8123)
    a.emit_pair(c_zext_h(8), c_sext_h(9))
    a.check_eq(8, 0x00008123); a.check_eq(9, 0xFFFF8123)
    a.li(8, 0xA5A55A5A); a.li(9, 7); a.li(10, 19)
    a.emit_pair(c_not(8), c_mul(9, 10))
    a.check_eq(8, 0x5A5AA5A5); a.check_eq(9, 133)
    a.stage(0x02)

    # =========================================================================
    # STAGE 3: Zba + Zbb(18) + Zbs(8) + Zbkb(5) + Zicond(2) + Zbkc(2) + RV32M(8) + FENCE.I
    # =========================================================================
    v1, v2 = 0x12345678, 0x9ABCDEF0
    a.li(1, v1); a.li(2, v2)
    a.sh1add(3, 1, 2); a.check_eq(3, ((v1 << 1) + v2) & 0xFFFFFFFF)
    a.sh2add(3, 1, 2); a.check_eq(3, ((v1 << 2) + v2) & 0xFFFFFFFF)
    a.sh3add(3, 1, 2); a.check_eq(3, ((v1 << 3) + v2) & 0xFFFFFFFF)
    a.andn(3, 1, 2);   a.check_eq(3, v1 & (~v2 & 0xFFFFFFFF))
    a.orn(3, 1, 2);    a.check_eq(3, v1 | (~v2 & 0xFFFFFFFF))
    a.xnor(3, 1, 2);   a.check_eq(3, (~(v1 ^ v2)) & 0xFFFFFFFF)
    a.clz(3, 1);       a.check_eq(3, 3)
    a.ctz(3, 1);       a.check_eq(3, 3)
    a.cpop(3, 1);      a.check_eq(3, bin(v1).count("1"))
    a.sext_b(3, 2);    a.check_eq(3, 0xFFFFFFF0)
    a.sext_h(3, 2);    a.check_eq(3, 0xFFFFDEF0)
    a.zext_h(3, 2);    a.check_eq(3, 0x0000DEF0)
    a.min_(3, 1, 2);   a.check_eq(3, v2)
    a.minu(3, 1, 2);   a.check_eq(3, v1)
    a.max_(3, 1, 2);   a.check_eq(3, v1)
    a.maxu(3, 1, 2);   a.check_eq(3, v2)
    a.li(4, 8)
    a.rol(3, 1, 4);    a.check_eq(3, 0x34567812)
    a.ror(3, 1, 4);    a.check_eq(3, 0x78123456)
    a.rori(3, 1, 12);  a.check_eq(3, 0x67812345)
    a.li(5, 0x00120080)
    a.orc_b(3, 5);     a.check_eq(3, 0x00FF00FF)
    a.rev8(3, 1);      a.check_eq(3, 0x78563412)
    a.li(4, 7)
    a.bset(3, 1, 4);   a.check_eq(3, v1 | (1 << 7))
    a.bclr(5, 3, 4);   a.check_eq(5, v1 & ~(1 << 7))
    a.binv(3, 1, 4);   a.check_eq(3, v1 ^ (1 << 7))
    a.bext(5, 3, 4);   a.check_eq(5, 1)
    a.bseti(3, 1, 31); a.check_eq(3, v1 | (1 << 31))
    a.bclri(5, 3, 31); a.check_eq(5, v1)
    a.binvi(3, 1, 28); a.check_eq(3, v1 ^ (1 << 28))
    a.bexti(5, 1, 28); a.check_eq(5, 1)
    a.brev8(3, 1);     a.check_eq(3, 0x482C6A1E)
    z = 0
    for i in range(16):
        z |= ((v1 >> i) & 1) << (2 * i)
        z |= ((v1 >> (16 + i)) & 1) << (2 * i + 1)
    a.zip_(3, 1);      a.check_eq(3, z)
    a.unzip(5, 3);     a.check_eq(5, v1)
    a.pack(3, 1, 2);   a.check_eq(3, 0xDEF05678)
    a.packh(3, 1, 2);  a.check_eq(3, 0x0000F078)
    a.czero_eqz(3, 1, 0); a.check_eq(3, 0)
    a.czero_eqz(3, 1, 2); a.check_eq(3, v1)
    a.czero_nez(3, 1, 0); a.check_eq(3, v1)
    a.czero_nez(3, 1, 2); a.check_eq(3, 0)
    a.clmul(3, 1, 2);  a.check_eq(3, rv_clmul(v1, v2))
    a.clmulh(3, 1, 2); a.check_eq(3, rv_clmulh(v1, v2))
    a.mul(3, 1, 2);    a.check_eq(3, (v1 * v2) & 0xFFFFFFFF)
    a.mulh(3, 1, 2);   a.check_eq(3, rv_mulh(v1, v2))
    a.mulhsu(3, 1, 2); a.check_eq(3, rv_mulhsu(v1, v2))
    a.mulhu(3, 1, 2);  a.check_eq(3, rv_mulhu(v1, v2))
    a.div(3, 2, 1);    a.check_eq(3, rv_div(v2, v1))
    a.divu(3, 2, 1);   a.check_eq(3, rv_divu(v2, v1))
    a.rem(3, 2, 1);    a.check_eq(3, rv_rem(v2, v1))
    a.remu(3, 2, 1);   a.check_eq(3, rv_remu(v2, v1))
    a.li(6, 0x80000000); a.li(7, 0xFFFFFFFF)
    a.div(3, 6, 7);    a.check_eq(3, 0x80000000)
    a.rem(3, 6, 7);    a.check_eq(3, 0)
    a.div(3, 1, 0);    a.check_eq(3, 0xFFFFFFFF)
    a.remu(3, 1, 0);   a.check_eq(3, v1)
    a.fence_i()
    a.stage(0x03)

    # =========================================================================
    # STAGE 4: Flash .rodata Reads + Full 32b Decode (*NULL/Unmapped) + PSRAM SW/SB/SH!
    # =========================================================================
    # 4a: Flash .rodata data reads @ 0x1000 (lw/lhu/lh/lbu/lb)
    a.li(6, 0x1000)
    a.lw(2, 0, 6);  a.check_eq(2, 0x89ABCDEF)
    a.lw(2, 4, 6);  a.check_eq(2, 0x13579BDF)
    a.lhu(2, 2, 6); a.check_eq(2, 0x000089AB)
    a.lh(2, 2, 6);  a.check_eq(2, 0xFFFF89AB)
    a.lbu(2, 1, 6); a.check_eq(2, 0x000000CD)
    a.lb(2, 0, 6);  a.check_eq(2, 0xFFFFFFEF)

    # 4b: *NULL & Unmapped address protection (must NOT corrupt D-TCM[0]!)
    a.li(2, 0x55AA33CC); a.sw(2, 0, 13)             # D-TCM[0] = sentinel
    a.li(3, 0xBAD0DEAD)
    a.sw(3, 0, 0)                                   # *NULL store -> ignored (Flash RO, not D-TCM!)
    a.li(6, 0x40000000); a.sw(3, 0, 6)              # Unmapped store -> ignored!
    a.lw(4, 0, 6); a.check_eq(4, 0)                 # Unmapped load -> returns 0!
    a.lw(4, 0, 13); a.check_eq(4, 0x55AA33CC)       # D-TCM[0] untouched!

    # 4c: PSRAM word SW/LW + posted store drain
    a.li(2, 0xCAFEBABE); a.sw(2, 0, 12)
    a.li(3, 0x13572468); a.sw(3, 4, 12)
    a.lw(4, 0, 12); a.check_eq(4, 0xCAFEBABE)
    a.lw(5, 4, 12); a.check_eq(5, 0x13572468)

    # 4d: PSRAM SB (+0,+1,+2,+3) & SH (+0,+2) sub-word store bug-fix check!
    a.li(2, 0x11223344); a.sw(2, 0x10, 12)
    a.li(3, 0xAA); a.sb(3, 0x11, 12)                # byte +1
    a.li(3, 0xBB); a.sb(3, 0x12, 12)                # byte +2
    a.li(3, 0xCC); a.sb(3, 0x13, 12)                # byte +3
    a.li(3, 0xDD); a.sb(3, 0x10, 12)                # byte +0
    a.lw(4, 0x10, 12); a.check_eq(4, 0xCCBBAADD)
    a.li(3, 0x5678); a.sh(3, 0x14, 12)              # half +0
    a.li(3, 0x1234); a.sh(3, 0x16, 12)              # half +2
    a.lw(4, 0x14, 12); a.check_eq(4, 0x12345678)
    a.stage(0x04)

    # =========================================================================
    # STAGE 5: CSRs (misa/mvendorid/marchid/mhartid/mimpid) + EBREAK (mie[3]=0!) + Timer IRQ
    # =========================================================================
    a.csrrs(2, 0x301, 0); a.check_eq(2, 0x40001014) # RV32EC + M!
    a.csrrs(2, 0xF11, 0); a.check_eq(2, 0)          # mvendorid = 0
    a.csrrs(2, 0xF12, 0); a.check_eq(2, 0)          # marchid = 0
    a.csrrs(2, 0xF14, 0); a.check_eq(2, 0)          # mhartid = 0
    a.csrrs(2, 0xF13, 0); a.check_eq(2, 0x54563048) # mimpid = "TV0H"
    a.csrrs(2, 0xB00, 0); a.csrrs(3, 0xC00, 0); a.bgeu(2, 3, "fail")

    a.sw(0, 0, 13); a.sw(0, 4, 13); a.sw(0, 12, 13); a.sw(0, 16, 13)
    a.li(1, 0x41); a.csrrw(0, 0x305, 1)             # mtvec = 0x40 | vectored
    # Test EBREAK with dbgEn=1 AND mie[3]=0 (Review #2 P1-3 fix!)
    a.li(1, 0x10); a.csrrw(0, 0x7A1, 1)             # dbgEn=1
    a.li(1, 0x07); a.csrrw(0, 0x304, 1)             # mie[3] = 0!
    a.li(1, 0x08); a.csrrw(0, 0x300, 1)             # mstatus.MIE = 1
    a.ebreak()
    a.lw(2, 16, 13); a.check_eq(2, 1)               # isr_sdtrig MUST still run!

    # Trigger Timer IRQ (+1000 cycles > 556-cyc 128B Quad I-Cache refill!)
    a.lw(2, OFF_CYCLE_CNT, 15); a.addi(2, 2, 1000)
    a.sw(2, OFF_WFE_TARGET, 15)
    a.li(1, 0x02); a.sw(1, OFF_WFE_CFG, 15)
    a.label("wait_tmr_irq")
    a.lw(2, 0, 13); a.beq(2, 0, "wait_tmr_irq")
    a.csrrw(0, 0x300, 0)
    a.stage(0x05)

    # =========================================================================
    # STAGE 6: UART Non-Destructive Status Poll + Loopback + Real External RX + Overrun!
    # =========================================================================
    a.li(1, 0x1004); a.sw(1, OFF_UART_CTRL, 15)     # baudDiv=4, loopback=1
    for b in (0x11, 0x5A):
        a.li(2, b); a.sw(2, OFF_UART_DATA, 15)
        # Non-destructive poll of UART_CTRL[11] (txReady) & [8] (rxValid)!
        a.label(f"uart_poll_{b:02x}")
        a.lw(3, OFF_UART_CTRL, 15)
        a.andi(4, 3, 0x900)                         # wait for txReady(0x800) & rxValid(0x100)
        a.li(5, 0x900)
        a.bne(4, 5, f"uart_poll_{b:02x}")
        # Verify UART_CTRL did NOT pop the byte: read UART_DATA now!
        a.lw(2, OFF_UART_DATA, 15)
        a.andi(3, 2, 0x1FF); a.check_eq(3, 0x100 | b)
        # Now rxValid MUST be 0!
        a.lw(3, OFF_UART_CTRL, 15); a.andi(3, 3, 0x100); a.check_eq(3, 0)

    # Disable loopback -> TB sends external byte 0xA5 + second byte 0x3C (triggers rxOverrun!)
    a.li(1, 0x0004); a.sw(1, OFF_UART_CTRL, 15)
    a.stage(0x06)
    a.label("wait_ext_uart_ovf")
    a.lw(3, OFF_UART_CTRL, 15)
    a.andi(4, 3, 0x400)                             # bit 10 = rxOverrun
    a.beq(4, 0, "wait_ext_uart_ovf")
    # Pop first byte (0xA5) and clear overrun via clrOvf (bit 13)
    a.lw(2, OFF_UART_DATA, 15); a.andi(3, 2, 0x1FF); a.check_eq(3, 0x1A5)
    a.li(1, 0x2004); a.sw(1, OFF_UART_CTRL, 15)     # clrOverrun=1
    a.lw(3, OFF_UART_CTRL, 15); a.andi(3, 3, 0x400); a.check_eq(3, 0)

    # =========================================================================
    # STAGE 8: WFI Lost-Wake-Up Fix + `sw psram; wfi` Quiescence + Deadline + Pin-Edge!
    # =========================================================================
    # 8a: Lost-wake-up test: arm timer +1000 cycles, spin +1200 cycles so wakeCause[0]=1 BEFORE WFI!
    a.lw(2, OFF_CYCLE_CNT, 15); a.addi(2, 2, 1000)
    a.sw(2, OFF_WFE_TARGET, 15)
    a.li(1, 0x0A); a.sw(1, OFF_WFE_CFG, 15)         # clearCause=1, wakeTimerEn=1
    a.addi(3, 2, 200)
    a.label("spin_before_wfi")
    a.lw(4, OFF_CYCLE_CNT, 15); a.bltu(4, 3, "spin_before_wfi")
    a.wfi()                                         # MUST NOT hang (wakeCause != 0 blocks sleep!)
    a.lw(2, OFF_WFE_CFG, 15); a.andi(2, 2, 2); a.check_eq(2, 2)

    # 8b: `sw psram; wfi` quiescence + recurring deadlinewait (period=800)!
    a.lw(2, OFF_CYCLE_CNT, 15); a.addi(2, 2, 1000)
    a.sw(2, OFF_WFE_TARGET, 15)
    a.li(1, (800 << 12) | 0x0A); a.sw(1, OFF_WFE_CFG, 15)
    a.li(6, 0x778899AA)
    a.sw(6, 0x20, 12)                               # Posted PSRAM write right before WFI!
    a.wfi()                                         # Must wait for QSPI ready (CS1#=1) before sleeping!
    a.lw(3, OFF_CYCLE_CNT, 15); a.bltu(3, 2, "fail")
    a.lw(7, 0x20, 12); a.check_eq(7, 0x778899AA)    # PSRAM write completed intact!

    # 8c: Clear wakeCause from tick 1, then sleep until recurring second deadline (auto-rearmed to target+800!)
    a.li(1, (800 << 12) | 0x0A); a.sw(1, OFF_WFE_CFG, 15)
    a.wfi()
    a.addi(2, 2, 800)
    a.lw(3, OFF_CYCLE_CNT, 15); a.bltu(3, 2, "fail")

    # 8d: Pin-edge wake on ui_in[2]
    a.li(1, (0x04 << 4) | 0x08); a.sw(1, OFF_WFE_CFG, 15)
    a.stage(0x08)
    a.wfi()
    a.lw(2, OFF_WFE_CFG, 15); a.andi(2, 2, 4); a.check_eq(2, 4)
    a.sw(0, OFF_WFE_CFG, 15)

    # =========================================================================
    # STAGE 9: Raw SPI Modes 0-3 on CS2# + Mode 0 on CS1# + MISO Readback!
    #   Uses a single-cache-line `raw_spi_xfer_fn` so no I-Cache refill can
    #   clobber `qspi.dataReg` between `sw RAW_SPI` and `lw RAW_SPI`!
    # =========================================================================
    for idx_spi, (cs2, mode, tx_b, exp_rx_b) in enumerate(
        [(1, 0, 0xA5, 0x5A), (1, 1, 0x3C, 0xC3), (1, 2, 0x5A, 0xA5), (1, 3, 0xC3, 0x3C), (0, 0, 0x69, 0x96)]
    ):
        cpol = (mode >> 1) & 1
        cpha = mode & 1
        cfg = (cpha << 5) | (cpol << 4) | (cs2 << 3) | (1 << 2) | 1
        a.li(6, cfg); a.li(7, tx_b)
        a.jal(1, "raw_spi_xfer_fn")
        a.andi(5, 5, 0xFF); a.check_eq(5, exp_rx_b)
    a.li(1, 0x0001); a.sw(1, OFF_QSPI_CACHE_CFG, 15)
    a.stage(0x09)

    # =========================================================================
    # STAGE 10: Complete ioLock Freeze (ALL 6 fields!) + SafeGuard Fault Latch + W1C
    # =========================================================================
    a.li(1, (1 << 18) | (5 << 6) | (4 << 3))        # ioLock=1, faultSel=5, uartRxSel=4, uoFunc=0
    a.sw(1, OFF_IO_CFG, 15)
    a.li(1, (0 << 18) | (1 << 17) | (0xFF << 9) | (2 << 6) | (1 << 3) | 3)
    a.sw(1, OFF_IO_CFG, 15)                         # Attempt to mutate ALL 6 fields -> ALL ignored!
    a.lw(2, OFF_IO_CFG, 15)
    a.check_eq(2, (1 << 18) | (5 << 6) | (4 << 3))  # Bit-exact unchanged!
    a.stage(0x0A)
    a.label("wait_sg_trip")
    a.csrrs(2, 0x7C0, 0); a.andi(2, 2, 2); a.beq(2, 0, "wait_sg_trip")
    a.lw(3, OFF_CYCLE_CNT, 15); a.addi(3, 3, 60)
    a.label("sg_rel_wait")
    a.lw(4, OFF_CYCLE_CNT, 15); a.bltu(4, 3, "sg_rel_wait")
    a.li(1, 2); a.csrrw(0, 0x7C0, 1)                # W1C safeguardTripped
    a.csrrs(2, 0x7C0, 0); a.andi(2, 2, 2); a.check_eq(2, 0)

    # =========================================================================
    # STAGE 11: WDT Valid Pet + WDT Lock T3 Kill-Switch + WDT Warm-Reset Recovery!
    # =========================================================================
    a.li(1, 0x10); a.csrrw(0, 0x7A1, 1)             # dbgEn=1 before lock
    # Lock WDT with winLo=0, winHi=4 (0x04FF = 1,279 * 16 = 20,464 cycles), wdtEn=0 + wdtLock=1 (forces wdtEn=1!)
    a.li(1, (0x04 << 16) | (0x00 << 8) | 0x02)      # test Review #2 fix: wdtLock=1 forces wdtEn=1!
    a.sw(1, OFF_WDT_CFG, 15)
    # T3 kill-switch: dbgEn MUST read 0 and refuse writes!
    a.csrrs(2, 0x7A1, 0); a.andi(2, 2, 0x10); a.check_eq(2, 0)
    a.li(1, 0x10); a.csrrw(0, 0x7A1, 1)
    a.csrrs(2, 0x7A1, 0); a.andi(2, 2, 0x10); a.check_eq(2, 0)
    # Valid pet inside window (bit 24 = wdtPet) -> resets counter, does NOT trip!
    a.li(1, (1 << 24)); a.sw(1, OFF_WDT_CFG, 15)
    a.stage(0x0B)
    # Spin forever waiting for WDT timeout warm-reset (~20,464 cycles) -> jumps back to PC=0x0!
    a.label("wait_wdt_warm_reset")
    a.jal(0, "wait_wdt_warm_reset")

    a.label("fail")
    a.stage(0x8F)
    a.illegal_halt()

    # =========================================================================
    # Cache-line-aligned Raw SPI TX/RX helper (x6=cfg, x7=tx_byte -> x5=rx_word)
    # =========================================================================
    a.align_to(128)
    a.label("raw_spi_xfer_fn")
    a.sw(6, OFF_QSPI_CACHE_CFG, 15)
    a.sw(7, OFF_RAW_SPI, 15)
    a.lw(3, OFF_CYCLE_CNT, 15); a.addi(3, 3, 90)
    a.label("raw_spi_wait")
    a.lw(4, OFF_CYCLE_CNT, 15); a.bltu(4, 3, "raw_spi_wait")
    a.lw(5, OFF_RAW_SPI, 15)
    a.jalr(0, 1, 0)

    # =========================================================================
    # Constant .rodata table at Flash offset 0x1000
    # =========================================================================
    a.pad_to(0x1000)
    a.emit(0x89ABCDEF)
    a.emit(0x13579BDF)
    a.emit(0xCAFEBABE)
    a.emit(0xDEADBEEF)
    return a


def build_strap_probe_rom():
    """
    Compact Flash image verifying all 4 bootPort straps (00/01/10/11):
      - Reads IO_CFG[20:19] (bootPort) and QSPI_CACHE_CFG[8] (icFrz)
      - Verifies icFrz == (bootPort == 3)
      - In Mode 10 (1-bit SPI + 8-pin BIO), enables uioBioEn=0xFF and drives uio_out=0xA5!
      - Outputs uo_out[7:4] = {1'b1, icFrz, bootPort[1:0]} (or in Mode 01/10, preserves QSPI pins on uo_out[3:0]!)
      - Halts cleanly!
    """
    a = QuartzAsm()
    a.li(15, MMIO_BASE)
    a.li(1, 0xFF); a.add(24, 1, 0); a.add(25, 1, 0)
    a.lw(2, OFF_IO_CFG, 15)
    a.srli(2, 2, 19); a.andi(2, 2, 3)               # x2 = bootPort (0..3)
    a.lw(3, OFF_QSPI_CACHE_CFG, 15)
    a.srli(3, 3, 8); a.andi(3, 3, 1)                # x3 = icFrz (1 iff bootPort==3)
    # Check icFrz == (bootPort == 3)
    a.li(4, 3)
    a.beq(2, 4, "is_mode3")
    a.bne(3, 0, "strap_fail")                       # modes 0/1/2 must have icFrz=0
    a.li(4, 2)
    a.bne(2, 4, "emit_ok")
    # Mode 2 (10): enable uioBioEn=0xFF and drive uio_out = 0xA5 (via bioOut)!
    a.li(5, (0xFF << 9) | (5 << 6) | (4 << 3))
    a.sw(5, OFF_IO_CFG, 15)
    a.li(6, 0xA5); a.add(21, 6, 0)                  # uo_out[7:4]=0xA, uio_out=0xA5!
    a.illegal_halt()

    a.label("is_mode3")
    a.li(5, 1)
    a.bne(3, 5, "strap_fail")                       # mode 3 MUST have icFrz=1!

    a.label("emit_ok")
    # Encode {1'b1, icFrz, bootPort[1:0], 4'hE} into uo_out (upper nibble visible in ALL modes!)
    a.slli(6, 3, 6)
    a.slli(7, 2, 4)
    a.or_(6, 6, 7)
    a.ori(6, 6, 0x8E)
    a.add(21, 6, 0)
    a.illegal_halt()

    a.label("strap_fail")
    a.li(6, 0x8F); a.add(21, 6, 0)
    a.illegal_halt()
    return a


def build_rst360_roms(out_dir: Path):
    """Build dedicated compact Flash images for 360-degree async-reset audit scenarios."""
    # 1. WFE sleep image (single WFI at 0x00 -> immediately enters WFE sleep!)
    wfe = QuartzAsm()
    wfe.wfi()
    wfe.jal(0, "wfe_end")
    wfe.label("wfe_end")
    wfe.wfi()
    (out_dir / "rst360_wfe.hex").write_text(wfe.to_byte_hex(8192))

    # 2. Active PSRAM access loop (for 360-deg reset during active PSRAM CS1#)
    pp = QuartzAsm()
    pp.li(15, MMIO_BASE)
    pp.li(12, PSRAM_BASE)
    pp.li(1, 0x0001); pp.sw(1, OFF_QSPI_CACHE_CFG, 15)
    pp.li(1, 0xFF); pp.add(24, 1, 0); pp.add(25, 1, 0)
    pp.stage(0x05)
    pp.li(2, 0xA5A55A5A)
    pp.label("pp_loop")
    pp.sw(2, 0, 12)
    pp.lw(3, 0, 12)
    pp.addi(2, 2, 1)
    pp.jal(0, "pp_loop")
    (out_dir / "rst360_pwm_psram.hex").write_text(pp.to_byte_hex(8192))


def main():
    ap = argparse.ArgumentParser(description="Generate Quartz TV0Bio-Harvard v2 firmware hex images.")
    ap.add_argument("--out-dir", default=str(Path(__file__).resolve().parent))
    args = ap.parse_args()
    out_dir = Path(args.out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)

    full = build_full_soc_rom()
    full_hex = out_dir / "quartz_full_soc.hex"
    full_hex.write_text(full.to_byte_hex(8192))
    print(f"Wrote {full_hex} ({len(full.words)} words = {len(full.words)*4} bytes)")

    strap = build_strap_probe_rom()
    strap_hex = out_dir / "strap_probe.hex"
    strap_hex.write_text(strap.to_byte_hex(8192))
    print(f"Wrote {strap_hex} ({len(strap.words)} words = {len(strap.words)*4} bytes)")

    build_rst360_roms(out_dir)
    print(f"Wrote {out_dir / 'rst360_wfe.hex'} and {out_dir / 'rst360_pwm_psram.hex'}")


if __name__ == "__main__":
    main()
