#!/usr/bin/env python3
"""Assemble the comprehensive 8-stage RV32EMC + Zbb + BIO-Light + Quad-SPI + WFE
verification firmware image for tt_um_leanqbe_tv0bio (`TV0Bio` v3) into a
byte-per-line hex ROM file.

Stages executed sequentially from Quad-SPI Flash XIP (0x0000_0000, read-only 0xEB):
  1. Single-cycle BIO-Light GPIO (`x21..x25` gpval/gpset/gpclrn/gpdir/gpmask + `ui_in[3:0]`)
     -> markers 0x5, 0x7, 0x6, 0x3
  2. Tight RV32EC compressed loops in 16B I-loop buffer + 1-entry Loop Target Buffer (LTB):
       2a. 6-byte sum(1..5) = 15 loop (`C.ADD`, `C.ADDI`, `C.BNEZ`)
       2b. 8-byte 8-iteration BIO-Light toggle loop (`C.XOR`, `C.MV x21`, `C.ADDI`, `C.BNEZ`)
           verifying exact 4 cycles/iter = 1.00 CPI steady-state!
     -> marker 0xA
  3. RV32 `Zbb` bitmanip (`CLZ`, `CTZ`, `ROL`, `ROR`, `RORI`, `REV8`, `ANDN`, `ORN`,
     `XNOR`, `SEXT.B`, `SEXT.H`) with bit-exact checks including 0 / MSB / sign edges
     -> marker 0xB
  4. `RV32M` 32-cycle constant-time multiply (`MUL`, `MULH`, `MULHSU`, `MULHU`)
     including `-2^31 * -2^31` and `-1 * 0xFFFFFFFF` signed/unsigned corner cases
     -> marker 0x4
  5. Quad-SPI PSRAM (`0x38` Quad Write / `0xEB` Quad Read) `SW`/`LW`/`LBU`/`LHU`/`SB`/`SH`
     + ignored Flash `SW`/`SB` (confirming T4: Flash CS# ONLY sees `0xEB`!)
     -> marker 0xC
  6. 8N1 UART TX (`'V'`, `'3'`, `'O'`, `'K'`) paced by BIO-Light `x20` `qwait` (`txReady`)
     -> marker 0xE
  7. WFE Ultra-Low-Power Sleep (`WFE_TARGET` `0x0200_0020`, `WFE_CTRL` `0x0200_001C`):
       7a. Timer-compare sleep (`0` `gclk` edges) + auto-wake + `wakeCause[0]` check -> 0x2
       7b. Pin-edge (`ui_in[4]`) sleep (`0` `gclk` edges) + pin wake + `wakeCause[1]` check -> 0xD
  8. SafeGuard dead-time PWM (`en=1, period=16, duty=8, dead=2`) -> 0x9 + 0-cycle `fault_in`
     clamp test + sticky fail-closed `EBREAK` HALT (`uo_out[7]=1`, `gclk` automatically gated!)
"""
import struct
import sys

# BIO-Light register numbers (RV32E GPRs are strictly x0..x15!)
X_QWAIT  = 20
X_GPVAL  = 21
X_GPSET  = 22
X_GPCLRN = 23
X_GPDIR  = 24
X_GPMASK = 25

def u32(x):
    return x & 0xFFFFFFFF

def check_reg(r):
    assert (0 <= r <= 15) or (20 <= r <= 25), f"Illegal RV32E+BIO register x{r}"

def enc_r(f7, rs2, rs1, f3, rd, opc):
    check_reg(rd); check_reg(rs1); check_reg(rs2)
    return u32((f7 << 25) | (rs2 << 20) | (rs1 << 15) | (f3 << 12) | (rd << 7) | opc)

def enc_i(imm, rs1, f3, rd, opc):
    check_reg(rd); check_reg(rs1)
    return u32(((imm & 0xFFF) << 20) | (rs1 << 15) | (f3 << 12) | (rd << 7) | opc)

def enc_s(imm, rs2, rs1, f3, opc):
    check_reg(rs1); check_reg(rs2)
    imm &= 0xFFF
    return u32(((imm >> 5) << 25) | (rs2 << 20) | (rs1 << 15) | (f3 << 12) |
               ((imm & 0x1F) << 7) | opc)

def enc_b(imm, rs2, rs1, f3, opc=0x63):
    check_reg(rs1); check_reg(rs2)
    imm &= 0x1FFF
    b12   = (imm >> 12) & 1
    b11   = (imm >> 11) & 1
    b10_5 = (imm >> 5) & 0x3F
    b4_1  = (imm >> 1) & 0xF
    return u32((b12 << 31) | (b10_5 << 25) | (rs2 << 20) | (rs1 << 15) |
               (f3 << 12) | (b4_1 << 8) | (b11 << 7) | opc)

def enc_u(imm20, rd, opc):
    check_reg(rd)
    return u32(((imm20 & 0xFFFFF) << 12) | (rd << 7) | opc)

# RV32E 32-bit helpers
def LUI(rd, imm20):      return (4, enc_u(imm20, rd, 0x37))
def ADDI(rd, rs1, imm):  return (4, enc_i(imm, rs1, 0, rd, 0x13))
def ANDI(rd, rs1, imm):  return (4, enc_i(imm, rs1, 7, rd, 0x13))
def ORI(rd, rs1, imm):   return (4, enc_i(imm, rs1, 6, rd, 0x13))
def XORI(rd, rs1, imm):  return (4, enc_i(imm, rs1, 4, rd, 0x13))
def ADD(rd, rs1, rs2):   return (4, enc_r(0x00, rs2, rs1, 0, rd, 0x33))
def SUB(rd, rs1, rs2):   return (4, enc_r(0x20, rs2, rs1, 0, rd, 0x33))
def LW(rd, rs1, imm):    return (4, enc_i(imm, rs1, 2, rd, 0x03))
def LHU(rd, rs1, imm):   return (4, enc_i(imm, rs1, 5, rd, 0x03))
def LBU(rd, rs1, imm):   return (4, enc_i(imm, rs1, 4, rd, 0x03))
def SB(rs2, rs1, imm):   return (4, enc_s(imm, rs2, rs1, 0, 0x23))
def SH(rs2, rs1, imm):   return (4, enc_s(imm, rs2, rs1, 1, 0x23))
def SW(rs2, rs1, imm):   return (4, enc_s(imm, rs2, rs1, 2, 0x23))
def BNE(rs1, rs2, off):  return (4, enc_b(off, rs2, rs1, 1))
def BEQ(rs1, rs2, off):  return (4, enc_b(off, rs2, rs1, 0))
def EBREAK():            return (4, 0x00100073)

# RV32 Zbb Bitmanip 32-bit helpers (RISC-V Bitmanip Spec v1.0.0)
def ANDN(rd, rs1, rs2):  return (4, enc_r(0x20, rs2, rs1, 7, rd, 0x33))
def ORN(rd, rs1, rs2):   return (4, enc_r(0x20, rs2, rs1, 6, rd, 0x33))
def XNOR(rd, rs1, rs2):  return (4, enc_r(0x20, rs2, rs1, 4, rd, 0x33))
def ROL(rd, rs1, rs2):   return (4, enc_r(0x30, rs2, rs1, 1, rd, 0x33))
def ROR(rd, rs1, rs2):   return (4, enc_r(0x30, rs2, rs1, 5, rd, 0x33))
def RORI(rd, rs1, sh):
    assert 0 <= sh <= 31
    return (4, enc_i((0x30 << 5) | sh, rs1, 5, rd, 0x13))
def CLZ(rd, rs1):        return (4, enc_i(0x600, rs1, 1, rd, 0x13))
def CTZ(rd, rs1):        return (4, enc_i(0x601, rs1, 1, rd, 0x13))
def SEXT_B(rd, rs1):     return (4, enc_i(0x604, rs1, 1, rd, 0x13))
def SEXT_H(rd, rs1):     return (4, enc_i(0x605, rs1, 1, rd, 0x13))
def REV8(rd, rs1):       return (4, enc_i(0x698, rs1, 5, rd, 0x13))  # RV32 REV8

# RV32M Multiply 32-bit helpers (funct7 = 0x01, opc = 0x33)
def MUL(rd, rs1, rs2):    return (4, enc_r(0x01, rs2, rs1, 0, rd, 0x33))
def MULH(rd, rs1, rs2):   return (4, enc_r(0x01, rs2, rs1, 1, rd, 0x33))
def MULHSU(rd, rs1, rs2): return (4, enc_r(0x01, rs2, rs1, 2, rd, 0x33))
def MULHU(rd, rs1, rs2):  return (4, enc_r(0x01, rs2, rs1, 3, rd, 0x33))

def LI32(rd, val):
    """Materialize any 32-bit immediate via LUI (+ ADDI if needed)."""
    val &= 0xFFFFFFFF
    if -2048 <= val <= 2047:
        return [ADDI(rd, 0, val)]
    if val >= 0xFFFFF800:
        return [ADDI(rd, 0, val - 0x100000000)]
    lo = val & 0xFFF
    if lo >= 0x800:
        lo -= 0x1000
    hi = ((val - lo) >> 12) & 0xFFFFF
    assert (((hi << 12) + lo) & 0xFFFFFFFF) == val
    if lo == 0:
        return [LUI(rd, hi)]
    return [LUI(rd, hi), ADDI(rd, rd, lo)]

def ASSERT_EQ(reg, expected, tmp=14):
    """Trap into self-loop if `reg != expected`."""
    return [*LI32(tmp, expected), BNE(reg, tmp, 0)]

# RV32EC 16-bit compressed helpers
def C_NOP():
    return (2, 0x0001)

def C_LI(rd, imm6):
    check_reg(rd)
    imm6 &= 0x3F
    return (2, (0b010 << 13) | (((imm6 >> 5) & 1) << 12) | (rd << 7) |
               ((imm6 & 0x1F) << 2) | 0b01)

def C_ADDI(rd, imm6):
    check_reg(rd)
    imm6 &= 0x3F
    return (2, (0b000 << 13) | (((imm6 >> 5) & 1) << 12) | (rd << 7) |
               ((imm6 & 0x1F) << 2) | 0b01)

def C_ADD(rd, rs2):
    check_reg(rd); check_reg(rs2)
    assert rs2 != 0
    return (2, (0b1001 << 12) | (rd << 7) | (rs2 << 2) | 0b10)

def C_MV(rd, rs2):
    check_reg(rd); check_reg(rs2)
    assert rs2 != 0
    return (2, (0b1000 << 12) | (rd << 7) | (rs2 << 2) | 0b10)

def C_XOR(rdp, rs2p):
    assert 8 <= rdp <= 15 and 8 <= rs2p <= 15
    return (2, (0b100 << 13) | (0b11 << 10) | ((rdp - 8) << 7) |
               (0b01 << 5) | ((rs2p - 8) << 2) | 0b01)

def C_BNEZ(rs1p, off):
    assert 8 <= rs1p <= 15
    off &= 0x1FF
    b8   = (off >> 8) & 1
    b7_6 = (off >> 6) & 3
    b5   = (off >> 5) & 1
    b4_3 = (off >> 3) & 3
    b2_1 = (off >> 1) & 3
    return (2, (0b111 << 13) | (b8 << 12) | (b4_3 << 10) | ((rs1p - 8) << 7) |
               (b7_6 << 5) | (b2_1 << 3) | (b5 << 2) | 0b01)

def prog_bytes(prog):
    return sum(sz for sz, _ in prog)

def align_to(prog, align=16):
    assert align % 2 == 0
    cur = prog_bytes(prog)
    assert cur % 2 == 0
    rem = cur % align
    if rem != 0:
        for _ in range((align - rem) // 2):
            prog.append(C_NOP())

def verify_math_vectors():
    """Cross-check all Zbb & RV32M golden test vectors in Python."""
    assert ((0xF0F0AA55 & (~0x0FF00F0F & 0xFFFFFFFF)) == 0xF000A050)
    assert ((0x12340000 | (~0xFFFF00FF & 0xFFFFFFFF)) == 0x1234FF00)
    assert ((~(0xA5A55A5A ^ 0xFFFF0000)) & 0xFFFFFFFF) == 0xA5A5A5A5
    # RV32M exact 64-bit checks
    def s32(v): return v - 0x100000000 if (v & 0x80000000) else v
    assert ((0x00012345 * 0x00006789) & 0xFFFFFFFF) == 0x75CCA2ED
    assert ((s32(0x80000000) * s32(0x80000000)) & 0xFFFFFFFF) == 0x00000000
    assert (((s32(0x80000000) * s32(0x80000000)) >> 32) & 0xFFFFFFFF) == 0x40000000
    assert (((s32(0x80000000) * 0x80000000) >> 32) & 0xFFFFFFFF) == 0xC0000000
    assert (((0x80000000 * 0x80000000) >> 32) & 0xFFFFFFFF) == 0x40000000
    assert ((s32(0xFFFFFFFF) * s32(0xFFFFFFFF)) & 0xFFFFFFFF) == 0x00000001
    assert (((s32(0xFFFFFFFF) * s32(0xFFFFFFFF)) >> 32) & 0xFFFFFFFF) == 0x00000000
    assert (((s32(0xFFFFFFFF) * 0xFFFFFFFF) >> 32) & 0xFFFFFFFF) == 0xFFFFFFFF
    assert (((0xFFFFFFFF * 0xFFFFFFFF) >> 32) & 0xFFFFFFFF) == 0xFFFFFFFE

def build_program():
    verify_math_vectors()
    prog = []

    # =========================================================================
    # Stage 1: Single-cycle BIO-Light GPIO (x21..x25 + ui_in[3:0] = 0x3)
    # =========================================================================
    prog += [
        ADDI(1, 0, 0x0F),           # x1 = 0x0F
        ADD(X_GPDIR, 1, 0),         # gpdir  = 0x0F
        ADD(X_GPMASK, 1, 0),        # gpmask = 0x0F
        ADDI(X_GPVAL, 0, 0x05),     # gpval  = 0x05  -> uo_out[3:0] = 0x5
        ADDI(X_GPSET, 0, 0x02),     # gpset  |= 0x02 -> uo_out[3:0] = 0x7
        ADDI(X_GPCLRN, 0, 0xFE),    # gpclrn &= 0xFE -> uo_out[3:0] = 0x6
        ANDI(2, X_GPVAL, 0x0F),     # x2 = ui_in[3:0] (TB drives ui_in = 0x13 -> 0x3)
        ADD(X_GPVAL, 2, 0),         # uo_out[3:0] = 0x3
    ]

    # =========================================================================
    # Stage 2: 1-CPI Compressed Loops (I-loop buffer + Loop Target Buffer!)
    # =========================================================================
    # Stage 2a: sum(1..5) = 15 in [0x20..0x2F]
    align_to(prog, 16)
    prog += [
        C_LI(8, 5),                 # 0x20: x8 = 5
        C_LI(9, 0),                 # 0x22: x9 = 0
    ]
    loop1_start = prog_bytes(prog)  # 0x24
    prog += [
        C_ADD(9, 8),                # 0x24: c.add x9, x8
        C_ADDI(8, -1),              # 0x26: c.addi x8, -1
        C_BNEZ(8, -4),              # 0x28: c.bnez x8, -4 -> 0x24
    ]
    loop1_end = prog_bytes(prog)    # 0x2A
    assert (loop1_start // 16) == ((loop1_end - 1) // 16)
    prog += [
        ADDI(10, 0, 15),
        C_NOP(),
        BNE(9, 10, 0),              # fail trap if sum != 15
    ]

    # Stage 2b: Tight 4-instr 8-iteration BIO-Light toggle loop at 16B boundary [0x40..0x47]
    # Iteration 1 fills 16B I-loop buffer + LTB (0x40).
    # Iterations 2..8 execute ALL 4 instructions in EXACTLY 4 cycles/iter = 1.00 CPI!!
    prog += [
        C_LI(8, 8),                 # x8 = 8 iterations
        C_LI(9, 1),                 # x9 = 1 toggle bit
        C_LI(10, 0),                # x10 = 0
    ]
    align_to(prog, 16)
    loop2_start = prog_bytes(prog)  # 0x40
    prog += [
        C_XOR(10, 9),               # 0x40: x10 ^= 1 -> 1,0,1,0,1,0,1,0
        C_MV(X_GPVAL, 10),          # 0x42: single-cycle BIO GPIO toggle!
        C_ADDI(8, -1),              # 0x44: x8 -= 1
        C_BNEZ(8, -6),              # 0x46: loop back to 0x40 (LTB hit -> 1 cycle!)
    ]
    loop2_end = prog_bytes(prog)    # 0x48
    assert (loop2_start // 16) == ((loop2_end - 1) // 16)
    prog += [
        BNE(10, 0, 0),              # verify 8 toggles returned to 0
        ADDI(X_GPVAL, 0, 0x0A),     # Stage 2 PASS -> 0xA
    ]

    # =========================================================================
    # Stage 3: RV32 Zbb Bitmanip (CLZ, CTZ, ROL, ROR, RORI, REV8, ANDN, ORN,
    #                             XNOR, SEXT.B, SEXT.H)
    # =========================================================================
    prog += [
        # CLZ & CTZ (normal + 0 + boundary)
        *LI32(1, 0x00080000),
        CLZ(2, 1), *ASSERT_EQ(2, 12),
        CTZ(2, 1), *ASSERT_EQ(2, 19),
        CLZ(2, 0), *ASSERT_EQ(2, 32),
        CTZ(2, 0), *ASSERT_EQ(2, 32),
        *LI32(1, 0x80000000),
        CLZ(2, 1), *ASSERT_EQ(2, 0),
        ADDI(1, 0, 1),
        CTZ(2, 1), *ASSERT_EQ(2, 0),
        # ROL, ROR, RORI, REV8
        *LI32(1, 0x12345678),
        ADDI(3, 0, 8),
        ROL(2, 1, 3),  *ASSERT_EQ(2, 0x34567812),
        ROR(2, 1, 3),  *ASSERT_EQ(2, 0x78123456),
        RORI(2, 1, 12), *ASSERT_EQ(2, 0x67812345),
        REV8(2, 1),    *ASSERT_EQ(2, 0x78563412),
        *LI32(1, 0x80000001),
        ADDI(3, 0, 1),
        ROL(2, 1, 3),  *ASSERT_EQ(2, 0x00000003),
        ROR(2, 1, 3),  *ASSERT_EQ(2, 0xC0000000),
        # ANDN, ORN, XNOR
        *LI32(1, 0xF0F0AA55), *LI32(3, 0x0FF00F0F),
        ANDN(2, 1, 3), *ASSERT_EQ(2, 0xF000A050),
        *LI32(1, 0x12340000), *LI32(3, 0xFFFF00FF),
        ORN(2, 1, 3),  *ASSERT_EQ(2, 0x1234FF00),
        *LI32(1, 0xA5A55A5A), *LI32(3, 0xFFFF0000),
        XNOR(2, 1, 3), *ASSERT_EQ(2, 0xA5A5A5A5),
        # SEXT.B & SEXT.H (negative & positive cases)
        *LI32(1, 0x12345680), SEXT_B(2, 1), *ASSERT_EQ(2, 0xFFFFFF80),
        *LI32(1, 0x1234567F), SEXT_B(2, 1), *ASSERT_EQ(2, 0x0000007F),
        *LI32(1, 0x12348001), SEXT_H(2, 1), *ASSERT_EQ(2, 0xFFFF8001),
        *LI32(1, 0xFFFF7FFF), SEXT_H(2, 1), *ASSERT_EQ(2, 0x00007FFF),
        ADDI(X_GPVAL, 0, 0x0B),     # Stage 3 Zbb PASS -> 0xB
    ]

    # =========================================================================
    # Stage 4: RV32M 32-Cycle Constant-Time Multiply (MUL, MULH, MULHSU, MULHU)
    # =========================================================================
    prog += [
        # Basic unsigned product
        *LI32(1, 0x00012345), *LI32(3, 0x00006789),
        MUL(2, 1, 3), *ASSERT_EQ(2, 0x75CCA2ED),
        # Signed negative * positive: -7 * 6 = -42 (lo = 0xFFFFFFD6, hi = 0xFFFFFFFF)
        ADDI(1, 0, -7), ADDI(3, 0, 6),
        MUL(2, 1, 3),  *ASSERT_EQ(2, 0xFFFFFFD6),
        MULH(2, 1, 3), *ASSERT_EQ(2, 0xFFFFFFFF),
        # INT_MIN * INT_MIN (-2^31 * -2^31) across all 4 RV32M ops
        *LI32(1, 0x80000000),
        MUL(2, 1, 1),    *ASSERT_EQ(2, 0x00000000),
        MULH(2, 1, 1),   *ASSERT_EQ(2, 0x40000000),
        MULHSU(2, 1, 1), *ASSERT_EQ(2, 0xC0000000),
        MULHU(2, 1, 1),  *ASSERT_EQ(2, 0x40000000),
        # -1 * 0xFFFFFFFF across all 4 RV32M ops
        ADDI(1, 0, -1),
        MUL(2, 1, 1),    *ASSERT_EQ(2, 0x00000001),
        MULH(2, 1, 1),   *ASSERT_EQ(2, 0x00000000),
        MULHSU(2, 1, 1), *ASSERT_EQ(2, 0xFFFFFFFF),
        MULHU(2, 1, 1),  *ASSERT_EQ(2, 0xFFFFFFFE),
        ADDI(X_GPVAL, 0, 0x04),     # Stage 4 RV32M PASS -> 0x4
    ]

    # =========================================================================
    # Stage 5: Quad-SPI PSRAM (0x38/0xEB) SW/LW/LBU/LHU/SB/SH + Flash T4 ignore
    # =========================================================================
    prog += [
        LUI(3, 0x01000),            # x3 = 0x0100_0000 (PSRAM base)
        *LI32(4, 0xDEADBEEF),
        SW(4, 3, 0x40),             # Quad 0x38 write 4B
        SW(4, 0, 0x00),             # Ignored Flash SW (T4: Flash CS# NEVER sees 0x38!)
        LW(5, 3, 0x40),             # Quad 0xEB read 4B
        BNE(5, 4, 0),
        LBU(6, 3, 0x40),            # 0xEF
        *ASSERT_EQ(6, 0x000000EF),
        LHU(6, 3, 0x42),            # 0xDEAD
        *ASSERT_EQ(6, 0x0000DEAD),
        ADDI(4, 0, 0x5A),
        SB(4, 3, 0x41),             # Quad 0x38 write 1B -> 0xDEAD5AEF
        SB(4, 0, 0x01),             # Ignored Flash SB
        LW(5, 3, 0x40),
        *ASSERT_EQ(5, 0xDEAD5AEF),
        *LI32(4, 0x00001234),
        SH(4, 3, 0x42),             # Quad 0x38 write 2B -> 0x12345AEF
        LW(5, 3, 0x40),
        *ASSERT_EQ(5, 0x12345AEF),
        ADDI(X_GPVAL, 0, 0x0C),     # Stage 5 Quad-SPI PSRAM PASS -> 0xC
    ]

    # =========================================================================
    # Stage 6: 8N1 UART TX ('V', '3', 'O', 'K') paced by x20 qwait (txReady)
    # =========================================================================
    prog += [
        LUI(11, 0x02000),           # x11 = 0x0200_0000 (MMIO base)
        ADDI(12, 0, 16),            # baudDiv = 16 cycles/bit
        SW(12, 11, 0x04),           # UART_BAUD = 16
    ]
    for ch in "V3OK":
        prog += [
            ADDI(12, 0, ord(ch)),
            SW(12, 11, 0x00),       # UART_TX
            ADDI(X_QWAIT, 0, 0x04), # wait until uart.txReady = 1
        ]
    prog += [
        ADDI(X_GPVAL, 0, 0x0E),     # Stage 6 UART PASS -> 0xE
    ]

    # =========================================================================
    # Stage 7: WFE Ultra-Low-Power Sleep + Timer Wake + Pin (ui_in[4]) Wake
    # =========================================================================
    # Stage 7a: Timer-compare sleep (wakeTarget = cycleCnt + 250)
    prog += [
        ADD(5, X_QWAIT, 0),         # x5 = current cycleCnt (1-cycle BIO read!)
        ADDI(5, 5, 250),            # wakeTarget = cycleCnt + 250
        SW(5, 11, 0x20),            # WFE_TARGET = x5
        ADDI(6, 0, 0x07),           # sleepReq=1 | wakeTimerEn=1 | clearCause=1
        SW(6, 11, 0x1C),            # WFE_CTRL -> sleep until timer matches!
        # Woken by timer: check wakeCause[0] == 1
        LW(7, 11, 0x1C),            # read WFE_CTRL ({27'b0, sleeping, wakeCause[3:0]})
        ANDI(7, 7, 0x01),           # isolate wakeCause[0] (timer)
        *ASSERT_EQ(7, 1),
        ADDI(X_GPVAL, 0, 0x02),     # Stage 7a Timer Wake PASS -> 0x2
    ]

    # Stage 7b: Pin-edge sleep on ui_in[4] (wakePinMask = 0x10)
    prog += [
        *LI32(6, 0x00001005),       # wakePinMask=0x10 | clearCause=1 | sleepReq=1 (timer off)
        SW(6, 11, 0x1C),            # WFE_CTRL -> sleep until ui_in[4] edge!
        # Woken by ui_in[4] edge: check wakeCause[1] == 1
        LW(7, 11, 0x1C),
        ANDI(7, 7, 0x02),           # isolate wakeCause[1] (pin)
        *ASSERT_EQ(7, 2),
        ADDI(6, 0, 0x04),           # clearCause=1, sleepReq=0, wakePinMask=0, wakeTimerEn=0
        SW(6, 11, 0x1C),
        ADDI(X_GPVAL, 0, 0x0D),     # Stage 7b Pin Wake PASS -> 0xD
    ]

    # =========================================================================
    # Stage 8: SafeGuard PWM + 0-cycle fault clamp + sticky EBREAK HALT
    # =========================================================================
    prog += [
        *LI32(13, 0x02081001),      # PWM_CFG: en=1, period=16, duty=8, dead=2
        SW(13, 11, 0x14),
        ADDI(X_GPVAL, 0, 0x09),     # Stage 8 PWM LIVE -> 0x9
        ADDI(X_QWAIT, 0, 0x02),     # 256-cycle quantum wait (TB tests fault_in clamp)
        ADDI(X_QWAIT, 0, 0x02),
        EBREAK(),                   # Fail-closed sticky HALT -> uo_out[7]=1 & gclk gated!
    ]

    rom = bytearray()
    for sz, word in prog:
        if sz == 2:
            rom += struct.pack("<H", word & 0xFFFF)
        else:
            rom += struct.pack("<I", word & 0xFFFFFFFF)
    return rom, (loop1_start, loop1_end), (loop2_start, loop2_end)

if __name__ == "__main__":
    rom, (l1s, l1e), (l2s, l2e) = build_program()
    out_path = sys.argv[1] if len(sys.argv) > 1 else "tv0bio_v3_rom.hex"
    with open(out_path, "w") as f:
        for b in rom:
            f.write(f"{b:02x}\n")
    print(f"Assembled {len(rom)} bytes ({len(rom)//2} halfwords) -> {out_path}")
    print(f"  Stage 2a sum(1..5) loop : [{l1s:#04x}..{l1e:#04x}) ({l1e - l1s}B, 16B line {l1s // 16})")
    print(f"  Stage 2b BIO toggle loop: [{l2s:#04x}..{l2e:#04x}) ({l2e - l2s}B, 16B line {l2s // 16})")
