#!/usr/bin/env python3
"""Assemble a comprehensive RV32EC + BIO-Light (x20..x25) verification firmware
image for tt_um_leanqbe_tv0bio (`TV0Bio` v2) into a byte-per-line hex ROM file.

Tests executed sequentially from SPI Flash XIP (0x0000_0000):
  1. BIO-Light single-cycle GPIO (x24=gpdir, x25=gpmask, x21=gpval, x22=gpset,
     x23=gpclrn) + external ui_in[3:0] sampling via x21 read -> uo_out[3:0]
  2. 16-bit RV32EC compressed loops aligned cleanly inside single 16-byte lines
     of the v2 I-loop buffer:
       2a. 6-byte sum(1..5) = 15 loop (C.ADD, C.ADDI, C.BNEZ) inside [0x20..0x2F]
       2b. 8-byte 8-iteration BIO-Light GPIO toggle loop (C.XOR, C.MV x21,
           C.ADDI, C.BNEZ) inside [0x40..0x4F]
     -> displays 0xA on BIO GPIO
  3. SPI PSRAM (0x0100_0040..0x0100_0043) SW / LW / LHU / LBU + byte-granular
     SB (0x5A @ +0x41 -> 0xDEAD5AEF) + halfword SH (0x1234 @ +0x42 -> 0x12345AEF)
     + ignored Flash SW/SB (verifying Flash CS# NEVER receives write opcode 0x02)
     -> displays 0xC
  4. 8N1 UART TX ('O', 'K') using BIO-Light x20 (`qwait` mask=0x4 txReady)
     between bytes (zero software polling loop!) -> displays 0xE
  5. SafeGuard PWM enable (period=16, duty=8, dead=2) + x20 quantum wait
     (mask=0x2 = 256-cycle quantum tick) -> displays 0x9
  6. Fail-closed sticky HALT via EBREAK (0x0010_0073) -> asserts uo_out[7] = 1
"""
import struct
import sys

# BIO-Light register numbers
X_QWAIT  = 20
X_GPVAL  = 21
X_GPSET  = 22
X_GPCLRN = 23
X_GPDIR  = 24
X_GPMASK = 25

def u32(x): return x & 0xFFFFFFFF
def enc_r(f7, rs2, rs1, f3, rd, opc):
    return u32((f7 << 25) | (rs2 << 20) | (rs1 << 15) | (f3 << 12) | (rd << 7) | opc)
def enc_i(imm, rs1, f3, rd, opc):
    return u32(((imm & 0xFFF) << 20) | (rs1 << 15) | (f3 << 12) | (rd << 7) | opc)
def enc_s(imm, rs2, rs1, f3, opc):
    imm &= 0xFFF
    return u32(((imm >> 5) << 25) | (rs2 << 20) | (rs1 << 15) | (f3 << 12) | ((imm & 0x1F) << 7) | opc)
def enc_b(imm, rs2, rs1, f3, opc=0x63):
    imm &= 0x1FFF
    b12 = (imm >> 12) & 1
    b11 = (imm >> 11) & 1
    b10_5 = (imm >> 5) & 0x3F
    b4_1 = (imm >> 1) & 0xF
    return u32((b12 << 31) | (b10_5 << 25) | (rs2 << 20) | (rs1 << 15) | (f3 << 12) | (b4_1 << 8) | (b11 << 7) | opc)
def enc_u(imm20, rd, opc):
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

def LI32(rd, val):
    """Materialize any 32-bit immediate via LUI + ADDI with sign-extension check."""
    val &= 0xFFFFFFFF
    lo = val & 0xFFF
    if lo >= 0x800:
        lo -= 0x1000
    hi = ((val - lo) >> 12) & 0xFFFFF
    assert (((hi << 12) + lo) & 0xFFFFFFFF) == val
    return [LUI(rd, hi), ADDI(rd, rd, lo)]

# RV32EC 16-bit compressed helpers
def C_NOP():
    return (2, 0x0001)
def C_LI(rd, imm6):
    imm6 &= 0x3F
    return (2, (0b010 << 13) | (((imm6 >> 5) & 1) << 12) | (rd << 7) | ((imm6 & 0x1F) << 2) | 0b01)
def C_ADDI(rd, imm6):
    imm6 &= 0x3F
    return (2, (0b000 << 13) | (((imm6 >> 5) & 1) << 12) | (rd << 7) | ((imm6 & 0x1F) << 2) | 0b01)
def C_ADD(rd, rs2):
    assert rs2 != 0
    return (2, (0b1001 << 12) | (rd << 7) | (rs2 << 2) | 0b10)
def C_MV(rd, rs2):
    assert rs2 != 0
    return (2, (0b1000 << 12) | (rd << 7) | (rs2 << 2) | 0b10)
def C_XOR(rdp, rs2p):
    # rdp, rs2p in x8..x15
    assert 8 <= rdp <= 15 and 8 <= rs2p <= 15
    return (2, (0b100 << 13) | (0b11 << 10) | ((rdp - 8) << 7) |
               (0b01 << 5) | ((rs2p - 8) << 2) | 0b01)
def C_BNEZ(rs1p, off):
    # rs1p in x8..x15 -> 3-bit index rs1p - 8
    assert 8 <= rs1p <= 15
    off &= 0x1FF
    b8 = (off >> 8) & 1
    b7_6 = (off >> 6) & 3
    b5 = (off >> 5) & 1
    b4_3 = (off >> 3) & 3
    b2_1 = (off >> 1) & 3
    return (2, (0b111 << 13) | (b8 << 12) | (b4_3 << 10) | ((rs1p - 8) << 7) |
               (b7_6 << 5) | (b2_1 << 3) | (b5 << 2) | 0b01)

def prog_bytes(prog):
    return sum(sz for sz, _ in prog)

def align_to(prog, align=16):
    """Pad program with 2-byte C.NOP instructions to an `align`-byte boundary."""
    assert align % 2 == 0
    cur = prog_bytes(prog)
    assert cur % 2 == 0
    rem = cur % align
    if rem != 0:
        for _ in range((align - rem) // 2):
            prog.append(C_NOP())

def build_program():
    prog = []
    # --- Stage 1: Single-cycle BIO-Light GPIO (x24=dir, x25=mask, x21=val, x22=set, x23=clrn) ---
    # 8 x 4B = 32B (PC 0x00..0x1F)
    prog += [
        ADDI(1, 0, 0x0F),           # x1 = 0x0F
        ADD(X_GPDIR, 1, 0),         # gpdir  = 0x0F
        ADD(X_GPMASK, 1, 0),        # gpmask = 0x0F
        ADDI(X_GPVAL, 0, 0x05),     # gpval  = 0x05  -> uo_out[3:0] = 0x5
        ADDI(X_GPSET, 0, 0x02),     # gpset  |= 0x02 -> uo_out[3:0] = 0x7
        ADDI(X_GPCLRN, 0, 0xFE),    # gpclrn &= 0xFE -> uo_out[3:0] = 0x6 (clear bit 0!)
        # Sample external ui_in (testbench drives 0x03) via x21 read -> write back to x21
        ANDI(2, X_GPVAL, 0x0F),     # x2 = ui_in[3:0] (expected 0x3)
        ADD(X_GPVAL, 2, 0),         # uo_out[3:0] = 0x3
    ]

    # --- Stage 2a: 16-bit RV32EC compressed loop sum(1..5) = 15 ---
    # Cleanly aligned inside a single 16-byte v2 I-loop buffer line ([0x20..0x2F])!
    # x8 = counter (5..0), x9 = accumulator (0..15)
    align_to(prog, 16)
    prog += [
        C_LI(8, 5),                 # 0x20: c.li x8, 5
        C_LI(9, 0),                 # 0x22: c.li x9, 0
    ]
    loop1_start = prog_bytes(prog)  # 0x24
    prog += [
        C_ADD(9, 8),                # 0x24: c.add x9, x8        (+2B)
        C_ADDI(8, -1),              # 0x26: c.addi x8, -1       (+2B)
        C_BNEZ(8, -4),              # 0x28: c.bnez x8, -4       (+2B) -> back to 0x24
    ]
    loop1_end = prog_bytes(prog)    # 0x2A
    assert (loop1_start // 16) == ((loop1_end - 1) // 16), (
        f"Stage 2a loop [{loop1_start:#x}..{loop1_end:#x}) crosses a 16B line!"
    )
    prog += [
        ADDI(10, 0, 15),            # 0x2A: expected = 15
        C_NOP(),                    # 0x2E: pad to 0x30 so BNE doesn't straddle line boundary
        BNE(9, 10, 0),              # 0x30: self-loop on failure!
    ]

    # --- Stage 2b: Tight 8-iteration BIO-Light GPIO toggle loop (RV32EC) ---
    # Toggles uo_out[0] between 0x1 and 0x0 eight times (never collides with stage markers
    # {0x5,0x7,0x6,0x3,0xA,0xC,0xE,0x9}) inside a single 16-byte line ([0x40..0x4F])!
    prog += [
        C_LI(8, 8),                 # 0x34: x8 = 8 iterations
        C_LI(9, 1),                 # 0x36: x9 = 0x1 toggle mask
        C_LI(10, 0),                # 0x38: x10 = 0x0 initial state
    ]
    align_to(prog, 16)              # pads 0x3A..0x3F with 3x C.NOP -> 0x40
    loop2_start = prog_bytes(prog)  # 0x40
    prog += [
        C_XOR(10, 9),               # 0x40: c.xor x10, x9       (+2B) -> 1,0,1,0,1,0,1,0
        C_MV(X_GPVAL, 10),          # 0x42: c.mv  x21, x10      (+2B) -> single-cycle BIO toggle!
        C_ADDI(8, -1),              # 0x44: c.addi x8, -1       (+2B)
        C_BNEZ(8, -6),              # 0x46: c.bnez x8, -6       (+2B) -> back to 0x40
    ]
    loop2_end = prog_bytes(prog)    # 0x48
    assert (loop2_start // 16) == ((loop2_end - 1) // 16), (
        f"Stage 2b loop [{loop2_start:#x}..{loop2_end:#x}) crosses a 16B line!"
    )
    prog += [
        BNE(10, 0, 0),              # 0x48: verify even toggle count returned to 0!
        ADDI(X_GPVAL, 0, 0x0A),     # 0x4C: Stage 2 PASS marker -> uo_out[3:0] = 0xA
    ]

    # --- Stage 3: SPI PSRAM SW / LW / LHU / LBU / SB / SH + read-only Flash store ignore ---
    # Starts at PC 0x50 (16-byte aligned).
    # x3 = 0x0100_0000 (PSRAM base), x4 = 0xDEADBEEF
    prog += [
        LUI(3, 0x01000),            # x3 = 0x0100_0000 (PSRAM)
        *LI32(4, 0xDEADBEEF),       # x4 = 0xDEADBEEF
        SW(4, 3, 0x40),             # PSRAM[0x40..0x43] = 0xDEADBEEF
        # Attempt store to Flash[0x00] (must be silently ignored, Flash CS# never gets 0x02)
        SW(4, 0, 0x00),
        LW(5, 3, 0x40),             # x5 = LW(PSRAM[0x40]) == 0xDEADBEEF
        BNE(5, 4, 0),               # fail trap
        LBU(6, 3, 0x40),            # x6 = 0xEF
        ADDI(7, 0, 0xEF),
        BNE(6, 7, 0),               # fail trap
        LHU(6, 3, 0x42),            # x6 = 0xDEAD
        *LI32(7, 0x0000DEAD),       # x7 = 0x0000DEAD
        BNE(6, 7, 0),               # fail trap
        # Byte-granular SB: overwrite ONLY byte 1 (0x0100_0041) = 0x5A -> 0xDEAD5AEF
        ADDI(4, 0, 0x5A),           # x4 = 0x5A
        SB(4, 3, 0x41),             # PSRAM[0x41] = 0x5A (1-byte SPI write!)
        SB(4, 0, 0x01),             # ignored byte-store to Flash (Flash CS# never gets 0x02)
        LW(5, 3, 0x40),             # x5 = LW(PSRAM[0x40]) == 0xDEAD5AEF
        *LI32(7, 0xDEAD5AEF),       # x7 = 0xDEAD5AEF
        BNE(5, 7, 0),               # fail trap
        # Halfword-granular SH: overwrite ONLY upper halfword (0x0100_0042..43) = 0x1234 -> 0x12345AEF
        *LI32(4, 0x00001234),       # x4 = 0x00001234
        SH(4, 3, 0x42),             # PSRAM[0x42..0x43] = 0x1234 (2-byte SPI write!)
        LW(5, 3, 0x40),             # x5 = LW(PSRAM[0x40]) == 0x12345AEF
        *LI32(7, 0x12345AEF),       # x7 = 0x12345AEF
        BNE(5, 7, 0),               # fail trap
        ADDI(X_GPVAL, 0, 0x0C),     # Stage 3 PASS marker -> uo_out[3:0] = 0xC
    ]

    # --- Stage 4: 8N1 UART TX ('O', 'K') using BIO-Light x20 qwait (mask=0x4 = txReady) ---
    prog += [
        LUI(11, 0x02000),           # x11 = 0x0200_0000 (MMIO base)
        ADDI(12, 0, 16),            # baudDiv = 16 cycles/bit (160 cyc/frame -> exercises x20 qwait!)
        SW(12, 11, 0x04),           # UART_BAUD = 16
        ADDI(12, 0, ord('O')),      # 'O' = 0x4F
        SW(12, 11, 0x00),           # UART_TX = 'O'
        ADDI(X_QWAIT, 0, 0x04),     # x20 qwait: stall until uart.txReady = 1!
        ADDI(12, 0, ord('K')),      # 'K' = 0x4B
        SW(12, 11, 0x00),           # UART_TX = 'K'
        ADDI(X_QWAIT, 0, 0x04),     # x20 qwait: stall until 'K' finishes shifting out!
        ADDI(X_GPVAL, 0, 0x0E),     # Stage 4 PASS marker -> uo_out[3:0] = 0xE
    ]

    # --- Stage 5: SafeGuard PWM enable (en=1, period=16, duty=8, dead=2) + x20 quantum wait ---
    # PWM_CFG = (dead=2 << 24) | (duty=8 << 16) | (period=16 << 8) | (en=1)
    #         = 0x0208_1001 = (0x02081 << 12) + 0x001
    prog += [
        *LI32(13, 0x02081001),      # x13 = 0x0208_1001
        SW(13, 11, 0x14),           # PWM_CFG
        ADDI(X_GPVAL, 0, 0x09),     # Stage 5 PASS marker -> uo_out[3:0] = 0x9 (PWM live!)
        # Wait 256-cycle quantum tick so PWM runs multiple full periods & testbench tests fault clamp
        ADDI(X_QWAIT, 0, 0x02),     # x20 qwait: wait for cycleCnt[7:0] == 0
        ADDI(X_QWAIT, 0, 0x02),     # second 256-cycle quantum wait
        # --- Stage 6: Fail-closed sticky HALT via EBREAK ---
        EBREAK(),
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
    out_path = sys.argv[1] if len(sys.argv) > 1 else "tv0bio_rom_v2.hex"
    with open(out_path, "w") as f:
        for b in rom:
            f.write(f"{b:02x}\n")
    print(f"Assembled {len(rom)} bytes ({len(rom)//2} halfwords) -> {out_path}")
    print(f"  Stage 2a sum(1..5) loop : [{l1s:#04x}..{l1e:#04x}) ({l1e - l1s}B, 16B line {l1s // 16})")
    print(f"  Stage 2b BIO toggle loop: [{l2s:#04x}..{l2e:#04x}) ({l2e - l2s}B, 16B line {l2s // 16})")
