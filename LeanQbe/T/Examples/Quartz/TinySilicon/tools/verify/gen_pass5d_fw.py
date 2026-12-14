#!/usr/bin/env python3
"""
Pass-5D Self-Checking Verification Firmware Generator (`gen_pass5d_fw.py`)

Generates 3 compact, self-checking RV32EMC firmware images covering ALL 6 Pass-5D scenarios:
  1. `pass5d_stock.hex` (`bootPort = 2'b00`, Stock TT QSPI PMOD):
     - S1 (A1+A2): `QSPI_CACHE_CFG[12]=rawCsHold=0` legacy 8b compat (`sw` toggles CS2# per byte);
       `rawCsHold=1` unbroken multi-byte `CS2#` frame across `sb+lbu` (8b) + `sh+lhu` (16b LE) +
       `sw+lw` (32b LE); `rawCsHold=1` `CS1#` `CPOL=1` Mode-2 clean assertion & R83-H1 `t_CSH`
       deassertion; unexpected cold I-Cache Flash misses while `rawCsHold=1` on BOTH `CS2#` & `CS1#`
       proving >=1 dead-time cycle (`PRE_CS`) before `CS0#` falls; AND S1e `CS2#->CS1#->CS2#` switch.
     - S2 (F): `RAW_SPI` `CPHA=0` Modes 0 & 2 with `rxLate=1` (`QSPI_CACHE_CFG[11]=1`) at `slowDiv=0` (`/2`),
       verified at BOTH `0 ns` and `19 ns` round-trip board delay @ 50 MHz, plus CPHA=1 Modes 1 & 3
       non-regression under `rxLate=1`.
     - S3a/S3b (B): `bootPort == 00` BIO-Light drive/read on `uio[7:6]` when `uioBioEn[7:6]=1` and
       `CS1#/CS2#` idle HIGH, immediate QSPI override on `CS2#`/`CS1#`, and T4 `uio[5:0]` Flash lock.
  2. `pass5d_safeboot.hex` (`bootPort = 2'b11`, Safe-Boot SRAM-Free):
     - S3c (B): Proves `bootPort == 11` locks ALL `uio[7:0]` (no BIO override on `uio[7:6]`).
  3. `pass5d_biopio.hex` (`bootPort = 2'b10`, 1-bit SPI Flash):
     - S4 (C): `IO_CFG[27]=bioHiEn`: `bioHiEn=0` legacy `uo_out[7:6]` (`bioOut[7:6]`) compat even with
       `bio9En=1`; `bioHiEn=1` unmasked 1-cycle `bioOut[10:9]` toggles via `x21`/`x22`/`x23`
       independent of `bioMask=0` & `uio[7:6]`; and `dacPwmEn`/`adcFbEn` top priority over `bioHiEn`.
     - S5 (D0): `qwait 0xF` (`WAIT_UIO_HIGH`) stalling while masked `uio_in[3]` is LOW (other bits HIGH),
       releasing when `uio_in[3]` rises HIGH, plus timer deadline escape when `uio_in[3]` stays LOW.
     - S6 (D1): `IO_CFG[26]=edgeSrcUio`: `edgeSrcUio=0` legacy `ui_in` edge compat; `edgeSrcUio=1`
       `qwait 0x3` (`WAIT_UIO_EDGE`), `qwait 0xB` (`WAIT_UIO_RISE`), and non-vacuous deep `WFI` AON
       wake on a short 2-cycle `uio_in` rising/any-edge pulse (with `uioWakeEn=0`, inlined UART write
       avoiding Set-0 I-Cache eviction).
"""
import argparse
import sys
from pathlib import Path

TOOLS_DIR = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(TOOLS_DIR))
from gen_firmware_harvard import (
    QuartzAsm, MMIO_BASE, DTCM_BASE,
    OFF_UART_DATA, OFF_CYCLE_CNT, OFF_WFE_CFG, OFF_WFE_TARGET,
    OFF_QSPI_CACHE_CFG, OFF_IO_CFG, OFF_RAW_SPI,
)

OFF_DAC_CFG     = 0x30
OFF_ADC_CFG_RES = 0x34
OFF_EXTI_PEND   = 0x38


# QSPI_CACHE_CFG bit helpers (Pass-5D adds bit [12] = rawCsHold!)
def qcfg(quad=0, slowDiv=1, rawEn=0, cs2=0, cpol=0, cpha=0, rxLate=0, csHold=0):
    return (
        ((quad & 1) << 0) |
        ((slowDiv & 1) << 1) |
        ((rawEn & 1) << 2) |
        ((cs2 & 1) << 3) |
        ((cpol & 1) << 4) |
        ((cpha & 1) << 5) |
        ((rxLate & 1) << 11) |
        ((csHold & 1) << 12)
    )


# IO_CFG bit helpers (Pass-5D adds [26]=edgeSrcUio, [27]=bioHiEn!)
def iocfg(
    uoFunc=1, uioBioEn=0x00, bioInSrc=0, ioLock=0,
    adcFbEn=0, dacPwmEn=0, bio9En=0, uioIrqEn=0, uioWakeEn=0,
    edgeSrcUio=0, bioHiEn=0,
):
    return (
        (uoFunc & 3) | (4 << 3) | (5 << 6) |
        ((uioBioEn & 0xFF) << 9) |
        ((bioInSrc & 1) << 17) |
        ((ioLock & 1) << 18) |
        ((adcFbEn & 1) << 21) |
        ((dacPwmEn & 1) << 22) |
        ((bio9En & 1) << 23) |
        ((uioIrqEn & 1) << 24) |
        ((uioWakeEn & 1) << 25) |
        ((edgeSrcUio & 1) << 26) |
        ((bioHiEn & 1) << 27)
    )


def emit_tx_helpers(a: QuartzAsm):
    """Emit resident tx_byte (x11 = byte) and fail_tail (x11 = 0xF*) helpers."""
    a.label("tx_byte")
    a.addi(20, 0, 0x4)
    a.sw(11, OFF_UART_DATA, 10)
    a.jalr(0, 1, 0)

    a.label("fail_tail")
    a.jal(1, "tx_byte")
    a.addi(20, 0, 0x4)
    a.illegal_halt()


# =============================================================================
# 1. `pass5d_stock.hex` (`bootPort = 2'b00`): Scenarios S1 (A1+A2), S2 (F), S3a/S3b (B)
# =============================================================================
def build_stock_rom():
    a = QuartzAsm()
    a.jal(0, "main")
    emit_tx_helpers(a)

    # 128B-aligned resident RAW_SPI helpers so ZERO I-Cache misses ever corrupt a CS-held burst!
    #   raw_x8  : x11=tx8  -> sb RAW_SPI, lw x3 (8b)
    #   raw_x16 : x11=tx16 -> sh RAW_SPI, lw x3 (16b LE)
    #   raw_x32 : x11=tx32 -> sw RAW_SPI, lw x3 (32b LE, or legacy 8b when rawCsHold=0!)
    #   raw_set : x12=qcfg -> sw QSPI_CACHE_CFG
    a.align_to(128)
    a.label("raw_helpers_start")
    a.label("raw_set")
    a.sw(12, OFF_QSPI_CACHE_CFG, 10)
    a.jalr(0, 1, 0)

    a.label("raw_x8")
    a.sb(11, OFF_RAW_SPI, 10)
    a.lw(3, OFF_RAW_SPI, 10)
    a.jalr(0, 1, 0)

    a.label("raw_x16")
    a.sh(11, OFF_RAW_SPI, 10)
    a.lw(3, OFF_RAW_SPI, 10)
    a.jalr(0, 1, 0)

    a.label("raw_x32")
    a.sw(11, OFF_RAW_SPI, 10)
    a.lw(3, OFF_RAW_SPI, 10)
    a.jalr(0, 1, 0)

    # S1b unbroken 7-byte CS2# hold burst (sb+lbu + sh+lhu + sw+lw -> 56 SCK clocks, 0 CS2# glitches!)
    # Resident inside ONE 128B cache line!
    a.align_to(128)
    a.label("s1b_burst")
    a.li(12, qcfg(slowDiv=1, rawEn=1, cs2=1, cpol=0, cpha=0, csHold=1))
    a.sw(12, OFF_QSPI_CACHE_CFG, 10)
    # Byte 0 (8-bit sb + lbu readback)
    a.addi(11, 0, 0x11)
    a.sb(11, OFF_RAW_SPI, 10); a.lbu(3, OFF_RAW_SPI, 10)
    a.li(14, 0x91); a.bne(3, 14, "fail_s1b")
    # Bytes 1..2 (16-bit LE sh + lhu readback: wire 0x22, 0x33 -> RX 0xB3A2)
    a.li(11, 0x3322)
    a.sh(11, OFF_RAW_SPI, 10); a.lhu(3, OFF_RAW_SPI, 10)
    a.li(14, 0xB3A2); a.bne(3, 14, "fail_s1b")
    # Bytes 3..6 (32-bit LE sw + lw readback: wire 0x44, 0x55, 0x66, 0x77 -> RX 0xF7E6D5C4!)
    a.li(11, 0x77665544)
    a.sw(11, OFF_RAW_SPI, 10); a.lw(3, OFF_RAW_SPI, 10)
    a.li(14, 0xF7E6D5C4); a.bne(3, 14, "fail_s1b")
    # Release CS2# cleanly by clearing rawCsHold=0
    a.li(12, qcfg(slowDiv=1, rawEn=0, cs2=0, csHold=0))
    a.sw(12, OFF_QSPI_CACHE_CFG, 10)
    a.jalr(0, 1, 0)
    assert (a.pc() - a.labels["s1b_burst"]) <= 128, f"s1b_burst > 128B ({a.pc() - a.labels['s1b_burst']})"

    # S1c unbroken 3-byte CS1# CPOL=1 Mode-2 hold burst (sh+lhu + sb+lbu -> 24 SCK clocks,
    # 0 false edge & R83-H1 t_CSH >= 1 T_clk across CS1# rise when clearing cpol=0/csHold=0!)
    a.align_to(128)
    a.label("s1c_burst")
    a.li(12, qcfg(slowDiv=1, rawEn=1, cs2=0, cpol=1, cpha=0, csHold=1))
    a.sw(12, OFF_QSPI_CACHE_CFG, 10)
    a.li(11, 0xCAFE)
    a.sh(11, OFF_RAW_SPI, 10); a.lhu(3, OFF_RAW_SPI, 10)
    a.li(14, 0x5A3E); a.bne(3, 14, "fail_s1c")
    a.addi(11, 0, 0x55)
    a.sb(11, OFF_RAW_SPI, 10); a.lbu(3, OFF_RAW_SPI, 10)
    a.li(14, 0xAA); a.bne(3, 14, "fail_s1c")
    a.li(12, qcfg(slowDiv=1, rawEn=0, cs2=0, cpol=0, csHold=0))
    a.sw(12, OFF_QSPI_CACHE_CFG, 10)
    a.jalr(0, 1, 0)
    assert (a.pc() - a.labels["s1c_burst"]) <= 128, f"s1c_burst > 128B ({a.pc() - a.labels['s1c_burst']})"

    # S1e: Direct CS2# -> CS1# -> CS2# switch while keeping rawCsHold=1!
    # Hardware MUST enforce >=1 full dead-time cycle (all CS# HIGH) on EVERY CS_a -> CS_b switch!
    a.align_to(128)
    a.label("s1e_cs_switch")
    a.li(12, qcfg(slowDiv=1, rawEn=1, cs2=1, cpol=0, cpha=0, csHold=1))
    a.sw(12, OFF_QSPI_CACHE_CFG, 10)
    a.addi(11, 0, 0x42); a.sb(11, OFF_RAW_SPI, 10); a.lbu(3, OFF_RAW_SPI, 10)
    a.li(14, 0xBD); a.bne(3, 14, "fail_s1d")
    # Switch CS2# -> CS1# directly with rawCsHold=1 still set!
    a.li(12, qcfg(slowDiv=1, rawEn=1, cs2=0, cpol=0, cpha=0, csHold=1))
    a.sw(12, OFF_QSPI_CACHE_CFG, 10)
    a.addi(11, 0, 0x24); a.sb(11, OFF_RAW_SPI, 10); a.lbu(3, OFF_RAW_SPI, 10)
    a.li(14, 0xDB); a.bne(3, 14, "fail_s1d")
    # Switch CS1# -> CS2# directly with rawCsHold=1 still set!
    a.li(12, qcfg(slowDiv=1, rawEn=1, cs2=1, cpol=0, cpha=0, csHold=1))
    a.sw(12, OFF_QSPI_CACHE_CFG, 10)
    a.addi(11, 0, 0x33); a.sb(11, OFF_RAW_SPI, 10); a.lbu(3, OFF_RAW_SPI, 10)
    a.li(14, 0xCC); a.bne(3, 14, "fail_s1d")
    a.li(12, qcfg(slowDiv=1, rawEn=0, cs2=0, csHold=0))
    a.sw(12, OFF_QSPI_CACHE_CFG, 10)
    a.jalr(0, 1, 0)
    assert (a.pc() - a.labels["s1e_cs_switch"]) <= 128, "s1e_cs_switch > 128B"

    # S2 (F) resident helpers:
    #   - s2_mode0_burst: RAW_SPI CPHA=0 Mode 0 with slowDiv=0 (/2), rxLate=1!
    #   - s2_mode2_burst: RAW_SPI CPHA=0 Mode 2 (CPOL=1) with slowDiv=0 (/2), rxLate=1!
    #   - s2_cpha1_nonreg: CPHA=1 Modes 1 & 3 with slowDiv=1 (/4), rxLate=1 non-regression!
    a.align_to(128)
    a.label("s2_mode0_burst")
    a.li(12, qcfg(slowDiv=0, rawEn=1, cs2=1, cpol=0, cpha=0, rxLate=1, csHold=1))
    a.sw(12, OFF_QSPI_CACHE_CFG, 10)
    a.addi(11, 0, 0x3C)
    a.sb(11, OFF_RAW_SPI, 10); a.lbu(3, OFF_RAW_SPI, 10)
    a.li(14, 0xC3); a.bne(3, 14, "fail_s2")
    a.li(11, 0x965A)
    a.sh(11, OFF_RAW_SPI, 10); a.lhu(3, OFF_RAW_SPI, 10)
    a.li(14, 0x69A5); a.bne(3, 14, "fail_s2")
    a.li(12, qcfg(slowDiv=1, rawEn=0, cs2=0, rxLate=1, csHold=0))
    a.sw(12, OFF_QSPI_CACHE_CFG, 10)
    a.jalr(0, 1, 0)
    assert (a.pc() - a.labels["s2_mode0_burst"]) <= 128, "s2_mode0_burst > 128B"

    a.align_to(128)
    a.label("s2_mode2_burst")
    a.li(12, qcfg(slowDiv=0, rawEn=1, cs2=1, cpol=1, cpha=0, rxLate=1, csHold=1))
    a.sw(12, OFF_QSPI_CACHE_CFG, 10)
    a.addi(11, 0, 0xA5)
    a.sb(11, OFF_RAW_SPI, 10); a.lbu(3, OFF_RAW_SPI, 10)
    a.li(14, 0x5A); a.bne(3, 14, "fail_s2")
    a.li(11, 0x12345678)
    a.sw(11, OFF_RAW_SPI, 10); a.lw(3, OFF_RAW_SPI, 10)
    a.li(14, 0x87654321); a.bne(3, 14, "fail_s2")
    a.li(12, qcfg(slowDiv=1, rawEn=0, cs2=0, cpol=0, rxLate=1, csHold=0))
    a.sw(12, OFF_QSPI_CACHE_CFG, 10)
    a.jalr(0, 1, 0)
    assert (a.pc() - a.labels["s2_mode2_burst"]) <= 128, "s2_mode2_burst > 128B"

    a.align_to(128)
    a.label("s2_cpha1_nonreg")
    # Mode 1 (CPOL=0, CPHA=1), slowDiv=1, rxLate=1
    a.li(12, qcfg(slowDiv=1, rawEn=1, cs2=1, cpol=0, cpha=1, rxLate=1, csHold=0))
    a.sw(12, OFF_QSPI_CACHE_CFG, 10)
    a.addi(11, 0, 0xB4); a.sw(11, OFF_RAW_SPI, 10); a.lbu(3, OFF_RAW_SPI, 10)
    a.li(14, 0x4B); a.bne(3, 14, "fail_s2")
    # Mode 3 (CPOL=1, CPHA=1), slowDiv=1, rxLate=1 (+ t_CSH release check!)
    a.li(12, qcfg(slowDiv=1, rawEn=1, cs2=1, cpol=1, cpha=1, rxLate=1, csHold=0))
    a.sw(12, OFF_QSPI_CACHE_CFG, 10)
    a.addi(11, 0, 0xD2); a.sw(11, OFF_RAW_SPI, 10); a.lbu(3, OFF_RAW_SPI, 10)
    a.li(14, 0x2D); a.bne(3, 14, "fail_s2")
    a.li(12, qcfg(slowDiv=1, rawEn=0, cs2=0, cpol=0, cpha=0, rxLate=1, csHold=0))
    a.sw(12, OFF_QSPI_CACHE_CFG, 10)
    a.jalr(0, 1, 0)
    assert (a.pc() - a.labels["s2_cpha1_nonreg"]) <= 128, "s2_cpha1_nonreg > 128B"

    # =========================================================================
    # MAIN (`bootPort = 2'b00`)
    # =========================================================================
    a.align_to(128)
    a.label("main")
    a.li(10, MMIO_BASE)
    a.li(9, DTCM_BASE)

    # Enable UART TX on uo_out[4] (uoFunc=1), verify bootPort == 2'b00
    a.li(5, iocfg(uoFunc=1))
    a.sw(5, OFF_IO_CFG, 10)
    a.lw(6, OFF_IO_CFG, 10)
    a.srli(6, 6, 19); a.andi(6, 6, 3); a.bne(6, 0, "fail_boot")

    # -------------------------------------------------------------------------
    # S1a: Legacy rawCsHold=0 compat (`sw` sends 8-bit RAW_SPI, CS2# toggles each byte!)
    # -------------------------------------------------------------------------
    a.addi(11, 0, 0xA1); a.jal(1, "tx_byte"); a.addi(20, 0, 0x4)
    a.li(12, qcfg(slowDiv=1, rawEn=1, cs2=1, cpol=0, cpha=0, csHold=0))
    a.jal(1, "raw_set")
    a.li(11, 0xAABBCCA1)            # legacy sw only shifts low byte 0xA1!
    a.jal(1, "raw_x32")
    a.li(14, 0xD1); a.bne(3, 14, "fail_s1a")
    a.li(11, 0x112233B2)            # legacy sw only shifts low byte 0xB2!
    a.jal(1, "raw_x32")
    a.li(14, 0xE2); a.bne(3, 14, "fail_s1a")
    a.li(12, qcfg(slowDiv=1, rawEn=0, csHold=0))
    a.jal(1, "raw_set")

    # -------------------------------------------------------------------------
    # S1b: rawCsHold=1 unbroken 7-byte CS2# frame (sb + sh + sw)
    # -------------------------------------------------------------------------
    a.addi(11, 0, 0xA2); a.jal(1, "tx_byte"); a.addi(20, 0, 0x4)
    a.jal(1, "s1b_burst")

    # -------------------------------------------------------------------------
    # S1c: rawCsHold=1 unbroken 3-byte CS1# CPOL=1 Mode-2 frame (sh + sb, 0 false edge!)
    # -------------------------------------------------------------------------
    a.addi(11, 0, 0xA3); a.jal(1, "tx_byte"); a.addi(20, 0, 0x4)
    a.jal(1, "s1c_burst")

    # -------------------------------------------------------------------------
    # S1d: Unexpected cold I-Cache Flash miss while rawCsHold=1 (CS2# AND CS1#!)
    #      Keep rawCsHold launch -> cold jal in ONE 128B line (no early miss!)
    # -------------------------------------------------------------------------
    if (a.pc() % 128) > 48:
        a.align_to(128)
    pc_s1d = a.pc()
    a.addi(11, 0, 0xA4); a.jal(1, "tx_byte"); a.addi(20, 0, 0x4)
    # 1) Hold CS2# LOW, then jump to COLD never-fetched line `cold_miss_cs2` (0xB00)!
    a.li(12, qcfg(slowDiv=1, rawEn=1, cs2=1, cpol=0, cpha=0, csHold=1))
    a.sw(12, OFF_QSPI_CACHE_CFG, 10)
    a.addi(11, 0, 0x88); a.sb(11, OFF_RAW_SPI, 10); a.lw(3, OFF_RAW_SPI, 10)
    a.li(14, 0x77); a.bne(3, 14, "fail_s1d")
    a.jal(1, "cold_miss_cs2")       # UNEXPECTED COLD I-CACHE MISS while CS2# held LOW!
    a.li(14, 0x5D1); a.bne(5, 14, "fail_s1d")
    a.li(12, qcfg(slowDiv=1, rawEn=0, cs2=0, csHold=0))
    a.sw(12, OFF_QSPI_CACHE_CFG, 10)
    assert (pc_s1d // 128) == ((a.pc() - 4) // 128), "S1d-CS2 crossed 128B line"

    if (a.pc() % 128) > 48:
        a.align_to(128)
    pc_s1d2 = a.pc()
    # 2) Hold CS1# LOW, then jump to COLD never-fetched line `cold_miss_cs1` (0xC00)!
    a.addi(11, 0, 0xA5); a.jal(1, "tx_byte"); a.addi(20, 0, 0x4)
    a.li(12, qcfg(slowDiv=1, rawEn=1, cs2=0, cpol=0, cpha=0, csHold=1))
    a.sw(12, OFF_QSPI_CACHE_CFG, 10)
    a.addi(11, 0, 0x99); a.sb(11, OFF_RAW_SPI, 10); a.lw(3, OFF_RAW_SPI, 10)
    a.li(14, 0x66); a.bne(3, 14, "fail_s1d")
    a.jal(1, "cold_miss_cs1")       # UNEXPECTED COLD I-CACHE MISS while CS1# held LOW!
    a.li(14, 0x5D2); a.bne(5, 14, "fail_s1d")
    a.li(12, qcfg(slowDiv=1, rawEn=0, cs2=0, csHold=0))
    a.sw(12, OFF_QSPI_CACHE_CFG, 10)
    assert (pc_s1d2 // 128) == ((a.pc() - 4) // 128), "S1d-CS1 crossed 128B line"

    a.addi(11, 0, 0xA8); a.jal(1, "tx_byte"); a.addi(20, 0, 0x4)
    a.jal(1, "s1e_cs_switch")       # CS2# -> CS1# -> CS2# switch under rawCsHold=1!

    a.addi(11, 0, 0x01); a.jal(1, "tx_byte")  # S1 PASSED!

    # -------------------------------------------------------------------------
    # S2 (F): RAW_SPI CPHA=0 Modes 0 & 2 (/2, rxLate=1) + CPHA=1 Modes 1 & 3 non-reg!
    # -------------------------------------------------------------------------
    a.addi(11, 0, 0xA6); a.jal(1, "tx_byte"); a.addi(20, 0, 0x4)
    a.jal(1, "s2_mode0_burst")
    a.addi(11, 0, 0xA7); a.jal(1, "tx_byte"); a.addi(20, 0, 0x4)
    a.jal(1, "s2_mode2_burst")
    a.addi(11, 0, 0xA9); a.jal(1, "tx_byte"); a.addi(20, 0, 0x4)
    a.jal(1, "s2_cpha1_nonreg")     # CPHA=1 Modes 1 & 3 + rxLate=1 non-regression!
    a.addi(11, 0, 0x02); a.jal(1, "tx_byte"); a.addi(20, 0, 0x4)  # S2 PASSED! (flush before S3a!)

    # -------------------------------------------------------------------------
    # S3a/S3b (B): bootPort == 00 freeing uio[7:6] via BIO-Light + QSPI override + T4 lock!
    # Keep S3a B1/B2 inside ONE 128B line so Flash CS0# is 100% IDLE (uio_oe[5:0]==6'b001001)!
    # -------------------------------------------------------------------------
    if (a.pc() % 128) > 48:
        a.align_to(128)
    pc_s3a = a.pc()
    # Request uioBioEn=0xFF & bioDir=0xFF -> hardware MUST allow uio[7:6] & T4-lock uio[5:0]!
    a.li(5, iocfg(uoFunc=1, uioBioEn=0xFF, bioInSrc=1))
    a.sw(5, OFF_IO_CFG, 10)
    a.addi(25, 0, 0xFF)             # bioMask = 0xFF
    a.addi(21, 0, 0x80)             # preset bioOut=0x80 BEFORE enabling bioDir (no 00 glitch!)
    a.addi(24, 0, 0xFF)             # bioDir = 0xFF (requests all 8; T4 MUST lock [5:0]!)
    a.addi(11, 0, 0xB1); a.jal(1, "tx_byte"); a.addi(20, 0, 0x4)

    a.addi(21, 0, 0x40)             # uio[7]=0, uio[6]=1
    a.addi(11, 0, 0xB2); a.jal(1, "tx_byte"); a.addi(20, 0, 0x4)
    assert (pc_s3a // 128) == ((a.pc() - 4) // 128), "S3a B1/B2 crossed 128B line"

    # Switch uio[7:6] to input (bioDir=0x00) and read back TB-driven patterns (0x40, then 0x80)!
    a.addi(24, 0, 0x00)
    a.addi(11, 0, 0xB3); a.jal(1, "tx_byte"); a.addi(20, 0, 0x4)  # TB drives uio_in[7:6]=2'b01
    a.addi(5, 0, 12)
    a.label("s3_w1"); a.addi(5, 5, -1); a.bne(5, 0, "s3_w1")
    a.addi(6, 21, 0); a.andi(6, 6, 0xC0); a.li(14, 0x40); a.bne(6, 14, "fail_s3")

    a.addi(11, 0, 0xB4); a.jal(1, "tx_byte"); a.addi(20, 0, 0x4)  # TB drives uio_in[7:6]=2'b10
    a.addi(5, 0, 12)
    a.label("s3_w2"); a.addi(5, 5, -1); a.bne(5, 0, "s3_w2")
    a.addi(6, 21, 0); a.andi(6, 6, 0xC0); a.li(14, 0x80); a.bne(6, 14, "fail_s3")

    # S3b: BIO actively driving uio[7:6] = 2'b11 HIGH -> QSPI RAW_SPI CS2# & CS1# MUST override!
    a.addi(24, 0, 0xC0); a.addi(21, 0, 0xC0)
    a.addi(11, 0, 0xB5); a.jal(1, "tx_byte"); a.addi(20, 0, 0x4)
    a.li(12, qcfg(slowDiv=1, rawEn=1, cs2=1, cpol=0, cpha=0, csHold=0))
    a.jal(1, "raw_set")
    a.addi(11, 0, 0x55); a.jal(1, "raw_x32")
    a.li(14, 0xAA); a.bne(3, 14, "fail_s3")
    a.li(12, qcfg(slowDiv=1, rawEn=1, cs2=0, cpol=0, cpha=0, csHold=0))
    a.jal(1, "raw_set")
    a.addi(11, 0, 0x69); a.jal(1, "raw_x32")
    a.li(14, 0x96); a.bne(3, 14, "fail_s3")
    a.li(12, qcfg(slowDiv=1, rawEn=0, csHold=0))
    a.jal(1, "raw_set")

    a.addi(11, 0, 0x03); a.jal(1, "tx_byte")  # S3a/S3b PASSED!
    a.addi(11, 0, 0xAA); a.jal(1, "tx_byte")  # ALL STOCK PASS-5D SCENARIOS PASSED!
    a.addi(20, 0, 0x4)
    a.illegal_halt()

    for code, lbl in enumerate(["fail_boot", "fail_s1a", "fail_s1b", "fail_s1c", "fail_s1d", "fail_s2", "fail_s3"], 1):
        a.label(lbl)
        a.addi(11, 0, 0xF0 | code); a.jal(0, "fail_tail")

    # Cold never-fetched Flash lines for S1d unexpected I-Cache misses while rawCsHold=1!
    assert a.pc() <= 0xB00, f"stock ROM PC {a.pc():#x} > 0xB00"
    a.pad_to(0xB00)
    a.label("cold_miss_cs2")
    a.li(5, 0x5D1)
    a.jalr(0, 1, 0)

    a.pad_to(0xC00)
    a.label("cold_miss_cs1")
    a.li(5, 0x5D2)
    a.jalr(0, 1, 0)

    return a.to_byte_hex(4096)


# =============================================================================
# 2. `pass5d_safeboot.hex` (`bootPort = 2'b11`): Scenario S3c (Safe-Boot locks ALL uio[7:0]!)
# =============================================================================
def build_safeboot_rom():
    a = QuartzAsm()
    a.jal(0, "main")
    emit_tx_helpers(a)

    a.label("main")
    a.li(10, MMIO_BASE)
    # Confirm bootPort == 2'b11 and try to enable BIO on uio[7:6] (MUST be blocked!)
    a.li(5, iocfg(uoFunc=1, uioBioEn=0xFF, bioInSrc=1))
    a.sw(5, OFF_IO_CFG, 10)
    a.lw(6, OFF_IO_CFG, 10)
    a.srli(6, 6, 19); a.andi(6, 6, 3); a.addi(14, 0, 3); a.bne(6, 14, "fail_sb")

    a.addi(25, 0, 0xFF)
    a.addi(24, 0, 0xFF)             # try driving all uio[7:0]
    a.addi(21, 0, 0x00)             # try pulling uio[7:6] LOW -> MUST be ignored in Safe-Boot!
    a.addi(11, 0, 0xB9); a.jal(1, "tx_byte"); a.addi(20, 0, 0x4)
    a.addi(11, 0, 0xAA); a.jal(1, "tx_byte"); a.addi(20, 0, 0x4)
    a.illegal_halt()

    a.label("fail_sb")
    a.addi(11, 0, 0xF9); a.jal(0, "fail_tail")

    return a.to_byte_hex(4096)


# =============================================================================
# 3. `pass5d_biopio.hex` (`bootPort = 2'b10`): Scenarios S4 (C), S5 (D0), S6 (D1)
# =============================================================================
def build_biopio_rom():
    a = QuartzAsm()
    a.jal(0, "main")
    emit_tx_helpers(a)

    # 128B-aligned S4b 1-cycle toggle burst on bioOut[10:9] (uo_out[7:6])!
    a.align_to(128)
    a.label("s4b_fast_burst")
    a.addi(22, 0, 0x600)            # uo_out[7:6] = 11 (1-cyc!)
    a.addi(23, 0, 0x1FF)            # uo_out[7:6] = 00 (1-cyc!)
    a.addi(22, 0, 0x600)            # uo_out[7:6] = 11 (1-cyc!)
    a.addi(23, 0, 0x1FF)            # uo_out[7:6] = 00 (1-cyc!)
    a.addi(22, 0, 0x400)            # uo_out[7:6] = 10 (1-cyc!)
    a.addi(23, 0, 0x1FF)            # uo_out[7:6] = 00 (1-cyc!)
    a.jalr(0, 1, 0)

    a.align_to(128)
    a.label("main")
    a.li(10, MMIO_BASE)
    # Confirm bootPort == 2'b10
    a.li(5, iocfg(uoFunc=1, uioBioEn=0xFF, bioInSrc=1, bio9En=1, bioHiEn=0))
    a.sw(5, OFF_IO_CFG, 10)
    a.lw(6, OFF_IO_CFG, 10)
    a.srli(6, 6, 19); a.andi(6, 6, 3); a.addi(14, 0, 2); a.bne(6, 14, "fail_boot")

    # =========================================================================
    # S4 (C): IO_CFG[27] = bioHiEn + unmasked bioOut[10:9] + dacPwmEn/adcFbEn priority!
    # =========================================================================
    # S4a: bioHiEn=0 with bio9En=1 -> uo_out[7:6] MUST follow legacy bioOut[7:6]!
    a.addi(25, 0, 0xFF)             # bioMask = 0xFF
    a.addi(24, 0, 0xC0)             # drive uio_out[7:6]
    a.addi(21, 0, 0x180)            # bioOut[8]=1 (uo[5]=1), bioOut[7:6]=2'b10 (uo[7:6]=10, uio[7:6]=10)
    a.addi(22, 0, 0x200)            # set bioOut[10:9]=2'b01 (MUST be ignored while bioHiEn=0!)
    a.addi(11, 0, 0xC1); a.jal(1, "tx_byte"); a.addi(20, 0, 0x4)  # TB checks uo_out[7:5]==3'b101!

    # S4b: bioHiEn=1 + bioMask=0x00 -> x21/x22/x23 toggle uo_out[7:6] unmasked, uio_out[7:6] UNCHANGED!
    a.addi(25, 0, 0x00)             # bioMask = 0x00 (masks ALL bioOut[7:0]!)
    a.li(5, iocfg(uoFunc=1, uioBioEn=0xFF, bioInSrc=1, bio9En=1, bioHiEn=1))
    a.sw(5, OFF_IO_CFG, 10)
    a.lw(6, OFF_IO_CFG, 10)
    a.srli(6, 6, 27); a.andi(6, 6, 1); a.beq(6, 0, "fail_s4")  # verify IO_CFG[27] readback == 1!

    a.addi(21, 0, 0x200)            # bioOut[10:8]=3'b010 -> uo_out[7:5]=3'b010; uio_out[7:6] STILL 2'b10!
    # Software readback via x22 & x23 confirms 11-bit bioOut[10:0] == 0x280 ([10:9]==0x200)!
    a.addi(6, 22, 0); a.li(14, 0x280); a.bne(6, 14, "fail_s4")
    a.addi(6, 23, 0); a.bne(6, 14, "fail_s4")
    a.addi(11, 0, 0xC2); a.jal(1, "tx_byte"); a.addi(20, 0, 0x4)

    a.addi(22, 0, 0x400)            # SET bioOut[10]=1 -> uo_out[7:5]=3'b110; bioOut[10:0]==0x680!
    a.addi(6, 22, 0); a.li(14, 0x680); a.bne(6, 14, "fail_s4")
    a.addi(6, 23, 0); a.bne(6, 14, "fail_s4")
    a.addi(11, 0, 0xC3); a.jal(1, "tx_byte"); a.addi(20, 0, 0x4)

    a.addi(23, 0, 0x5FF)            # AND-clear bioOut[9]=0 -> uo_out[7:5]=3'b100; bioOut[10:0]==0x480!
    a.addi(6, 22, 0); a.li(14, 0x480); a.bne(6, 14, "fail_s4")
    a.addi(6, 23, 0); a.bne(6, 14, "fail_s4")
    a.addi(11, 0, 0xC4); a.jal(1, "tx_byte"); a.addi(20, 0, 0x4)

    # 1-cycle toggle burst check (single 128B cache line)
    a.addi(11, 0, 0xC5); a.jal(1, "tx_byte"); a.addi(20, 0, 0x4)
    a.jal(1, "s4b_fast_burst")

    # S4c: dacPwmEn & adcFbEn top priority over bioHiEn=1 (with bioOut[10:9]=2'b00)!
    a.addi(21, 0, 0x000)            # bioOut[10:9] = 2'b00
    a.li(5, (1 << 12) | (1 << 10) | 0x3FF)  # DAC en=1, mode=1 (PWM), level=0x3FF -> 100% HIGH!
    a.sw(5, OFF_DAC_CFG, 10)
    a.li(5, (2 << 3) | 1)           # ADC pinSel=2 (ui_in[2]=0 -> adcFbOut=1!), divSel=0 (/8), go=1
    a.sw(5, OFF_ADC_CFG_RES, 10)
    a.li(5, iocfg(uoFunc=1, uioBioEn=0xFF, bioInSrc=1, bio9En=1, bioHiEn=1, dacPwmEn=1, adcFbEn=1))
    a.sw(5, OFF_IO_CFG, 10)
    a.addi(5, 0, 20)
    a.label("s4c_w"); a.addi(5, 5, -1); a.bne(5, 0, "s4c_w")
    a.addi(11, 0, 0xC6); a.jal(1, "tx_byte"); a.addi(20, 0, 0x4)  # TB checks uo_out[7:6]==2'b11!
    # Disable DAC/ADC priority -> uo_out[7:6] MUST immediately revert to bioOut[10:9]==2'b00!
    a.sw(0, OFF_ADC_CFG_RES, 10)    # go=0 abort ADC!
    a.sw(0, OFF_DAC_CFG, 10)
    a.li(5, iocfg(uoFunc=1, uioBioEn=0xFF, bioInSrc=1, bio9En=1, bioHiEn=1, dacPwmEn=0, adcFbEn=0))
    a.sw(5, OFF_IO_CFG, 10)
    a.addi(11, 0, 0xC7); a.jal(1, "tx_byte"); a.addi(20, 0, 0x4)  # TB checks uo_out[7:6]==2'b00!

    a.addi(11, 0, 0x04); a.jal(1, "tx_byte")  # S4 PASSED!

    # =========================================================================
    # S5 (D0): `qwait 0xF` (`WAIT_UIO_HIGH`) + timer deadline escape!
    # =========================================================================
    a.addi(24, 0, 0x00)             # all uio input
    a.addi(25, 0, 0x08)             # bioMask = 0x08 (ONLY bit 3 unmasked!)
    a.li(5, (1 << 3)); a.sw(5, OFF_WFE_CFG, 10); a.sw(0, OFF_WFE_CFG, 10)
    a.li(5, 0xFF); a.sw(5, OFF_EXTI_PEND, 10)

    # S5a: TB drives uio_in = 0xF7 (bit 3 LOW, other 7 bits HIGH!) for 100 cyc, then 0xFF!
    if (a.pc() % 128) > 80:
        a.align_to(128)
    pc_s5a = a.pc()
    a.addi(11, 0, 0xD1); a.jal(1, "tx_byte"); a.addi(20, 0, 0x4)
    a.addi(5, 0, 12)
    a.label("s5a_settle"); a.addi(5, 5, -1); a.bne(5, 0, "s5a_settle")
    a.addi(7, 20, 0); a.addi(20, 0, 0xF); a.addi(8, 20, 0)  # WAIT_UIO_HIGH!
    assert (pc_s5a // 128) == ((a.pc() - 4) // 128), "S5a crossed 128B line"
    a.sub(7, 8, 7); a.addi(14, 0, 35); a.bltu(7, 14, "fail_s5")
    a.addi(6, 21, 0); a.andi(6, 6, 0x08); a.beq(6, 0, "fail_s5")

    # S5b: TB holds uio_in = 0xF7 LOW -> timer deadline escape MUST break qwait 0xF!
    if (a.pc() % 128) > 64:
        a.align_to(128)
    pc_s5b = a.pc()
    a.addi(11, 0, 0xD2); a.jal(1, "tx_byte"); a.addi(20, 0, 0x4)
    a.addi(5, 0, 12)
    a.label("s5b_settle"); a.addi(5, 5, -1); a.bne(5, 0, "s5b_settle")
    a.lw(5, OFF_CYCLE_CNT, 10); a.addi(5, 5, 80); a.sw(5, OFF_WFE_TARGET, 10)
    a.li(5, (1 << 3) | (1 << 1)); a.sw(5, OFF_WFE_CFG, 10)
    a.li(5, (1 << 1));            a.sw(5, OFF_WFE_CFG, 10)
    a.addi(20, 0, 0xF)              # WAIT_UIO_HIGH -> escapes via timer deadline!
    assert (pc_s5b // 128) == ((a.pc() - 4) // 128), "S5b crossed 128B line"
    a.lw(6, OFF_WFE_CFG, 10); a.andi(6, 6, 0x02); a.beq(6, 0, "fail_s5")  # wakeCause[0]==1!
    a.addi(6, 21, 0); a.andi(6, 6, 0x08); a.bne(6, 0, "fail_s5")          # pin still LOW!
    a.addi(11, 0, 0xD3); a.jal(1, "tx_byte"); a.addi(20, 0, 0x4)  # TB restores uio_in=0xFF
    a.li(5, (1 << 3)); a.sw(5, OFF_WFE_CFG, 10); a.sw(0, OFF_WFE_CFG, 10)

    a.addi(11, 0, 0x05); a.jal(1, "tx_byte")  # S5 PASSED!

    # =========================================================================
    # S6 (D1): IO_CFG[26] = edgeSrcUio (`0`=legacy ui_in; `1`=uio_in for 0x3, 0xB, WFI!)
    # =========================================================================
    # S6a: edgeSrcUio=0 legacy compat (ignore uio_in[3] edge, wake on ui_in[3] rising edge!)
    a.li(5, iocfg(uoFunc=1, uioBioEn=0xFF, bioInSrc=1, bio9En=1, edgeSrcUio=0))
    a.sw(5, OFF_IO_CFG, 10)
    if (a.pc() % 128) > 84:
        a.align_to(128)
    pc_s6a = a.pc()
    a.li(5, (0x08 << 4) | (1 << 3)); a.sw(5, OFF_WFE_CFG, 10)
    a.li(5, (0x08 << 4));            a.sw(5, OFF_WFE_CFG, 10)
    a.addi(11, 0, 0xE1); a.jal(1, "tx_byte"); a.addi(20, 0, 0x4)
    a.addi(7, 20, 0); a.addi(20, 0, 0xB); a.addi(8, 20, 0)  # WAIT_UI_RISE on ui_in[3]
    assert (pc_s6a // 128) == ((a.pc() - 4) // 128), "S6a crossed 128B line"
    a.sub(7, 8, 7); a.addi(14, 0, 50); a.bltu(7, 14, "fail_s6a")

    # S6b: edgeSrcUio=1 -> verify IO_CFG[26]==1, qwait 0x3 (WAIT_UIO_EDGE), qwait 0xB (WAIT_UIO_RISE)!
    a.li(5, iocfg(uoFunc=1, uioBioEn=0xFF, bioInSrc=1, bio9En=1, edgeSrcUio=1, uioWakeEn=0))
    a.sw(5, OFF_IO_CFG, 10)
    a.lw(6, OFF_IO_CFG, 10)
    a.srli(6, 6, 26); a.andi(6, 6, 1); a.beq(6, 0, "fail_s6b")  # verify IO_CFG[26] readback == 1!
    a.addi(5, 0, 8)
    a.label("s6_sw_settle"); a.addi(5, 5, -1); a.bne(5, 0, "s6_sw_settle")

    # qwait 0x3 (WAIT_UIO_EDGE on uio_in[4] falling edge, ignoring ui_in[4]!)
    if (a.pc() % 128) > 84:
        a.align_to(128)
    pc_s6b1 = a.pc()
    a.li(5, (0x10 << 4) | (1 << 3)); a.sw(5, OFF_WFE_CFG, 10)
    a.li(5, (0x10 << 4));            a.sw(5, OFF_WFE_CFG, 10)
    a.addi(11, 0, 0xE2); a.jal(1, "tx_byte"); a.addi(20, 0, 0x4)
    a.addi(7, 20, 0); a.addi(20, 0, 0x3); a.addi(8, 20, 0)  # WAIT_UIO_EDGE!
    assert (pc_s6b1 // 128) == ((a.pc() - 4) // 128), "S6b1 crossed 128B line"
    a.sub(7, 8, 7); a.addi(14, 0, 45); a.bltu(7, 14, "fail_s6b")
    a.addi(6, 21, 0); a.andi(6, 6, 0x10); a.bne(6, 0, "fail_s6b")

    # qwait 0xB (WAIT_UIO_RISE on uio_in[4] rising edge, ignoring ui_in[4]!)
    if (a.pc() % 128) > 84:
        a.align_to(128)
    pc_s6b2 = a.pc()
    a.li(5, (0x10 << 4) | (1 << 3)); a.sw(5, OFF_WFE_CFG, 10)
    a.li(5, (0x10 << 4));            a.sw(5, OFF_WFE_CFG, 10)
    a.addi(11, 0, 0xE3); a.jal(1, "tx_byte"); a.addi(20, 0, 0x4)
    a.addi(7, 20, 0); a.addi(20, 0, 0xB); a.addi(8, 20, 0)  # WAIT_UIO_RISE!
    assert (pc_s6b2 // 128) == ((a.pc() - 4) // 128), "S6b2 crossed 128B line"
    a.sub(7, 8, 7); a.addi(14, 0, 45); a.bltu(7, 14, "fail_s6b")
    a.addi(6, 21, 0); a.andi(6, 6, 0x10); a.beq(6, 0, "fail_s6b")

    # S6c: Deep WFI AON wake on SHORT 2-cycle uio_in[5] rising/any-edge pulse (uioWakeEn=0!)
    # Non-vacuous sleep check: inline UART write (zero jal tx_byte Set-0 eviction!)
    # and assert x20 delta across a.wfi() >= 45 cycles!
    a.addi(11, 0, 0xE4); a.jal(1, "tx_byte"); a.addi(20, 0, 0x4)  # TB drives uio_in[5]=0 LOW first!
    a.addi(5, 0, 12)
    a.label("s6c_settle"); a.addi(5, 5, -1); a.bne(5, 0, "s6c_settle")
    if (a.pc() % 128) > 76:
        a.align_to(128)
    pc_s6c = a.pc()
    a.li(5, (0x20 << 4) | (1 << 3)); a.sw(5, OFF_WFE_CFG, 10)
    a.li(5, (0x20 << 4));            a.sw(5, OFF_WFE_CFG, 10)  # wakePinMask = bit 5, uioWakeEn = 0!
    a.addi(11, 0, 0xE5); a.addi(20, 0, 0x4); a.sw(11, OFF_UART_DATA, 10); a.addi(20, 0, 0x4)
    a.addi(7, 20, 0)                # t0 = cycleCnt before WFI
    a.wfi()
    a.addi(8, 20, 0)                # t1 = cycleCnt after WFI wake
    assert (pc_s6c // 128) == ((a.pc() - 4) // 128), "S6c crossed 128B line"
    a.sub(7, 8, 7); a.addi(14, 0, 45); a.bltu(7, 14, "fail_s6c")  # non-vacuous >=45 cyc deep sleep!
    a.lw(6, OFF_WFE_CFG, 10); a.andi(6, 6, 0x04); a.beq(6, 0, "fail_s6c")  # wakeCause[1] == 1!

    a.addi(11, 0, 0x06); a.jal(1, "tx_byte")  # S6 PASSED!
    a.addi(11, 0, 0xAA); a.jal(1, "tx_byte")  # ALL BIOPIO PASS-5D SCENARIOS PASSED!
    a.addi(20, 0, 0x4)
    a.illegal_halt()

    for code, lbl in enumerate(["fail_boot", "fail_s4", "fail_s5", "fail_s6a", "fail_s6b", "fail_s6c"], 1):
        a.label(lbl)
        a.addi(11, 0, 0xF0 | code); a.jal(0, "fail_tail")

    return a.to_byte_hex(4096)


def main():
    ap = argparse.ArgumentParser(description="Generate Pass-5D verification firmware hex files")
    ap.add_argument("--out-dir", required=True)
    args = ap.parse_args()
    out_dir = Path(args.out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    for name, fn in [
        ("pass5d_stock.hex", build_stock_rom),
        ("pass5d_safeboot.hex", build_safeboot_rom),
        ("pass5d_biopio.hex", build_biopio_rom),
    ]:
        (out_dir / name).write_text(fn())
        print(f"Wrote {out_dir / name}", flush=True)


if __name__ == "__main__":
    main()
