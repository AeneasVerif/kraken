#!/usr/bin/env python3
"""
Hardened Pass-5BC `BIO-PIO / EXTI + EXTI_PEND[7:0] + qwaitClr + AON 2-cyc Pulse + W1C + Fault-WFI`
External-Pin Verification Firmware Generator (`gen_biopio_hard_fw.py`).
"""
import argparse
import sys
from pathlib import Path

TOOLS_DIR = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(TOOLS_DIR))
from gen_firmware_harvard import (
    QuartzAsm, MMIO_BASE, DTCM_BASE,
    OFF_UART_DATA, OFF_CYCLE_CNT,
    OFF_WFE_CFG, OFF_WFE_TARGET, OFF_QSPI_CACHE_CFG, OFF_IO_CFG,
    c_nop,
)

OFF_EXTI_PEND = 0x38


def io_cfg(uoFunc=1, uioBioEn=0xFF, bioInSrc=0, bio9En=0, uioIrqEn=0, uioWakeEn=0):
    return (
        (uoFunc & 3) | (4 << 3) | (5 << 6)
        | ((uioBioEn & 0xFF) << 9)
        | ((bioInSrc & 1) << 17)
        | ((bio9En & 1) << 23)
        | ((uioIrqEn & 1) << 24)
        | ((uioWakeEn & 1) << 25)
    )


def build_biopio_hard_rom():
    a = QuartzAsm()

    def tx_reg(r):
        a.addi(20, 0, 0x4)
        a.sw(r, OFF_UART_DATA, 10)

    def tx_imm(val):
        a.addi(11, 0, val & 0xFF)
        tx_reg(11)

    def fail(code):
        a.li(11, 0xF0 | (code & 0x0F))
        tx_reg(11)
        a.addi(20, 0, 0x4)
        a.illegal_halt()

    a.li(10, MMIO_BASE)
    a.li(9, DTCM_BASE)

    # Verify bootPort == 2'b10 and reserved IO_CFG[22:21] == 0
    a.lw(5, OFF_IO_CFG, 10)
    a.srli(6, 5, 19); a.andi(6, 6, 0xF); a.li(14, 2); a.bne(6, 14, "fail_boot")

    a.li(5, io_cfg(uoFunc=1, uioBioEn=0xFF, bioInSrc=0, bio9En=0))
    a.sw(5, OFF_IO_CFG, 10)
    a.lw(6, OFF_IO_CFG, 10)
    a.li(14, io_cfg(uoFunc=1, uioBioEn=0xFF, bioInSrc=0, bio9En=0) | (2 << 19))
    a.bne(6, 14, "fail_iocfg")

    # SCENARIO 1: BIO-9 (bio9En=0 compat + bio9En=1 1-cycle BCLK on uo_out[5])
    a.addi(25, 0, 0xFF); a.addi(21, 0, 0x00)
    a.addi(25, 0, 0x00); a.addi(21, 0, 0x120)
    a.addi(5, 22, 0); a.li(14, 0x100); a.bne(5, 14, "fail_s1")
    tx_imm(0xB0); a.addi(20, 0, 0x4)

    a.li(5, io_cfg(uoFunc=1, uioBioEn=0xFF, bioInSrc=0, bio9En=1))
    a.sw(5, OFF_IO_CFG, 10)
    a.addi(25, 0, 0x40)

    a.align_to(128)
    a.addi(7, 0, 0)
    a.label("s1_loop")
    a.addi(25, 0, 0x40); a.addi(22, 0, 0x100)
    a.beq(7, 0, "s1_burst")
    a.addi(22, 0, 0x40)
    a.label("s1_burst")
    a.addi(25, 0, 0x00)
    a.addi(23, 0, 0x0FF); a.addi(22, 0, 0x100); a.addi(21, 0, 0x000)
    a.addi(21, 0, 0x100); a.addi(23, 0, 0x0FF)
    a.addi(25, 0, 0x40); a.addi(23, 0, 0x1BF)
    a.addi(7, 7, 1); a.addi(14, 0, 2); a.bne(7, 14, "s1_loop")

    a.addi(5, 25, 0); a.li(14, 0x40); a.bne(5, 14, "fail_s1")
    a.addi(5, 22, 0); a.bne(5, 0, "fail_s1")
    tx_imm(0x01)

    # SCENARIO 2: Atomic x21[23:0] Read (extiPend ++ uiSync2 ++ pinBioIn)
    a.addi(25, 0, 0xFF)
    a.li(5, 0xFF); a.sw(5, OFF_EXTI_PEND, 10)
    tx_imm(0xC2); a.addi(20, 0, 0x4)
    a.addi(5, 0, 16)
    a.label("s2_w1"); a.addi(5, 5, -1); a.bne(5, 0, "s2_w1")
    a.addi(5, 21, 0); a.li(14, 0xFFFEFE); a.and_(5, 5, 14)
    a.li(14, 0x005A8A8A); a.bne(5, 14, "fail_s2")

    a.li(5, io_cfg(uoFunc=1, uioBioEn=0xFF, bioInSrc=1, bio9En=1))
    a.sw(5, OFF_IO_CFG, 10)
    tx_imm(0xC3); a.addi(20, 0, 0x4)
    a.addi(5, 0, 16)
    a.label("s2_w2"); a.addi(5, 5, -1); a.bne(5, 0, "s2_w2")
    a.addi(5, 21, 0); a.li(14, 0xFFFEFF); a.and_(5, 5, 14)
    a.li(14, 0x005A8AFF); a.bne(5, 14, "fail_s2")
    a.li(5, 0xFF); a.sw(5, OFF_EXTI_PEND, 10)
    a.lw(6, OFF_EXTI_PEND, 10); a.bne(6, 0, "fail_s2")
    tx_imm(0x02)

    # SCENARIO 3: EXTI Freeze Across 8-Cycle M8Slim MUL + Zbb CTZ/CPOP + IRQ
    a.sw(0, 0, 9)
    a.li(5, 0xB01); a.csrrw(0, 0x305, 5)
    a.addi(5, 0, 3); a.csrrw(0, 0x7C0, 5)
    a.li(5, io_cfg(uoFunc=1, uioBioEn=0xFF, bioInSrc=1, bio9En=1, uioIrqEn=1))
    a.sw(5, OFF_IO_CFG, 10)
    a.addi(5, 0, 4); a.csrrw(0, 0x304, 5)
    a.addi(5, 0, 8); a.csrrw(0, 0x300, 5)

    a.align_to(128)
    a.li(7, 0x00012345); a.li(8, 0x00006789); a.addi(12, 0, 0)
    a.label("s3_loop")
    a.beq(12, 0, "s3_mul")
    a.addi(22, 0, 0x80)
    a.label("s3_mul")
    a.mul(6, 7, 8)
    a.addi(23, 0, 0x17F)
    a.addi(12, 12, 1); a.addi(14, 0, 2); a.bne(12, 14, "s3_loop")

    a.addi(5, 0, 32)
    a.label("s3_wait_isr")
    a.lw(13, 0, 9); a.li(14, 0x5E); a.beq(13, 14, "s3_isr_ok")
    a.addi(5, 5, -1); a.bne(5, 0, "s3_wait_isr")
    a.jal(0, "fail_s3")
    a.label("s3_isr_ok")
    a.li(14, (0x00012345 * 0x00006789) & 0xFFFFFFFF); a.bne(6, 14, "fail_s3")
    a.csrrw(0, 0x300, 0); a.csrrw(0, 0x304, 0)
    tx_imm(0x03)

    # SCENARIO 4: Generalized x20 qwait Pin Modes + Deadline Escape
    a.li(5, (0x08 << 4) | (1 << 3)); a.sw(5, OFF_WFE_CFG, 10)
    a.li(5, (0x08 << 4));            a.sw(5, OFF_WFE_CFG, 10)

    tx_imm(0xD1); a.addi(20, 0, 0x4)
    a.addi(5, 20, 0); a.addi(20, 0, 0x3); a.addi(6, 20, 0)
    a.sub(7, 6, 5); a.li(14, 15); a.bltu(7, 14, "fail_s4a")
    a.addi(8, 21, 0); a.srli(8, 8, 8); a.andi(8, 8, 0x08); a.beq(8, 0, "fail_s4a")

    a.li(5, (0x08 << 4) | (1 << 3)); a.sw(5, OFF_WFE_CFG, 10)
    a.li(5, (0x08 << 4));            a.sw(5, OFF_WFE_CFG, 10)
    tx_imm(0xD2); a.addi(20, 0, 0x4)
    a.addi(5, 20, 0); a.addi(20, 0, 0xB); a.addi(6, 20, 0)
    a.sub(7, 6, 5); a.li(14, 50); a.bltu(7, 14, "fail_s4b")
    a.addi(8, 21, 0); a.srli(8, 8, 8); a.andi(8, 8, 0x08); a.beq(8, 0, "fail_s4b")

    a.addi(25, 0, 0x08); a.li(5, 0xFF); a.sw(5, OFF_EXTI_PEND, 10)
    tx_imm(0xD3); a.addi(20, 0, 0x4)
    a.addi(5, 20, 0); a.addi(20, 0, 0x7); a.addi(6, 20, 0)
    a.sub(7, 6, 5); a.li(14, 45); a.bltu(7, 14, "fail_s4c")
    a.addi(8, 21, 0); a.andi(8, 8, 0x08); a.bne(8, 0, "fail_s4c")

    tx_imm(0xD4); a.addi(20, 0, 0x4)
    a.addi(5, 0, 12)
    a.label("s4d_settle"); a.addi(5, 5, -1); a.bne(5, 0, "s4d_settle")
    a.lw(5, OFF_CYCLE_CNT, 10); a.addi(5, 5, 80); a.sw(5, OFF_WFE_TARGET, 10)
    a.li(5, (1 << 3) | (1 << 1)); a.sw(5, OFF_WFE_CFG, 10)
    a.li(5, (1 << 1));            a.sw(5, OFF_WFE_CFG, 10)
    a.addi(20, 0, 0x7)
    a.lw(6, OFF_WFE_CFG, 10); a.andi(6, 6, 0x02); a.beq(6, 0, "fail_s4d")
    a.li(5, (1 << 3)); a.sw(5, OFF_WFE_CFG, 10); a.sw(0, OFF_WFE_CFG, 10)
    a.addi(5, 20, 0); a.addi(20, 0, 0xF); a.addi(6, 20, 0)
    a.sub(7, 6, 5); a.li(14, 25); a.bgeu(7, 14, "fail_s4d")
    tx_imm(0x04)

    # SCENARIO 5: Deep WFE Sleep Wake on SHORT 2-CYCLE uio[4]=0 Pulse
    a.addi(25, 0, 0x10)
    a.li(5, 0xFF); a.sw(5, OFF_EXTI_PEND, 10)
    a.li(5, (1 << 3)); a.sw(5, OFF_WFE_CFG, 10); a.sw(0, OFF_WFE_CFG, 10)
    a.li(5, io_cfg(uoFunc=1, uioBioEn=0xFF, bioInSrc=1, bio9En=1, uioIrqEn=0, uioWakeEn=1))
    a.sw(5, OFF_IO_CFG, 10)
    tx_imm(0xE5); a.addi(20, 0, 0x4)
    a.wfi()
    a.lw(6, OFF_WFE_CFG, 10); a.andi(6, 6, 0x04); a.beq(6, 0, "fail_s5")
    a.lw(6, OFF_EXTI_PEND, 10); a.andi(6, 6, 0xFF); a.li(14, 0x10); a.bne(6, 14, "fail_s5")
    tx_imm(0x05)

    # SCENARIO 6: qwaitClr across I-Cache miss (6A), icFreeze=1 (6B), 0x77E straddle (6C)
    a.li(5, (0x08 << 4) | (1 << 3)); a.sw(5, OFF_WFE_CFG, 10)
    a.li(5, (0x08 << 4));            a.sw(5, OFF_WFE_CFG, 10)
    a.jal(0, "s6a_miss_test")

    a.label("s6_after_6a")
    tx_imm(0xE7); a.addi(20, 0, 0x4)
    a.li(5, 0x102)
    a.sw(5, OFF_QSPI_CACHE_CFG, 10)
    a.addi(20, 0, 0xB)
    a.addi(5, 0, 0x02)
    a.sw(5, OFF_QSPI_CACHE_CFG, 10)
    a.jal(0, "s6c_strad_test")

    a.label("s6_done")
    tx_imm(0x06)

    # SCENARIO 7: Simultaneous W1C clear + live EXTI capture (7A) & 1-cyc fault WFI wake (7B)
    a.addi(25, 0, 0x30)
    tx_imm(0xE9); a.addi(20, 0, 0x4)
    a.addi(5, 0, 12)
    a.label("s7a_w"); a.addi(5, 5, -1); a.bne(5, 0, "s7a_w")
    a.li(5, 0x10); a.sw(5, OFF_EXTI_PEND, 10)
    a.lw(6, OFF_EXTI_PEND, 10); a.andi(6, 6, 0xFF); a.li(14, 0x20); a.bne(6, 14, "fail_s7")
    tx_imm(0xEA); a.addi(20, 0, 0x4)
    a.addi(5, 0, 12)
    a.label("s7a_rel"); a.addi(5, 5, -1); a.bne(5, 0, "s7a_rel")
    a.li(5, 0xFF); a.sw(5, OFF_EXTI_PEND, 10)

    a.addi(5, 0, 3); a.csrrw(0, 0x7C0, 5)
    a.li(5, io_cfg(uoFunc=1, uioBioEn=0xFF, bioInSrc=1, bio9En=1, uioIrqEn=0, uioWakeEn=0))
    a.sw(5, OFF_IO_CFG, 10)
    a.li(5, (1 << 3)); a.sw(5, OFF_WFE_CFG, 10); a.sw(0, OFF_WFE_CFG, 10)
    tx_imm(0xEB); a.addi(20, 0, 0x4)
    a.wfi()
    a.lw(6, OFF_WFE_CFG, 10); a.andi(6, 6, 0x10); a.beq(6, 0, "fail_s7")
    a.csrrs(6, 0x7C0, 0); a.andi(6, 6, 2); a.beq(6, 0, "fail_s7")
    a.addi(5, 0, 2); a.csrrw(0, 0x7C0, 5)
    a.csrrs(6, 0x7C0, 0); a.andi(6, 6, 2); a.bne(6, 0, "fail_s7")
    a.lw(6, OFF_WFE_CFG, 10); a.andi(6, 6, 0x10); a.bne(6, 0, "fail_s7")
    tx_imm(0x07)

    tx_imm(0xAA)
    a.addi(20, 0, 0x4)
    a.addi(25, 0, 0xC0); a.addi(22, 0, 0xC0)
    a.illegal_halt()

    a.label("fail_boot");  fail(0)
    a.label("fail_iocfg"); fail(1)
    a.label("fail_s1");    fail(2)
    a.label("fail_s2");    fail(3)
    a.label("fail_s3");    fail(4)
    a.label("fail_s4a");   fail(5)
    a.label("fail_s4b");   fail(6)
    a.label("fail_s4c");   fail(7)
    a.label("fail_s4d");   fail(8)
    a.label("fail_s5");    fail(9)
    a.label("fail_s7");    fail(10)
    a.label("fail_isr");   fail(11)

    a.pad_to(0x66C)
    a.label("s6a_miss_test")
    a.addi(11, 0, 0xE6); a.addi(20, 0, 0x4); a.sw(11, OFF_UART_DATA, 10); a.addi(20, 0, 0x4)
    a.addi(20, 0, 0xB)
    a.addi(5, 0, 42)
    a.jal(0, "s6_after_6a")

    a.pad_to(0x768)
    a.label("s6c_strad_test")
    a.addi(11, 0, 0xE8); a.addi(20, 0, 0x4); a.sw(11, OFF_UART_DATA, 10); a.addi(20, 0, 0x4)
    a.addi(20, 0, 0xB)
    insn_add99 = (99 << 20) | (0 << 15) | (0 << 12) | (5 << 7) | 0x13
    a.emit_pair(c_nop(), insn_add99 & 0xFFFF)
    a.emit_pair((insn_add99 >> 16) & 0xFFFF, c_nop())
    a.li(14, 99); a.bne(5, 14, "fail_s7")
    a.jal(0, "s6_done")

    a.pad_to(0xB00)
    a.jal(0, "fail_isr")
    a.jal(0, "fail_isr")
    a.jal(0, "fail_isr")
    a.jal(0, "isr_exti")
    a.jal(0, "fail_isr")

    a.label("isr_exti")
    a.sw(5, 4, 9); a.sw(6, 8, 9); a.sw(7, 12, 9); a.sw(8, 16, 9); a.sw(13, 20, 9); a.sw(14, 24, 9)
    a.csrrs(5, 0x342, 0); a.addi(14, 0, 3); a.bne(5, 14, "fail_isr")
    a.csrrs(5, 0x7C0, 0); a.andi(5, 5, 2); a.bne(5, 0, "fail_isr")
    a.lw(5, OFF_EXTI_PEND, 10); a.li(14, 0x00008124); a.bne(5, 14, "fail_isr")
    a.andi(6, 5, 0xFF)
    a.cpop(7, 6); a.addi(14, 0, 2); a.bne(7, 14, "fail_isr")
    a.ctz(7, 6);  a.addi(14, 0, 2); a.bne(7, 14, "fail_isr")
    a.bclr(6, 6, 7)
    a.ctz(8, 6);  a.addi(14, 0, 5); a.bne(8, 14, "fail_isr")
    a.addi(7, 0, 0x04); a.sw(7, OFF_EXTI_PEND, 10)
    a.lw(8, OFF_EXTI_PEND, 10); a.andi(8, 8, 0xFF); a.addi(14, 0, 0x20); a.bne(8, 14, "fail_isr")
    a.addi(22, 0, 0xC0)
    a.addi(5, 0, 12)
    a.label("isr_wait_rel"); a.addi(5, 5, -1); a.bne(5, 0, "isr_wait_rel")
    a.addi(7, 0, 0x20); a.sw(7, OFF_EXTI_PEND, 10)
    a.lw(8, OFF_EXTI_PEND, 10); a.bne(8, 0, "fail_isr")
    a.addi(23, 0, 0x13F)
    a.addi(5, 0, 0x5E); a.sw(5, 0, 9)
    a.lw(5, 4, 9); a.lw(6, 8, 9); a.lw(7, 12, 9); a.lw(8, 16, 9); a.lw(13, 20, 9); a.lw(14, 24, 9)
    a.mret()

    return a.to_byte_hex(4096)


def main():
    ap = argparse.ArgumentParser(description="Generate Pass-5BC hardened BIO-PIO/EXTI firmware hex.")
    ap.add_argument("--out", required=True)
    args = ap.parse_args()
    hex_str = build_biopio_hard_rom()
    out_p = Path(args.out)
    out_p.parent.mkdir(parents=True, exist_ok=True)
    out_p.write_text(hex_str)
    print(f"Wrote {out_p} ({len(hex_str.splitlines())} bytes)")


if __name__ == "__main__":
    main()
