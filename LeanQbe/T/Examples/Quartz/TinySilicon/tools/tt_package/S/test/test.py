# SPDX-License-Identifier: Apache-2.0
"""
Official Tiny Tapeout (TTIHP27a / ihp-sg13cmos5l) Gate-Level & RTL Cocotb 2.0.1 Smoke Suite
for TV0Bio-Harvard (`tt_um_tv0bio_harvard`, Config S / Variant A4: Word-0 Non-Aborting
Early-Restart Toggle at QSPI_CFG[13] + ui_in[3] UART_RX + 8-Cycle Multiplier).

Verifies (strictly via external Tiny Tapeout pins, zero internal hierarchy refs):
  1. Clean reset assertion & release with ui_in[3]=1 (hardware default UART_RX, uartRxSel=3,
     zero boot-strap collision with ui_in[1]) and 0 X/Z bits on all 24 output pads.
  2. Stock QSPI boot mode (`ui_in[7:6]=2'b00`): Flash CS_N (`uio[0]`), SCK (`uio[3]`),
     PSRAM CS_N (`uio[6]`), CS2_N (`uio[7]`) output-enables active, Flash CS_N asserts low,
     and SPI SCK toggles cleanly during boot fetch.
  3. Split QSPI (`ui_in[7:6]=2'b01`), 1-bit SPI (`ui_in[7:6]=2'b10`), and Safe-Boot
     (`ui_in[7:6]=2'b11`) boot-mode strap routing with 0 X/Z outputs.
  4. `ena` gating (deselected shuttle bus isolation `uio_oe == 0x00`) & repeated reset
     recovery with 0 X/Z outputs and clean QSPI restart.
  5. Variant A4 Dual-Mode `QSPI_CFG[13]` (`earlyRestartEn`) hardware verification via
     live behavioral 1-bit SPI Flash (`0x03`) on external `uio[7:0]` pins:
       - Mode 0 (default): verifies `QSPI_CFG[13] == 0` out of reset -> emits `uo_out=0xA0`.
       - Mode 1 (toggle): writes `QSPI_CFG[13] = 1`, verifies readback `== 1` -> `uo_out=0xA1`.
       - Live Early-Restart proof: jumps to Line 1 (`0x0080`) with `QSPI_CFG[13] == 1` and
         verifies `uo_out=0xB1` is observed WHILE Flash `CS0_N == 0` is still streaming the
         remaining suffix of Line 1 (proving Word-0 early-restart from external pins alone!).
       - Clean `1 -> 0` toggle: clears `QSPI_CFG[13] = 0`, verifies readback `== 0`, and
         emits final `uo_out=0xA5` PASS signature with 0 X/Z bits.
"""

import struct
import cocotb
from cocotb.clock import Clock
from cocotb.triggers import ClockCycles, FallingEdge, RisingEdge

# Default idle ui_in low-6-bit pattern:
#   ui_in[5] = 0 (FAULT_IN inactive)
#   ui_in[4] = 1 (alternate UART_RX idle HIGH)
#   ui_in[3] = 1 (hardware default UART_RX uartRxSel=3 idle HIGH; stock TT USB-UART)
#   ui_in[2:0] = 0
UI_IDLE_LO6 = 0x18


def assert_no_xz(dut, context: str = ""):
    for name in ("uo_out", "uio_out", "uio_oe"):
        val = getattr(dut, name).value
        s = str(val)
        assert "x" not in s.lower() and "z" not in s.lower(), (
            f"X/Z detected on {name}={s} ({context})"
        )


async def reset_soc(dut, boot_mode: int = 0, reset_cycles: int = 12):
    """Apply clean reset with boot_mode on ui_in[7:6] and default UART_RX (ui_in[3]) idle HIGH."""
    dut.ena.value = 1
    dut.ui_in.value = ((boot_mode & 0x3) << 6) | UI_IDLE_LO6
    dut.uio_in.value = 0xFF
    dut.rst_n.value = 0
    await ClockCycles(dut.clk, reset_cycles)
    dut.rst_n.value = 1
    await ClockCycles(dut.clk, 2)


# -----------------------------------------------------------------------------
# Minimal RV32I instruction encoders for self-contained Variant A4 dual-mode ROM
# -----------------------------------------------------------------------------
def _lui(rd, imm20):
    return ((imm20 & 0xFFFFF) << 12) | ((rd & 31) << 7) | 0x37


def _addi(rd, rs1, imm12):
    return ((imm12 & 0xFFF) << 20) | ((rs1 & 31) << 15) | (0 << 12) | ((rd & 31) << 7) | 0x13


def _srli(rd, rs1, shamt):
    return ((shamt & 31) << 20) | ((rs1 & 31) << 15) | (5 << 12) | ((rd & 31) << 7) | 0x13


def _andi(rd, rs1, imm12):
    return ((imm12 & 0xFFF) << 20) | ((rs1 & 31) << 15) | (7 << 12) | ((rd & 31) << 7) | 0x13


def _lw(rd, imm12, rs1):
    return ((imm12 & 0xFFF) << 20) | ((rs1 & 31) << 15) | (2 << 12) | ((rd & 31) << 7) | 0x03


def _sw(rs2, imm12, rs1):
    imm = imm12 & 0xFFF
    return (((imm >> 5) & 0x7F) << 25) | ((rs2 & 31) << 20) | ((rs1 & 31) << 15) | (2 << 12) | ((imm & 0x1F) << 7) | 0x23


def _bne(rs1, rs2, off):
    imm = off & 0x1FFF
    b12 = (imm >> 12) & 1
    b11 = (imm >> 11) & 1
    b10_5 = (imm >> 5) & 0x3F
    b4_1 = (imm >> 1) & 0xF
    return (b12 << 31) | (b10_5 << 25) | ((rs2 & 31) << 20) | ((rs1 & 31) << 15) | (1 << 12) | (b4_1 << 8) | (b11 << 7) | 0x63


def _beq(rs1, rs2, off):
    imm = off & 0x1FFF
    b12 = (imm >> 12) & 1
    b11 = (imm >> 11) & 1
    b10_5 = (imm >> 5) & 0x3F
    b4_1 = (imm >> 1) & 0xF
    return (b12 << 31) | (b10_5 << 25) | ((rs2 & 31) << 20) | ((rs1 & 31) << 15) | (0 << 12) | (b4_1 << 8) | (b11 << 7) | 0x63


def _jal(rd, off):
    imm = off & 0x1FFFFF
    b20 = (imm >> 20) & 1
    b10_1 = (imm >> 1) & 0x3FF
    b11 = (imm >> 11) & 1
    b19_12 = (imm >> 12) & 0xFF
    return (b20 << 31) | (b10_1 << 21) | (b11 << 20) | (b19_12 << 12) | ((rd & 31) << 7) | 0x6F


def build_a4_dual_mode_flash() -> bytearray:
    """
    Build a 512-byte Flash image (Line 0 @ 0x0000, Line 1 @ 0x0080) exercising:
      - Mode 0 default: QSPI_CFG[13] == 0 -> uo_out = 0xA0
      - Mode 1 opt-in:  write QSPI_CFG[13] = 1, readback == 1 -> uo_out = 0xA1
      - Jump to Line 1 (0x0080): immediately emit uo_out = 0xB1 on word 0..1 while
        Flash CS0_N is still LOW streaming words 2..31 (live Early-Restart proof!),
        then clear QSPI_CFG[13] = 0, verify readback == 0 -> uo_out = 0xA5, EBREAK.
    On any assertion failure, emits uo_out = 0xEE and halts.
    """
    mem = bytearray(512)

    def put_words(base_addr, words):
        for i, w in enumerate(words):
            struct.pack_into("<I", mem, base_addr + 4 * i, w & 0xFFFFFFFF)

    # Line 0 (0x0000):
    # x15 = MMIO_BASE (0x00800000); QSPI_CACHE_CFG = +0x20
    # BIO-Light registers: x25 = bioMask, x24 = bioDir, x21 = bioOut (uo_out[7:0] when uoFunc=0)
    # Fail trap sits at 0x0070 (offset from current PC computed directly).
    line0 = [
        _lui(15, 0x00800),        # 0x00: x15 = 0x00800000 (MMIO_BASE)
        _addi(25, 0, 0xFF),       # 0x04: bioMask = 0xFF
        _addi(24, 0, 0xFF),       # 0x08: bioDir  = 0xFF
        # Check Mode 0 default: QSPI_CFG[13] == 0
        _lw(4, 0x20, 15),         # 0x0C: x4 = QSPI_CACHE_CFG
        _srli(4, 4, 13),          # 0x10: x4 = (x4 >> 13)
        _andi(4, 4, 1),           # 0x14: x4 &= 1
        _bne(4, 0, 0x70 - 0x18),  # 0x18: if bit13 != 0 -> fail @ 0x70
        _addi(21, 0, 0xA0),       # 0x1C: emit 0xA0 (Mode 0 default verified!)
        # Toggle Mode 1 ON: QSPI_CFG[13] = 1 + Quad 0xEB (bit 0 = 1) -> 0x2001
        _lui(5, 0x00002),         # 0x20: x5 = 0x00002000 (bit 13 = earlyRestartEn)
        _addi(5, 5, 1),           # 0x24: x5 = 0x00002001 (earlyRestartEn=1, quadEn=1, slowDiv=0)
        _sw(5, 0x20, 15),         # 0x28: QSPI_CACHE_CFG = 0x2001
        _lw(4, 0x20, 15),         # 0x2C: read back QSPI_CACHE_CFG
        _srli(4, 4, 13),          # 0x30: x4 >>= 13
        _andi(4, 4, 1),           # 0x34: x4 &= 1
        _beq(4, 0, 0x70 - 0x38),  # 0x38: if bit13 == 0 -> fail @ 0x70
        _addi(21, 0, 0xA1),       # 0x3C: emit 0xA1 (Mode 1 QSPI_CFG[13]=1 verified!)
        # Jump to Line 2 (0x0100 — guaranteed cold miss, NOT prefetched!) to trigger live Word-0 early-restart!
        _jal(0, 0x100 - 0x40),    # 0x40: j 0x0100
    ]
    put_words(0x0000, line0)
    # Fail trap @ 0x0070
    put_words(0x0070, [
        _addi(21, 0, 0xEE),       # 0x70: emit 0xEE (FAIL)
        0x00100073,               # 0x74: EBREAK
    ])

    # Line 2 (0x0100): Word 0 immediately emits 0xB1! With QSPI_CFG[13]=1 + Quad 0xEB,
    # this executes ~70 cycles into the miss while CS0_N is STILL LOW streaming words 1..31!
    line2 = [
        _addi(21, 0, 0xB1),       # 0x100: emit 0xB1 immediately on Word-0 early-restart!
        _addi(5, 0, 1),           # 0x104: x5 = 0x00000001 (quadEn=1, earlyRestartEn=0)
        _sw(5, 0x20, 15),         # 0x108: clear QSPI_CFG[13] = 0 (toggle 1 -> 0)
        _lw(4, 0x20, 15),         # 0x10C: read back QSPI_CACHE_CFG
        _srli(4, 4, 13),          # 0x110: x4 >>= 13
        _andi(4, 4, 1),           # 0x114: x4 &= 1
        _bne(4, 0, 0x70 - 0x118), # 0x118: if bit13 != 0 -> fail @ 0x70
        _addi(21, 0, 0xA5),       # 0x11C: emit 0xA5 (PASS: Mode 0 + Mode 1 + 1->0 verified!)
        0x00100073,               # 0x120: EBREAK -> clean HALT
    ]
    put_words(0x0100, line2)
    return mem


@cocotb.test()
async def test_reset_and_zero_x(dut):
    """Verify deterministic reset release and 0 X/Z states on all 24 output pads."""
    cocotb.start_soon(Clock(dut.clk, 20, unit="ns").start())  # 50 MHz
    await reset_soc(dut, boot_mode=0b00, reset_cycles=12)

    for cyc in range(40):
        await RisingEdge(dut.clk)
        assert_no_xz(dut, f"stock boot cyc={cyc}")

    uo = dut.uo_out.value.to_unsigned()
    uio_oe = dut.uio_oe.value.to_unsigned()
    dut._log.info(f"Post-reset uo_out=0x{uo:02x} uio_oe=0x{uio_oe:02x}")


@cocotb.test()
async def test_stock_qspi_boot_activity(dut):
    """Verify boot_mode=00 enables stock QSPI Pmod pins and toggles SPI SCK & Flash CS_N."""
    cocotb.start_soon(Clock(dut.clk, 20, unit="ns").start())
    await reset_soc(dut, boot_mode=0b00, reset_cycles=12)

    prev_sck = None
    sck_edges = 0
    cs_low_cycles = 0
    oe_mask_seen = 0

    for cyc in range(200):
        await RisingEdge(dut.clk)
        assert_no_xz(dut, f"stock qspi cyc={cyc}")
        oe = dut.uio_oe.value.to_unsigned()
        out = dut.uio_out.value.to_unsigned()
        oe_mask_seen |= oe
        flash_cs_n = (out & 0x01) if (oe & 0x01) else 1
        spi_sck = ((out >> 3) & 0x01) if (oe & 0x08) else 0
        if flash_cs_n == 0:
            cs_low_cycles += 1
        if prev_sck is not None and spi_sck != prev_sck:
            sck_edges += 1
        prev_sck = spi_sck

    dut._log.info(
        f"Stock QSPI: oe_mask=0x{oe_mask_seen:02x}, cs_low_cycles={cs_low_cycles}, sck_edges={sck_edges}"
    )
    assert (oe_mask_seen & 0xC9) == 0xC9, (
        f"Expected QSPI control OE bits 0xC9 (CS/SCK/PSRAM_CS/CS2), got 0x{oe_mask_seen:02x}"
    )
    assert cs_low_cycles >= 4, f"Expected Flash CS_N low during boot fetch, got {cs_low_cycles} cycles"
    assert sck_edges >= 8, f"Expected >= 8 SPI SCK edges during boot fetch, got {sck_edges}"


@cocotb.test()
async def test_split_qspi_spi_and_safeboot_modes(dut):
    """Verify boot_mode=01 (split QSPI), 10 (1-bit SPI), and 11 (Safe-Boot) strap routing."""
    cocotb.start_soon(Clock(dut.clk, 20, unit="ns").start())

    for mode, label in ((0b01, "split_qspi"), (0b10, "spi_1bit")):
        await reset_soc(dut, boot_mode=mode, reset_cycles=12)
        prev_sck = None
        sck_edges = 0
        cs_low_cycles = 0
        for cyc in range(200):
            await RisingEdge(dut.clk)
            assert_no_xz(dut, f"{label} cyc={cyc}")
            uo = dut.uo_out.value.to_unsigned()
            flash_cs_n = uo & 0x01
            spi_sck = (uo >> 1) & 0x01
            if flash_cs_n == 0:
                cs_low_cycles += 1
            if prev_sck is not None and spi_sck != prev_sck:
                sck_edges += 1
            prev_sck = spi_sck
        dut._log.info(f"Mode {label} ({mode:02b}): cs_low={cs_low_cycles}, sck_edges={sck_edges}")
        assert cs_low_cycles >= 4, f"[{label}] Expected uo_out[0] Flash CS_N low, got {cs_low_cycles}"
        assert sck_edges >= 8, f"[{label}] Expected >= 8 uo_out[1] SPI SCK edges, got {sck_edges}"

    await reset_soc(dut, boot_mode=0b11, reset_cycles=12)
    prev_sck = None
    sck_edges = 0
    for cyc in range(200):
        await RisingEdge(dut.clk)
        assert_no_xz(dut, f"safeboot cyc={cyc}")
        oe = dut.uio_oe.value.to_unsigned()
        out = dut.uio_out.value.to_unsigned()
        spi_sck = ((out >> 3) & 0x01) if (oe & 0x08) else 0
        if prev_sck is not None and spi_sck != prev_sck:
            sck_edges += 1
        prev_sck = spi_sck
    dut._log.info(f"Mode safeboot (11): sck_edges={sck_edges}")
    assert sck_edges >= 8, f"[safeboot] Expected >= 8 SPI SCK edges, got {sck_edges}"


@cocotb.test()
async def test_ena_gating_and_reset_recovery(dut):
    """Verify ena=0 tri-states uio_oe and repeated reset recovery stays 0-X with clean QSPI restart."""
    cocotb.start_soon(Clock(dut.clk, 20, unit="ns").start())

    dut.ena.value = 0
    dut.ui_in.value = UI_IDLE_LO6
    dut.uio_in.value = 0xFF
    dut.rst_n.value = 0
    await ClockCycles(dut.clk, 10)
    assert dut.uio_oe.value.to_unsigned() == 0x00, "Expected uio_oe=0x00 during rst_n=0, ena=0"
    dut.ena.value = 1
    await ClockCycles(dut.clk, 4)
    dut.rst_n.value = 1

    for cyc in range(30):
        await RisingEdge(dut.clk)
        assert_no_xz(dut, f"ena_enable cyc={cyc}")

    dut.ena.value = 0
    await ClockCycles(dut.clk, 5)
    assert_no_xz(dut, "ena_low")
    assert dut.uio_oe.value.to_unsigned() == 0x00, (
        f"Expected uio_oe=0x00 while ena=0, got 0x{dut.uio_oe.value.to_unsigned():02x}"
    )

    await reset_soc(dut, boot_mode=0b00, reset_cycles=12)
    prev_sck = None
    sck_edges = 0
    for cyc in range(150):
        await RisingEdge(dut.clk)
        assert_no_xz(dut, f"reset_recovery cyc={cyc}")
        oe = dut.uio_oe.value.to_unsigned()
        out = dut.uio_out.value.to_unsigned()
        spi_sck = ((out >> 3) & 0x01) if (oe & 0x08) else 0
        if prev_sck is not None and spi_sck != prev_sck:
            sck_edges += 1
        prev_sck = spi_sck
    dut._log.info(f"Reset recovery QSPI SCK edges: {sck_edges}")
    assert sck_edges >= 8, f"Expected >= 8 SCK edges after reset recovery, got {sck_edges}"


@cocotb.test()
async def test_a4_qspi_cfg13_dual_mode_toggle(dut):
    """Verify Variant A4 Mode 0 default (QSPI_CFG[13]=0), Mode 1 toggle (=1), live early-restart, and 1->0 disable."""
    cocotb.start_soon(Clock(dut.clk, 20, unit="ns").start())
    flash_mem = build_a4_dual_mode_flash()

    # Reset into boot_mode=00 (stock 1-bit SPI 0x03 cold boot on uio[7:0])
    dut.ena.value = 1
    dut.ui_in.value = UI_IDLE_LO6
    dut.uio_in.value = 0x00
    dut.rst_n.value = 0
    await ClockCycles(dut.clk, 12)
    dut.rst_n.value = 1

    # Inline behavioral W25Q128JV SPI/QSPI Flash (0x03 + 0xEB) driven at FallingEdge(clk)
    # so data meets setup cleanly before every DUT posedge clk even at slowDiv=0 (/1 SPI)!
    fl_cnt = 0
    fl_cmd = 0
    fl_addr = 0
    prev_sck = 0
    seen_stages = []
    b1_while_cs_low = False
    passed = False

    for cyc in range(6000):
        await FallingEdge(dut.clk)
        assert_no_xz(dut, f"a4_dual_mode cyc={cyc}")

        oe = dut.uio_oe.value.to_unsigned()
        out = dut.uio_out.value.to_unsigned()
        uo = dut.uo_out.value.to_unsigned()

        flash_cs_n = (out & 0x01) if (oe & 0x01) else 1
        sd0 = ((out >> 1) & 0x01) if (oe & 0x02) else 0
        sd1 = ((out >> 2) & 0x01) if (oe & 0x04) else 0
        sd2 = ((out >> 4) & 0x01) if (oe & 0x10) else 1
        sd3 = ((out >> 5) & 0x01) if (oe & 0x20) else 1
        master_sd = (sd3 << 3) | (sd2 << 2) | (sd1 << 1) | sd0
        sck = ((out >> 3) & 0x01) if (oe & 0x08) else 0

        if flash_cs_n:
            fl_cnt = 0
            fl_cmd = 0
            fl_addr = 0
            dut.uio_in.value = 0x00
        else:
            if prev_sck == 0 and sck == 1:
                # Rising SCK: latch command / address on MOSI / IO[3:0]
                if fl_cnt < 8:
                    fl_cmd = ((fl_cmd << 1) | sd0) & 0xFF
                elif fl_cmd == 0x03 and fl_cnt < 32:
                    fl_addr = ((fl_addr << 1) | sd0) & 0xFFFFFF
                elif fl_cmd == 0xEB and fl_cnt < 14:
                    fl_addr = ((fl_addr << 4) | master_sd) & 0xFFFFFF
                fl_cnt += 1
            elif prev_sck == 1 and sck == 0:
                # Falling SCK: drive MISO / QSPI IO[3:0] for next rising SCK
                if fl_cmd == 0x03 and fl_cnt >= 32:
                    bit_idx = fl_cnt - 32
                    byte_addr = (fl_addr + (bit_idx // 8)) % len(flash_mem)
                    bit_val = (flash_mem[byte_addr] >> (7 - (bit_idx % 8))) & 1
                    dut.uio_in.value = (bit_val << 2)
                elif fl_cmd == 0xEB and fl_cnt >= 20:
                    nib_idx = fl_cnt - 20
                    byte_addr = (fl_addr + (nib_idx // 2)) % len(flash_mem)
                    fb = flash_mem[byte_addr]
                    nib = ((fb >> 4) & 0xF) if (nib_idx & 1) == 0 else (fb & 0xF)
                    dut.uio_in.value = (
                        (((nib >> 0) & 1) << 1)
                        | (((nib >> 1) & 1) << 2)
                        | (((nib >> 2) & 1) << 4)
                        | (((nib >> 3) & 1) << 5)
                    )
                else:
                    dut.uio_in.value = 0x00
        prev_sck = sck

        if uo in (0xA0, 0xA1, 0xB1, 0xA5, 0xEE):
            if not seen_stages or seen_stages[-1] != uo:
                seen_stages.append(uo)
                dut._log.info(
                    f"A4 dual-mode stage 0x{uo:02x} @ cyc={cyc} (flash_cs_n={flash_cs_n}, fl_cnt={fl_cnt})"
                )
            if uo == 0xB1 and flash_cs_n == 0:
                b1_while_cs_low = True
            assert uo != 0xEE, f"Variant A4 ROM reported FAIL (0xEE) at cyc={cyc}, stages={[hex(x) for x in seen_stages]}"
            if uo == 0xA5:
                passed = True
                break

    assert passed, f"Timed out waiting for A4 dual-mode PASS (0xA5); seen={[hex(x) for x in seen_stages]}"
    assert seen_stages == [0xA0, 0xA1, 0xB1, 0xA5], (
        f"Unexpected A4 stage sequence: {[hex(x) for x in seen_stages]}"
    )
    assert b1_while_cs_low, (
        "Expected 0xB1 (Line 1 Word-0) to execute while Flash CS0_N was still LOW (early-restart proof!)"
    )
    dut._log.info("Variant A4 Dual-Mode QSPI_CFG[13] test PASSED (Mode 0 default + Mode 1 live early-restart + 1->0 toggle)!")
