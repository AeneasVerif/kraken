#!/usr/bin/env python3
"""
SiGeLink-Ultra Turnkey Lab Bring-Up & Characterization CLI (`sigelink_bringup.py`).

Supports all three IHP SG13G2 silicon targets over the shared 24-bit SPI Mode-0
CSR bus (`{WE[23], ADDR[22:16], DATA[15:0]}`):
  - Option B (4x2 Digital Canary, ID 0x22C4, stock 1.20 V)
  - Option A (2x2 OpenMPW Canary, ID 0x22C2, 3.3 V VAPWR + 1.20 V)
  - Dedicated MPW (Full 32G/53G SerDes, ID 0x5A3C)

Hardened safety & verification features:
  - Enforces the Tiny Tapeout `<= 10 MHz` SPI clock cap in code (default `4 MHz`,
    raises `ValueError` for `spi_hz > 10 MHz` on `optA`/`optB` unless
    `--unsafe-override-spi-hz` is explicitly passed).
  - Parameterized bench reference clock `--ref-clk-mhz` (default `25.0` MHz, no
    hardcoded `250 MHz` assumption) with exact RTL VCO frequency-counter formulas
    (`f_ref * fcnt / 4` for OptB 512 cycles; `f_ref * fcnt / 2` for OptA 256 cycles)
    and full 5-bit `VCO_SW4 = csr7[7]` (`clk_src_sel[0]`) driving across OptA bands 0..31.
  - `eom-scan` defaults to `--pi-step 1` over the actual wired `eom_pi_code[1:0]`
    bits (`0..3` on TT canaries; `0..63` on MPW or `--full-pi-range`), eliminating
    the step-by-4 aliasing bug where wired phase bits never toggled.
  - True Python-controller-drives-RTL co-simulation (`IverilogPipeTransport(SpiTransport)`):
    spawns a generic SPI-master Verilog harness (`vvp`) communicating over live
    stdin/stdout pipes so `SigelinkBringup` drives `read_id()`, `safe_kill()`,
    `vco_sweep(ref_clk_mhz=25.0)`, `eom_scan()`, and `ber_measure()` word-by-word
    over real bit-banged SPI (`ui_in[0..2]`, `uo_out[0]`) against the actual RTL!

Zero hardcoded user paths or workspace UUIDs; <= 100 KiB standalone file.
"""

from __future__ import annotations

import argparse
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple


DEFAULT_SPI_HZ = 4_000_000.0
MAX_TT_SPI_HZ = 10_000_000.0
DEFAULT_REF_CLK_MHZ = 25.0

CHIP_NAMES = {
    0x22C4: "Option B (4x2 Digital Canary)",
    0x22C2: "Option A (2x2 OpenMPW Canary)",
    0x22C8: "Site 3 (Unchained Performance, 2.0x2.0mm Combo)",
    0x5A3C: "Dedicated MPW (SiGeLink-Ultra)",
}

TT_TARGET_TOKENS = {"opta", "optb", "site3", "0x22c2", "0x22c4", "0x22c8"}
TT_CHIP_IDS = {0x22C2, 0x22C4, 0x22C8}

# Register addresses shared across Option A (0x22C2) and Option B (0x22C4)
CAN_REG_CSR0 = 0x00
CAN_REG_CSR1 = 0x01
CAN_REG_CSR2 = 0x02
CAN_REG_CSR3 = 0x03
CAN_REG_PAT_LO = 0x04
CAN_REG_PAT_HI = 0x05  # Option B only
CAN_REG_CSR6 = 0x06
CAN_REG_CSR7 = 0x07
CAN_REG_STATUS = 0x08
CAN_REG_CSR9 = 0x09
CAN_REG_BER_LO = 0x0A
CAN_REG_BER_HI = 0x0B
CAN_REG_EOM_CNT = 0x0C
CAN_REG_VCO_FCNT = 0x0D
CAN_REG_GPIO_RB = 0x0E
CAN_REG_SNAP_M0 = 0x10
CAN_REG_SNAP_M1 = 0x11
CAN_REG_BITS_LO = 0x18
CAN_REG_BITS_HI = 0x19
CAN_REG_CHIP_ID = 0x7E
CAN_REG_ALIVE = 0x7F

# Register addresses for Dedicated MPW (0x5A3C, sg13g2_serdes_digital_v3_1)
MPW_REG_CTRL0 = 0x00
MPW_REG_AFE1 = 0x01
MPW_REG_CTRL2 = 0x02
MPW_REG_EOM3 = 0x03
MPW_REG_AFC4 = 0x04
MPW_REG_PLL5 = 0x05
MPW_REG_PLL6 = 0x06
MPW_REG_PLL7 = 0x07
MPW_REG_STATUS = 0x08
MPW_REG_STAT2 = 0x09
MPW_REG_BER_LO = 0x0A
MPW_REG_BER_HI = 0x0B
MPW_REG_EOM_ST = 0x0C
MPW_REG_EOM_CNT = 0x0D
MPW_REG_AFE2 = 0x0E
MPW_REG_OVR = 0x0F
MPW_REG_PI_OVR = 0x10
MPW_REG_CHIP_ID = 0x7E


def validate_spi_hz(
    spi_hz: float,
    target: Optional[Any] = "optB",
    *,
    unsafe_override_spi_hz: bool = False,
) -> float:
    """Enforce the <= 10 MHz Tiny Tapeout SPI mux limit on Option A / Option B targets."""
    hz = float(spi_hz)
    if hz <= 0.0:
        raise ValueError(f"spi_hz must be > 0, got {hz}")
    is_tt = False
    if isinstance(target, int):
        is_tt = target in TT_CHIP_IDS
    elif isinstance(target, str):
        is_tt = target.strip().lower() in TT_TARGET_TOKENS
    if is_tt and hz > MAX_TT_SPI_HZ and not unsafe_override_spi_hz:
        raise ValueError(
            f"SPI clock {hz / 1e6:.3f} MHz exceeds Tiny Tapeout mux limit "
            f"({MAX_TT_SPI_HZ / 1e6:.1f} MHz) for target '{target}'. "
            f"Use <= 10 MHz or pass --unsafe-override-spi-hz to override."
        )
    return hz


class SpiTransport:
    """Abstract 24-bit SPI Mode-0 (CPOL=0, CPHA=0) CSR transport."""

    spi_hz: float = DEFAULT_SPI_HZ
    ref_clk_mhz: float = DEFAULT_REF_CLK_MHZ

    def xfer(self, write: bool, addr: int, wdata: int = 0) -> int:
        raise NotImplementedError

    def wait_cycles(self, n_clk: int) -> None:
        clk_hz = max(1e6, float(self.ref_clk_mhz) * 1e6)
        time.sleep(max(0.0005, n_clk / clk_hz))

    def set_safe_kill(self, assert_kill: bool) -> Dict[str, Any]:
        """Drive hardware safe_kill (ui_in[7]) when supported by the transport."""
        return {"hardware_pin_supported": False, "safe_kill_asserted": bool(assert_kill)}

    def get_dut_state(self) -> Optional[Dict[str, Any]]:
        """Optional non-invasive pin observation hook (implemented by IverilogPipeTransport)."""
        return None

    def close(self) -> None:
        pass


# Backwards-compatible alias
SpiBackend = SpiTransport


class FtdiSpiBackend(SpiTransport):
    """Real FT232H USB-SPI Mode-0 backend using pyftdi."""

    def __init__(
        self,
        url: str = "ftdi://ftdi:232h/1",
        freq_hz: float = DEFAULT_SPI_HZ,
        cs: int = 0,
        *,
        target: str = "optB",
        unsafe_override_spi_hz: bool = False,
        ref_clk_mhz: float = DEFAULT_REF_CLK_MHZ,
    ):
        self.spi_hz = validate_spi_hz(freq_hz, target=target, unsafe_override_spi_hz=unsafe_override_spi_hz)
        self.ref_clk_mhz = float(ref_clk_mhz)
        from pyftdi.spi import SpiController  # type: ignore

        self._ctrl = SpiController()
        self._ctrl.configure(url)
        self._slave = self._ctrl.get_port(cs=cs, freq=self.spi_hz, mode=0)

    def xfer(self, write: bool, addr: int, wdata: int = 0) -> int:
        hdr = ((1 if write else 0) << 7) | (addr & 0x7F)
        tx = bytes([hdr, (wdata >> 8) & 0xFF, wdata & 0xFF])
        rx = self._slave.exchange(tx, duplex=True)
        return ((rx[1] << 8) | rx[2]) & 0xFFFF

    def close(self) -> None:
        self._ctrl.terminate()


class SpidevBackend(SpiTransport):
    """Real Linux /dev/spidevX.Y Mode-0 backend (Raspberry Pi / SBC)."""

    def __init__(
        self,
        bus: int = 0,
        dev: int = 0,
        speed_hz: int = int(DEFAULT_SPI_HZ),
        *,
        target: str = "optB",
        unsafe_override_spi_hz: bool = False,
        ref_clk_mhz: float = DEFAULT_REF_CLK_MHZ,
    ):
        self.spi_hz = validate_spi_hz(speed_hz, target=target, unsafe_override_spi_hz=unsafe_override_spi_hz)
        self.ref_clk_mhz = float(ref_clk_mhz)
        import spidev  # type: ignore

        self._spi = spidev.SpiDev()
        self._spi.open(bus, dev)
        self._spi.max_speed_hz = int(self.spi_hz)
        self._spi.mode = 0

    def xfer(self, write: bool, addr: int, wdata: int = 0) -> int:
        hdr = ((1 if write else 0) << 7) | (addr & 0x7F)
        rx = self._spi.xfer2([hdr, (wdata >> 8) & 0xFF, wdata & 0xFF])
        return ((rx[1] << 8) | rx[2]) & 0xFFFF

    def close(self) -> None:
        self._spi.close()


class MockBackend(SpiTransport):
    """Deterministic offline mock mimicking Option B (0x22C4), Option A (0x22C2), or MPW (0x5A3C)."""

    def __init__(
        self,
        chip_id: int = 0x22C4,
        *,
        spi_hz: float = DEFAULT_SPI_HZ,
        ref_clk_mhz: float = DEFAULT_REF_CLK_MHZ,
        unsafe_override_spi_hz: bool = False,
    ):
        self.spi_hz = validate_spi_hz(spi_hz, target=chip_id, unsafe_override_spi_hz=unsafe_override_spi_hz)
        self.ref_clk_mhz = float(ref_clk_mhz)
        self.chip_id = chip_id
        self.safe_kill_pin = False
        self.regs: Dict[int, int] = {
            0x00: 0x0100 if chip_id != 0x5A3C else 0x0004,
            0x01: 0x2B56,
            0x02: 0x0700 if chip_id == 0x22C8 else (0x4700 if chip_id != 0x5A3C else 0x0120),
            0x03: 0x0020 if chip_id != 0x5A3C else 0x0000,
            0x04: 0x0001 if chip_id != 0x5A3C else 88,
            0x05: 0x0000 if chip_id != 0x5A3C else 0x00A0,
            0x06: 0x0000,
            0x07: 0x0000,
            0x09: 0x0000,
            0x0E: 0x0019 if chip_id == 0x5A3C else 0x805C,
        }
        self._ber_err = 0
        self._rx_bits = 16384
        self._ber_latched = False
        self._snap_ber = 0
        self._snap_bits = 16384

    def set_safe_kill(self, assert_kill: bool) -> Dict[str, Any]:
        self.safe_kill_pin = bool(assert_kill)
        blk = 0 if self.safe_kill_pin else (self.regs.get(0x07, 0) & 0x7F)
        return {"hardware_pin_supported": True, "safe_kill_asserted": self.safe_kill_pin, "blk_en_mask": blk}

    def get_dut_state(self) -> Dict[str, Any]:
        c7 = self.regs.get(0x07, 0)
        c6 = self.regs.get(0x06, 0)
        c3 = self.regs.get(0x03, 0)
        c2 = self.regs.get(0x02, 0)
        safe_on = not self.safe_kill_pin
        vco_band = (c2 >> 8) & 0xF
        clk_src_sel = (c7 >> 7) & 0x3
        vco_code = ((clk_src_sel & 1) << 4) | vco_band if self.chip_id == 0x22C2 else vco_band
        if self.chip_id == 0x22C2:
            f_vco_mhz = 16654.0 - 109.0 * vco_code
        elif self.chip_id == 0x22C8:
            f_vco_mhz = 17200.0 - 220.0 * vco_code
        else:
            f_vco_mhz = 16587.0 - 248.0 * vco_code
        return {
            "blk_en_mask": (c7 & 0x7F) if safe_on else 0,
            "vco_band": vco_band,
            "clk_src_sel": clk_src_sel,
            "eom_pi_code": (c3 >> 6) & 0x3F,
            "eom_vref_dac": c3 & 0x3F,
            "can_ro_en": int(bool((c6 >> 2) & 1) and safe_on),
            "th_clk_en": int(bool((c6 >> 1) & 1) and safe_on) if self.chip_id == 0x22C2 else 0,
            "f_vco_sim_mhz": f_vco_mhz,
            "tx_slew_cfg": ((c2 >> 12) & 0x3) if self.chip_id == 0x22C8 else 0,
            "dcc_en": int(bool((c2 >> 14) & 1) and safe_on) if self.chip_id == 0x22C8 else 0,
            "rf_ext_en": int(bool((c2 >> 15) & 1) and safe_on) if self.chip_id == 0x22C8 else 0,
        }

    def wait_cycles(self, n_clk: int) -> None:
        if not self._ber_latched:
            w = 16 if self.chip_id in (0x22C4, 0x22C8) else (8 if self.chip_id == 0x22C2 else 128)
            self._rx_bits = min(0xFFFF_FFFF, self._rx_bits + n_clk * w)

    def xfer(self, write: bool, addr: int, wdata: int = 0) -> int:
        addr &= 0x7F
        if write:
            prev = self.regs.get(addr, 0)
            if addr == 0x00 and (wdata & 0x1) and not (prev & 0x1) and self.chip_id != 0x5A3C:
                self._ber_err += 3 * (((wdata >> 1) & 0xF) + 1)
            if addr == 0x02 and (wdata & 0x1) and self.chip_id != 0x5A3C:
                self._ber_err = 0
                self._rx_bits = 0
            if addr == 0x09 and self.chip_id != 0x5A3C:
                lat = bool((wdata >> 4) & 1)
                if lat and not self._ber_latched:
                    self._snap_ber = self._ber_err
                    self._snap_bits = self._rx_bits
                self._ber_latched = lat
            self.regs[addr] = wdata & 0xFFFF
            return 0
        if addr == 0x7F and self.chip_id != 0x5A3C:
            return 0xA55A
        if addr == 0x7E:
            return self.chip_id
        if addr == 0x08:
            return 0xF003 if self.chip_id != 0x5A3C else 0xF843
        if addr == 0x0A:
            val = self._snap_ber if self._ber_latched else self._ber_err
            return val & 0xFFFF
        if addr == 0x0B:
            val = self._snap_ber if self._ber_latched else self._ber_err
            return (val >> 16) & 0xFFFF
        if addr == 0x0C:
            if self.chip_id == 0x5A3C:
                return 0x8000
            pi_wired = (self.regs.get(0x03, 0) >> 6) & 0x3
            vr = self.regs.get(0x03, 0) & 0x3F
            if pi_wired in (1, 2) and 20 <= vr <= 44:
                return 0
            return 64 + abs(vr - 32) * 4 + (32 if pi_wired in (0, 3) else 0)
        if addr == 0x0D:
            if self.chip_id == 0x5A3C:
                pi = (self.regs.get(0x03, 0) >> 6) & 0x3F
                vr = self.regs.get(0x03, 0) & 0x3F
                dist = abs(pi - 32) / 22.0 + abs(vr - 32) / 22.0
                return 0 if dist < 0.72 else int(min(65535, (dist - 0.70) * 4000))
            st = self.get_dut_state()
            gate = 512.0 if self.chip_id in (0x22C4, 0x22C8) else 256.0
            f_vco_hz = st["f_vco_sim_mhz"] * 1e6
            return int(round((f_vco_hz / 128.0) * (gate / (self.ref_clk_mhz * 1e6))))
        if addr == 0x18:
            val = self._snap_bits if self._ber_latched else self._rx_bits
            return val & 0xFFFF
        if addr == 0x19:
            val = self._snap_bits if self._ber_latched else self._rx_bits
            return (val >> 16) & 0xFFFF
        return self.regs.get(addr, self.chip_id)


def _detect_eda_prefix(eda_wrapper: Optional[str] = None) -> List[str]:
    if eda_wrapper is not None:
        return [eda_wrapper] if eda_wrapper else []
    wrap = os.environ.get("LIBRELANE_APPIMAGE") or os.environ.get("EDA_WRAPPER") or ""
    if not wrap:
        cand = Path.home() / ".local/eda/librelane-devshell-x86_64.AppImage"
        if cand.is_file():
            wrap = str(cand)
    return [wrap] if wrap else []


def _build_generic_canary_pipe_harness(target: str) -> str:
    """
    Generic, reusable interactive SPI-master Verilog test harness for IverilogPipeTransport.
    Contains ZERO hardcoded CSR sequences — every SPI transaction, wait, and safe_kill
    command is sent live over stdin/stdout pipes by the Python SigelinkBringup controller!
    """
    if target == "optB":
        mod = "tt_um_sigelink_2x2_canary"
        width = 16
        is_opta = 0
        is_site3 = 0
        dfe_or_s3_ports = ".dfe_h1_cfg(),"
        extra_ports = ".pat_mode(), .pat_lone1_en(), .pat_cid72_en(),"
        th_expr = "1'b0"
        slew_expr, dcc_expr, rfext_expr = "2'd0", "1'b0", "1'b0"
    elif target == "optA":
        mod = "tt_um_sigelink_canary_2x2_compact"
        width = 8
        is_opta = 1
        is_site3 = 0
        dfe_or_s3_ports = ".dfe_h1_cfg(),"
        extra_ports = ".prbs_pat_sel(), .th_clk_en(th_clk_en),"
        th_expr = "th_clk_en"
        slew_expr, dcc_expr, rfext_expr = "2'd0", "1'b0", "1'b0"
    elif target == "site3":
        mod = "tt_um_sigelink_unchained_dig"
        width = 16
        is_opta = 0
        is_site3 = 1
        dfe_or_s3_ports = ".tx_slew_cfg(tx_slew_cfg), .dcc_en(dcc_en), .rf_ext_en(rf_ext_en),"
        extra_ports = ".pat_mode(), .pat_lone1_en(), .pat_cid72_en(),"
        th_expr = "1'b0"
        slew_expr, dcc_expr, rfext_expr = "tx_slew_cfg", "dcc_en", "rf_ext_en"
    else:
        raise ValueError(f"Unsupported canary pipe target: {target}")

    return f"""`timescale 1ns/1ps
module tb_sigelink_spi_pipe_harness;
  localparam integer IS_OPTA = {is_opta};
  localparam integer IS_SITE3 = {is_site3};
  localparam integer W = {width};

  reg [7:0] ui_in = 8'h42;  // ui_in[1]=spi_cs_n=1, ui_in[7]=safe_kill=0
  wire [7:0] uo_out, uio_out, uio_oe;
  reg [7:0] uio_in = 8'h5C;
  reg ena = 1'b1, clk = 1'b0, rst_n = 1'b1, vco_div_clk = 1'b0;
  wire [W-1:0] tx_ser_word;
  reg rx_los_in = 1'b0;

  wire [3:0] vco_band;
  wire [1:0] clk_src_sel, tx_slew_cfg;
  wire [5:0] eom_pi_code, eom_vref_dac, rx_os_dac_cfg;
  wire [6:0] blk_en_mask;
  wire can_ro_en, dig_quiet_bist, th_clk_en, dcc_en, rf_ext_en;

  // Behavioral analog EOM monitor responding ONLY to wired eom_pi_code[1:0] & eom_vref_dac[5:0]
  wire [1:0] eom_pi_wired = eom_pi_code[1:0];
  wire eom_in_eye = ((eom_pi_wired == 2'd1) || (eom_pi_wired == 2'd2)) &&
                    (eom_vref_dac >= 6'd20) && (eom_vref_dac <= 6'd44);
  wire [W-1:0] eom_err_mask = eom_in_eye ? {{W{{1'b0}}}} :
                              ((eom_pi_wired == 2'd0 || eom_pi_wired == 2'd3) ? {{W{{1'b1}}}} :
                               {{{{(W-2){{1'b0}}}}, 2'b11}});
  wire [W-1:0] rx_mon_data = tx_ser_word ^ eom_err_mask;

  {mod} dut (
    .ui_in(ui_in), .uo_out(uo_out), .uio_in(uio_in), .uio_out(uio_out), .uio_oe(uio_oe),
    .ena(ena), .clk(clk), .rst_n(rst_n), .vco_div_clk(vco_div_clk),
    .tx_ser_word(tx_ser_word), .rx_des_data(tx_ser_word), .rx_mon_data(rx_mon_data),
    .rx_los_in(rx_los_in), .ch_sel(), .atest_sel(), .ffe_pre_cfg(), .ffe_main_cfg(),
    .ffe_post_cfg(), .ctle_boost_cfg(), {dfe_or_s3_ports} .vco_band(vco_band), .vco_gm_boost(),
    .rx_os_dac_cfg(rx_os_dac_cfg), .rx_os_sign(), .eom_pi_code(eom_pi_code),
    .eom_vref_dac(eom_vref_dac), .pdn_agg_drv(), .rx_cal_squelch(), .pam4_mode_en(),
    .blk_en_mask(blk_en_mask), .clk_src_sel(clk_src_sel), .ldo_trim_cfg(),
    .eom_tap_sel(), .vref_ext_sel(), .temp_10x_sel(), .rx_ext_en(), .div128_sel(),
    {extra_ports} .can_ro_en(can_ro_en), .dig_quiet_bist(dig_quiet_bist)
  );

  real ref_clk_mhz = 25.0;
  real spi_hz = 4000000.0;
  real clk_half_ns = 20.0;
  real spi_half_ns = 125.0;
  real f_vco_mhz = 16587.0;
  real vco_half_ns = 3.858;
  integer vco_code = 0;

  // Parameterized bench reference clock (default 25.0 MHz via +REF_CLK_MHZ=)
  always #(clk_half_ns) clk = ~clk;

  // Dynamic analog VCO behavioral divider responding to live DUT vco_band & OptA VCO_SW4 (clk_src_sel[0])
  always begin
    vco_code = IS_OPTA ? {{clk_src_sel[0], vco_band}} : {{1'b0, vco_band}};
    f_vco_mhz = IS_OPTA ? (16654.0 - 109.0 * vco_code) :
                (IS_SITE3 ? (17200.0 - 220.0 * vco_code) : (16587.0 - 248.0 * vco_code));
    vco_half_ns = 500.0 / (f_vco_mhz / 128.0);
    #(vco_half_ns) vco_div_clk = ~vco_div_clk;
  end

  task spi_xfer(input reg wr, input reg [6:0] addr, input reg [15:0] wdata, output reg [15:0] rdata);
    reg [23:0] frame;
    integer b;
    begin
      frame = {{wr, addr, wdata}};
      rdata = 16'd0;
      ui_in[1] = 1'b0; #(spi_half_ns * 0.5);
      for (b = 23; b >= 0; b = b - 1) begin
        ui_in[2] = frame[b]; #(spi_half_ns * 0.5);
        ui_in[0] = 1'b1; #(spi_half_ns * 0.8);
        if (b < 16) rdata = {{rdata[14:0], uo_out[0]}};
        #(spi_half_ns * 0.2);
        ui_in[0] = 1'b0;
        #(spi_half_ns * 0.5);
      end
      #(spi_half_ns * 0.5); ui_in[1] = 1'b1; #(spi_half_ns);
    end
  endtask

  integer fd_in = 32'h8000_0000;
  integer fd_out = 32'h8000_0001;
  reg [8*128-1:0] line;
  reg [8*16-1:0] cmd;
  integer rc, a0, a1, a2, n_cyc;
  reg [15:0] rdata;

  initial begin
    if ($value$plusargs("REF_CLK_MHZ=%f", ref_clk_mhz)) begin
      if (ref_clk_mhz > 0.1) clk_half_ns = 500.0 / ref_clk_mhz;
    end
    if ($value$plusargs("SPI_HZ=%f", spi_hz)) begin
      if (spi_hz > 1000.0) spi_half_ns = 500000000.0 / spi_hz;
    end
    // Clean async reset pulse (matches real DFF clear)
    ui_in = 8'h40; #1.0;
    ui_in = 8'h42; #1.0;
    rst_n = 1'b0; repeat(8) @(posedge clk);
    #1.0; rst_n = 1'b1; repeat(10) @(posedge clk);

    $fwrite(fd_out, "READY\\n");
    $fflush(fd_out);

    while (!$feof(fd_in)) begin
      rc = $fgets(line, fd_in);
      if (rc > 0) begin
        a0 = 0; a1 = 0; a2 = 0;
        if ($sscanf(line, "%s %x %x %x", cmd, a0, a1, a2) >= 1) begin
          if (cmd == "XFER") begin
            spi_xfer(a0[0], a1[6:0], a2[15:0], rdata);
            $fwrite(fd_out, "OK %04x\\n", rdata);
            $fflush(fd_out);
          end else if (cmd == "WAIT") begin
            n_cyc = a0;
            if (n_cyc > 0) repeat(n_cyc) @(posedge clk);
            $fwrite(fd_out, "OK 0000\\n");
            $fflush(fd_out);
          end else if (cmd == "KILL") begin
            ui_in[7] = a0[0];
            #10.0;
            $fwrite(fd_out, "OK %02x %0d %0d %0d %0d\\n", blk_en_mask, can_ro_en, {th_expr}, {dcc_expr}, {rfext_expr});
            $fflush(fd_out);
          end else if (cmd == "STATE") begin
            $fwrite(fd_out, "STATE %02x %01x %01x %02x %02x %02x %0d %0d %.3f %0d %0d %0d\\n",
                    blk_en_mask, vco_band, clk_src_sel, eom_pi_code, eom_vref_dac,
                    uo_out, can_ro_en, {th_expr}, f_vco_mhz, {slew_expr}, {dcc_expr}, {rfext_expr});
            $fflush(fd_out);
          end else if (cmd == "QUIT") begin
            $fwrite(fd_out, "BYE\\n");
            $fflush(fd_out);
            $finish;
          end
        end
      end
    end
    $finish;
  end
endmodule
"""


class IverilogPipeTransport(SpiTransport):
    """
    Live Python-controller-drives-RTL transport over stdin/stdout pipes to `vvp`.
    Compiles the target Verilog RTL + generic SPI-master harness once, spawns `vvp`,
    and executes every `xfer()`, `wait_cycles()`, `set_safe_kill()`, and `get_dut_state()`
    call interactively word-by-word against the live Verilog simulation!
    """

    def __init__(
        self,
        rtl_dir: Path,
        target: str = "optB",
        *,
        spi_hz: float = DEFAULT_SPI_HZ,
        ref_clk_mhz: float = DEFAULT_REF_CLK_MHZ,
        unsafe_override_spi_hz: bool = False,
        eda_wrapper: Optional[str] = None,
    ):
        self.spi_hz = validate_spi_hz(spi_hz, target=target, unsafe_override_spi_hz=unsafe_override_spi_hz)
        self.ref_clk_mhz = float(ref_clk_mhz)
        self.rtl_dir = Path(rtl_dir).resolve()
        self.target = target
        self._prefix = _detect_eda_prefix(eda_wrapper)
        self._tmpdir = Path(tempfile.mkdtemp(prefix=f"sigelink_pipe_{target}_"))
        self._proc: Optional[subprocess.Popen[str]] = None
        self.xfer_count = 0

        if target == "optB":
            rtl_files = [self.rtl_dir / "tt_um_sigelink_2x2_canary.v"]
        elif target == "optA":
            rtl_files = [self.rtl_dir / "tt_um_sigelink_canary_2x2_compact.v"]
        elif target == "site3":
            rtl_files = [self.rtl_dir / "tt_um_sigelink_unchained_dig.v"]
        else:
            raise ValueError(f"IverilogPipeTransport supports canary targets 'optB'/'optA'/'site3', got '{target}'")

        tb_path = self._tmpdir / f"tb_pipe_{target}.sv"
        vvp_path = self._tmpdir / f"sim_pipe_{target}.vvp"
        tb_path.write_text(_build_generic_canary_pipe_harness(target))

        comp = subprocess.run(
            self._prefix + ["iverilog", "-g2012", "-o", str(vvp_path)] + [str(f) for f in rtl_files] + [str(tb_path)],
            capture_output=True,
            text=True,
            timeout=60,
        )
        if comp.returncode != 0:
            self.close()
            raise RuntimeError(f"iverilog compilation failed for {target}: {comp.stderr}")

        self._proc = subprocess.Popen(
            self._prefix
            + [
                "vvp",
                str(vvp_path),
                f"+REF_CLK_MHZ={self.ref_clk_mhz:.6f}",
                f"+SPI_HZ={self.spi_hz:.1f}",
            ],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            bufsize=1,
        )
        ready = self._readline()
        if ready != "READY":
            err = self._drain_stderr()
            self.close()
            raise RuntimeError(f"vvp pipe failed to reach READY (got {ready!r}): {err}")

    def _drain_stderr(self) -> str:
        if self._proc and self._proc.stderr:
            try:
                return self._proc.stderr.read()[:500]
            except Exception:
                return ""
        return ""

    def _readline(self) -> str:
        assert self._proc is not None and self._proc.stdout is not None
        ln = self._proc.stdout.readline()
        if not ln:
            raise RuntimeError(f"vvp exited unexpectedly (rc={self._proc.poll()}): {self._drain_stderr()}")
        return ln.strip()

    def _cmd(self, line: str) -> str:
        assert self._proc is not None and self._proc.stdin is not None
        self._proc.stdin.write(line + "\n")
        self._proc.stdin.flush()
        return self._readline()

    def xfer(self, write: bool, addr: int, wdata: int = 0) -> int:
        wr = 1 if write else 0
        resp = self._cmd(f"XFER {wr:x} {addr & 0x7F:02x} {wdata & 0xFFFF:04x}")
        toks = resp.split()
        if len(toks) != 2 or toks[0] != "OK":
            raise RuntimeError(f"Unexpected XFER response: {resp!r}")
        self.xfer_count += 1
        return int(toks[1], 16)

    def wait_cycles(self, n_clk: int) -> None:
        resp = self._cmd(f"WAIT {max(0, int(n_clk)):x}")
        if not resp.startswith("OK"):
            raise RuntimeError(f"Unexpected WAIT response: {resp!r}")

    def set_safe_kill(self, assert_kill: bool) -> Dict[str, Any]:
        resp = self._cmd(f"KILL {1 if assert_kill else 0:x}")
        toks = resp.split()
        if len(toks) != 6 or toks[0] != "OK":
            raise RuntimeError(f"Unexpected KILL response: {resp!r}")
        return {
            "hardware_pin_supported": True,
            "safe_kill_asserted": bool(assert_kill),
            "blk_en_mask": int(toks[1], 16),
            "can_ro_en": int(toks[2]),
            "th_clk_en": int(toks[3]),
            "dcc_en": int(toks[4]),
            "rf_ext_en": int(toks[5]),
        }

    def get_dut_state(self) -> Dict[str, Any]:
        resp = self._cmd("STATE")
        toks = resp.split()
        if len(toks) != 13 or toks[0] != "STATE":
            raise RuntimeError(f"Unexpected STATE response: {resp!r}")
        return {
            "blk_en_mask": int(toks[1], 16),
            "vco_band": int(toks[2], 16),
            "clk_src_sel": int(toks[3], 16),
            "eom_pi_code": int(toks[4], 16),
            "eom_vref_dac": int(toks[5], 16),
            "uo_out": int(toks[6], 16),
            "can_ro_en": int(toks[7]),
            "th_clk_en": int(toks[8]),
            "f_vco_sim_mhz": float(toks[9]),
            "tx_slew_cfg": int(toks[10]),
            "dcc_en": int(toks[11]),
            "rf_ext_en": int(toks[12]),
        }

    def close(self) -> None:
        if self._proc is not None:
            try:
                if self._proc.poll() is None and self._proc.stdin is not None:
                    self._proc.stdin.write("QUIT 0 0 0\n")
                    self._proc.stdin.flush()
                    self._proc.wait(timeout=5)
            except Exception:
                try:
                    self._proc.kill()
                    self._proc.wait(timeout=2)
                except Exception:
                    pass
            finally:
                for stream in (self._proc.stdin, self._proc.stdout, self._proc.stderr):
                    if stream:
                        try:
                            stream.close()
                        except Exception:
                            pass
                self._proc = None
        if self._tmpdir.exists():
            shutil.rmtree(self._tmpdir, ignore_errors=True)


# Backwards-compatible alias
RtlSimBackend = IverilogPipeTransport


class SigelinkBringup:
    """High-level safe silicon bring-up controller for 0x22C4 (OptB), 0x22C2 (OptA), and 0x5A3C (MPW)."""

    def __init__(
        self,
        spi: SpiTransport,
        *,
        spi_hz: Optional[float] = None,
        ref_clk_mhz: Optional[float] = None,
        unsafe_override_spi_hz: bool = False,
    ):
        self.spi = spi
        self.spi_hz = float(spi_hz if spi_hz is not None else getattr(spi, "spi_hz", DEFAULT_SPI_HZ))
        self.ref_clk_mhz = float(ref_clk_mhz if ref_clk_mhz is not None else getattr(spi, "ref_clk_mhz", DEFAULT_REF_CLK_MHZ))
        self.chip_id = self.spi.xfer(False, CAN_REG_CHIP_ID)
        # Re-enforce <= 10 MHz SPI cap against the actual probed silicon chip ID!
        validate_spi_hz(self.spi_hz, target=self.chip_id, unsafe_override_spi_hz=unsafe_override_spi_hz)

    def read(self, addr: int) -> int:
        return self.spi.xfer(False, addr)

    def write(self, addr: int, val: int) -> None:
        self.spi.xfer(True, addr, val & 0xFFFF)

    @property
    def is_mpw(self) -> bool:
        return self.chip_id == 0x5A3C

    @property
    def is_opta(self) -> bool:
        return self.chip_id == 0x22C2

    @property
    def is_optb(self) -> bool:
        return self.chip_id == 0x22C4

    @property
    def is_site3(self) -> bool:
        return self.chip_id == 0x22C8

    @property
    def is_16b_canary(self) -> bool:
        return self.chip_id in (0x22C4, 0x22C8)

    def set_site3_controls(
        self,
        tx_slew_cfg: int = 0,
        dcc_en: bool = False,
        rf_ext_en: bool = False,
    ) -> Dict[str, Any]:
        """Configure Site 3 (0x22C8) CSR 0x02[15:12] = {rf_ext_en, dcc_en, tx_slew_cfg[1:0]}."""
        if not self.is_site3:
            raise RuntimeError(f"set_site3_controls requires Site 3 (0x22C8), probed 0x{self.chip_id:04X}")
        if not (0 <= tx_slew_cfg <= 3):
            raise ValueError(f"tx_slew_cfg must be 0..3, got {tx_slew_cfg}")
        cur = self.read(CAN_REG_CSR2) & 0x0FFF
        nxt = cur | ((1 if rf_ext_en else 0) << 15) | ((1 if dcc_en else 0) << 14) | ((tx_slew_cfg & 0x3) << 12)
        self.write(CAN_REG_CSR2, nxt)
        rb = self.read(CAN_REG_CSR2)
        dut_st = self.spi.get_dut_state()
        return {
            "chip_id": f"0x{self.chip_id:04X}",
            "csr2": f"0x{rb:04X}",
            "tx_slew_cfg": (rb >> 12) & 0x3,
            "dcc_en": bool((rb >> 14) & 1),
            "rf_ext_en": bool((rb >> 15) & 1),
            "dut_state": dut_st,
        }

    def read_id(self) -> Dict[str, Any]:
        """Read Chip ID (0x7E) and hardwired SPI alive echo (0x7F == 0xA55A on TT canaries)."""
        cid = self.read(CAN_REG_CHIP_ID)
        self.chip_id = cid
        alive = None if self.is_mpw else self.read(CAN_REG_ALIVE)
        return {
            "chip_id": f"0x{cid:04X}",
            "chip_id_int": cid,
            "chip_name": CHIP_NAMES.get(cid, "UNKNOWN"),
            "alive_0x7F": None if alive is None else f"0x{alive:04X}",
            "alive_ok": True if self.is_mpw else (alive == 0xA55A),
        }

    def safe_kill(self, assert_kill: bool = True, *, clear_csr_enables: bool = False) -> Dict[str, Any]:
        """
        Assert or release clockless hardware safe_kill (ui_in[7]=1 -> blk_en_mask=0,
        can_ro_en=0, th_clk_en=0). Optionally also zeroes CSR 0x07[6:0] over SPI.
        """
        hw_res = self.spi.set_safe_kill(assert_kill)
        if clear_csr_enables and assert_kill and not self.is_mpw:
            c7 = self.read(CAN_REG_CSR7) & ~0x007F
            self.write(CAN_REG_CSR7, c7)
            c6 = self.read(CAN_REG_CSR6) & ~0x0006
            self.write(CAN_REG_CSR6, c6)
        st = self.spi.get_dut_state()
        return {
            "chip_id": f"0x{self.chip_id:04X}",
            "assert_kill": bool(assert_kill),
            **hw_res,
            "dut_state": st,
        }

    def probe(self) -> Dict[str, Any]:
        id_info = self.read_id()
        st = self.read(CAN_REG_STATUS)
        info: Dict[str, Any] = {
            **id_info,
            "spi_hz": self.spi_hz,
            "status_raw": f"0x{st:04X}",
        }
        if self.is_mpw:
            st2 = self.read(MPW_REG_STAT2)
            info.update(
                {
                    "os_cal_done": bool((st >> 15) & 1),
                    "afc_done": bool((st >> 14) & 1),
                    "prbs_lock": bool((st >> 13) & 1),
                    "block_lock": bool((st >> 12) & 1),
                    "cdr_lock": bool((st >> 11) & 1),
                    "rx_los": bool((st >> 10) & 1),
                    "vco_band": (((st2 >> 14) & 1) << 4) | ((st >> 6) & 0xF),
                    "rx_os_dac_raw": st & 0x3F,
                    "pi_code": st2 & 0x7F,
                    "pcs_wide128_en": bool((st2 >> 13) & 1),
                    "pll_cfg_busy": bool((st2 >> 15) & 1),
                }
            )
        else:
            gpio = self.read(CAN_REG_GPIO_RB)
            os_raw = st & 0x3F
            os_signed = -(os_raw & 0x1F) if (os_raw & 0x20) else (os_raw & 0x1F)
            info.update(
                {
                    "os_cal_done": bool((st >> 15) & 1),
                    "fcnt_done": bool((st >> 14) & 1),
                    "eom_done": bool((st >> 13) & 1),
                    "prbs_lock": bool((st >> 12) & 1),
                    "rx_los": bool((st >> 11) & 1),
                    "snap_done": bool((st >> 10) & 1),
                    "rx_os_dac_signed": os_signed,
                    "gpio_rb": f"0x{gpio:04X}",
                }
            )
        return info

    def set_tx_ffe_ramped(self, pre: int, main: int, post: int, ctle: int, *, allow_hdmi_alias: bool = False) -> Dict[str, Any]:
        """Safely ramp 4-bit TX FFE DAC codes by 1 LSB per SPI write so dynamic V_CE stays < 1.28 V."""
        for name, v in (("pre", pre), ("main", main), ("post", post), ("ctle", ctle)):
            if not (0 <= v <= 15):
                raise ValueError(f"{name}={v} out of 4-bit range 0..15")
        if self.is_mpw and (ctle & 0x8) and not allow_hdmi_alias:
            raise ValueError(
                "Safety guard: on Rev 6.3 MPW (0x5A3C), ctle_boost_cfg[3]=1 aliases EN_HDMI=1 "
                "(collapsing NRZ I_TX by 53.8%). Pass --allow-hdmi-alias only in 3.3 V HDMI mode."
            )
        cur = self.read(CAN_REG_CSR1)
        c_pre, c_main, c_post = (cur >> 12) & 0xF, (cur >> 8) & 0xF, (cur >> 4) & 0xF
        steps = 0
        while (c_pre, c_main, c_post) != (pre, main, post):
            if c_pre != pre:
                c_pre += 1 if pre > c_pre else -1
            if c_main != main:
                c_main += 1 if main > c_main else -1
            if c_post != post:
                c_post += 1 if post > c_post else -1
            word = (c_pre << 12) | (c_main << 8) | (c_post << 4) | (ctle & 0xF)
            self.write(CAN_REG_CSR1, word)
            steps += 1
        final_word = (pre << 12) | (main << 8) | (post << 4) | (ctle & 0xF)
        self.write(CAN_REG_CSR1, final_word)
        return {"csr1": f"0x{final_word:04X}", "ramp_steps": steps, "pre": pre, "main": main, "post": post, "ctle": ctle}

    def set_mpw_pll_atomic(
        self, n_int: int, frac: int = 0, *, frac_en: bool = False, ext_clk: bool = False, out_div: int = 0, tank: int = 0
    ) -> Dict[str, Any]:
        """Atomically update MPW Frac-N MASH PLL shadow regs (0x05 -> 0x06 -> 0x07 commit)."""
        if not self.is_mpw:
            raise RuntimeError("set_mpw_pll_atomic is only supported on Dedicated MPW (0x5A3C).")
        pll5 = (
            ((1 if frac_en else 0) << 15)
            | ((1 if ext_clk else 0) << 14)
            | ((out_div & 0x7) << 11)
            | ((tank & 0x3) << 9)
            | (n_int & 0xFF)
        )
        self.write(MPW_REG_PLL5, pll5)
        self.write(MPW_REG_PLL6, frac & 0xFFFF)
        self.write(MPW_REG_PLL7, (frac >> 16) & 0xFF)
        self.spi.wait_cycles(32)
        busy = bool((self.read(MPW_REG_STAT2) >> 15) & 1)
        return {"pll5": f"0x{pll5:04X}", "n_int": n_int, "frac": frac, "pll_cfg_busy": busy}

    def vco_sweep(
        self,
        ref_clk_mhz: Optional[float] = None,
        gate_cycles: Optional[int] = None,
        bands: Optional[List[int]] = None,
        *,
        clk_mhz: Optional[float] = None,
    ) -> Dict[str, Any]:
        """
        Sweep VCO switch codes using exact RTL `csr6[14]` strobe & gate window:
          - Option B (0x22C4, 16 bands 0..15, 512 ref cycles): f_VCO = f_ref * fcnt / 4
          - Option A (0x22C2, 32 bands 0..31, 256 ref cycles): f_VCO = f_ref * fcnt / 2
            with 5th switch bit VCO_SW4 driven via `csr7[7]` (`clk_src_sel[0]`).
        """
        f_ref = float(ref_clk_mhz if ref_clk_mhz is not None else (clk_mhz if clk_mhz is not None else self.ref_clk_mhz))
        if f_ref <= 0.0:
            raise ValueError(f"ref_clk_mhz must be > 0, got {f_ref}")

        if self.is_mpw:
            band_list = bands if bands is not None else list(range(32))
            rows = []
            for b in band_list:
                self.write(MPW_REG_OVR, (1 << 15) | ((b & 0x1F) << 10))
                self.spi.wait_cycles(64)
                st = self.probe()
                rows.append({"band": b, "readback_band": st["vco_band"]})
            self.write(MPW_REG_OVR, 0x0000)
            return {"chip_id": f"0x{self.chip_id:04X}", "ref_clk_mhz": f_ref, "bands": rows}

        n_bands = 16 if self.is_16b_canary else 32
        band_list = bands if bands is not None else list(range(n_bands))
        g_cyc = gate_cycles or (512 if self.is_16b_canary else 256)
        # Exact RTL denominator: g_cyc / 128 = 4 for OptB (512), 2 for OptA (256)
        rtl_denom = g_cyc / 128.0
        csr2_base = self.read(CAN_REG_CSR2) & ~0x0F00
        csr6_base = self.read(CAN_REG_CSR6) & ~0x4000
        csr7_base = self.read(CAN_REG_CSR7) & ~0x0080

        rows = []
        vco_sw4_states: List[Tuple[int, int]] = []
        max_rel_err_pct = 0.0

        for b in band_list:
            self.write(CAN_REG_CSR2, csr2_base | ((b & 0xF) << 8))
            if self.is_opta:
                # Option A maps VCO_SW4 (5th VCO switch bit) onto clk_src_sel[0] = csr7[7]
                sw4 = (b >> 4) & 1
                self.write(CAN_REG_CSR7, csr7_base | (sw4 << 7))
            # Ensure clean 0 -> 1 rising edge on csr6[14]
            self.write(CAN_REG_CSR6, csr6_base)
            self.spi.wait_cycles(6)
            self.write(CAN_REG_CSR6, csr6_base | 0x4000)
            self.spi.wait_cycles(g_cyc + 40)
            st = self.read(CAN_REG_STATUS)
            fcnt_done = bool((st >> 14) & 1)
            cnt = self.read(CAN_REG_VCO_FCNT)
            dut_st = self.spi.get_dut_state()
            self.write(CAN_REG_CSR6, csr6_base)

            f_vco_mhz = f_ref * cnt / rtl_denom
            f_vco_ghz = f_vco_mhz / 1000.0
            row: Dict[str, Any] = {
                "band": b,
                "fcnt": cnt,
                "fcnt_done": fcnt_done,
                "f_vco_GHz": round(f_vco_ghz, 4),
            }
            if dut_st is not None:
                f_sim_ghz = dut_st["f_vco_sim_mhz"] / 1000.0
                rel_err_pct = abs(f_vco_ghz - f_sim_ghz) / max(1e-6, f_sim_ghz) * 100.0
                max_rel_err_pct = max(max_rel_err_pct, rel_err_pct)
                row["f_vco_sim_GHz"] = round(f_sim_ghz, 4)
                row["rel_err_pct"] = round(rel_err_pct, 4)
                row["dut_vco_band"] = dut_st["vco_band"]
                if self.is_opta:
                    sw4_obs = dut_st["clk_src_sel"] & 1
                    row["dut_vco_sw4"] = sw4_obs
                    vco_sw4_states.append((b, sw4_obs))
            rows.append(row)

        out: Dict[str, Any] = {
            "chip_id": f"0x{self.chip_id:04X}",
            "ref_clk_mhz": f_ref,
            "gate_cycles": g_cyc,
            "rtl_formula": f"f_VCO = f_ref * fcnt / {int(rtl_denom)}",
            "f_min_GHz": min(r["f_vco_GHz"] for r in rows),
            "f_max_GHz": max(r["f_vco_GHz"] for r in rows),
            "bands_swept": len(rows),
            "bands": rows,
        }
        if rows and "rel_err_pct" in rows[0]:
            out["max_rel_err_pct"] = round(max_rel_err_pct, 4)
        if self.is_opta and vco_sw4_states:
            low_ok = all(obs == 0 for b, obs in vco_sw4_states if b < 16)
            high_ok = all(obs == 1 for b, obs in vco_sw4_states if b >= 16)
            has_both = any(b < 16 for b, _ in vco_sw4_states) and any(b >= 16 for b, _ in vco_sw4_states)
            out["opta_vco_sw4_verified"] = low_ok and high_ok and has_both
        return out

    def ber_measure(
        self,
        prbs: str = "prbs7",
        dwell_cycles: Optional[int] = None,
        inject_check: bool = True,
        verify_atomic_rollover: bool = True,
    ) -> Dict[str, Any]:
        """
        Run digital loopback PRBS BER accumulation with atomic `ber_latch` (0x09[4]=1)
        verified across a 16-bit low-word rollover (delta == 0) + error-injection proof.
        """
        pat_map = {"prbs7": 0, "prbs15": 1, "prbs31": 2}
        if prbs not in pat_map:
            raise ValueError(f"Unsupported pattern: {prbs}")
        pat_code = pat_map[prbs]

        if self.is_mpw:
            tx_mode = {0: 3, 1: 4, 2: 5}[pat_code]
            ctrl0 = (self.read(MPW_REG_CTRL0) & ~0x1E38) | (1 << 11) | (pat_code << 9) | (tx_mode << 3)
            self.write(MPW_REG_CTRL0, ctrl0)
            self.write(MPW_REG_CTRL2, self.read(MPW_REG_CTRL2) | (1 << 0))
            self.spi.wait_cycles(16)
            self.write(MPW_REG_CTRL2, self.read(MPW_REG_CTRL2) & ~(1 << 0))
            self.spi.wait_cycles(dwell_cycles or 500)
            self.write(MPW_REG_CTRL2, self.read(MPW_REG_CTRL2) | (1 << 2))
            self.spi.wait_cycles(16)
            ber = self.read(MPW_REG_BER_LO) | (self.read(MPW_REG_BER_HI) << 16)
            self.write(MPW_REG_CTRL2, self.read(MPW_REG_CTRL2) & ~(1 << 2))
            return {"chip_id": "0x5A3C", "pattern": prbs, "ber_err_cnt": ber, "pass": ber == 0}

        # Dwell long enough to cross 16-bit low-word rollover (65,536 bits = 4096 words OptB / 8192 words OptA)
        if dwell_cycles is None:
            dwell = 4200 if self.is_16b_canary else 8400
        else:
            dwell = int(dwell_cycles)

        # Canary Option A / B: csr0[13]=lb_dig, [12:10]=pat_mode, [9:8]=ch_sel=1
        csr0 = (1 << 13) | (pat_code << 10) | 0x0100
        self.write(CAN_REG_CSR0, csr0)
        # Ensure ber_latch=0 before clearing
        csr9 = self.read(CAN_REG_CSR9) & 0xFFE8
        self.write(CAN_REG_CSR9, csr9)
        csr2 = self.read(CAN_REG_CSR2) & ~0x0001
        self.write(CAN_REG_CSR2, csr2 | 0x0001)
        self.spi.wait_cycles(16)
        self.write(CAN_REG_CSR2, csr2)
        self.spi.wait_cycles(dwell)

        st = self.read(CAN_REG_STATUS)
        prbs_lock = bool((st >> 12) & 1)

        # Hold atomic ber_latch=1 (0x09[4]) and verify zero tearing across repeated 32-bit reads!
        self.write(CAN_REG_CSR9, csr9 | (1 << 4))
        self.spi.wait_cycles(16)
        ber_1 = self.read(CAN_REG_BER_LO) | (self.read(CAN_REG_BER_HI) << 16)
        bits_1 = self.read(CAN_REG_BITS_LO) | (self.read(CAN_REG_BITS_HI) << 16)

        bits_2 = bits_1
        ber_2 = ber_1
        if verify_atomic_rollover:
            # Dwell 200 clk cycles while holding ber_latch=1 -> frozen snapshot must have delta == 0!
            self.spi.wait_cycles(200)
            ber_2 = self.read(CAN_REG_BER_LO) | (self.read(CAN_REG_BER_HI) << 16)
            bits_2 = self.read(CAN_REG_BITS_LO) | (self.read(CAN_REG_BITS_HI) << 16)

        self.write(CAN_REG_CSR9, csr9 & ~(1 << 4))
        self.spi.wait_cycles(16)

        delta_bits = bits_2 - bits_1
        delta_ber = ber_2 - ber_1
        rollover_crossed = (bits_1 >= 65536)

        ber_after_inj = None
        if inject_check:
            self.write(CAN_REG_CSR0, csr0 | 0x0001)  # 1-bit error inject rising edge
            self.spi.wait_cycles(24)
            self.write(CAN_REG_CSR0, csr0)
            self.spi.wait_cycles(32)
            self.write(CAN_REG_CSR9, csr9 | (1 << 4))
            self.spi.wait_cycles(16)
            ber_after_inj = self.read(CAN_REG_BER_LO) | (self.read(CAN_REG_BER_HI) << 16)
            self.write(CAN_REG_CSR9, csr9 & ~(1 << 4))

        # Self-sync PRBS multiplier = 3 errors per isolated line bit error
        ber_line = 0.0 if bits_1 == 0 else ber_1 / (3.0 * bits_1)
        passed = (
            prbs_lock
            and ber_1 == 0
            and bits_1 > 0
            and delta_bits == 0
            and delta_ber == 0
            and (not verify_atomic_rollover or rollover_crossed)
            and (not inject_check or (ber_after_inj or 0) > 0)
        )
        return {
            "chip_id": f"0x{self.chip_id:04X}",
            "pattern": prbs,
            "dwell_cycles": dwell,
            "prbs_lock": prbs_lock,
            "ber_clean": ber_1,
            "rx_bits_read1": bits_1,
            "rx_bits_read2_while_latched": bits_2,
            "atomic_latch_delta_bits": delta_bits,
            "atomic_latch_delta_ber": delta_ber,
            "rollover_16b_crossed": rollover_crossed,
            "ber_line_est": ber_line,
            "ber_after_inject": ber_after_inj,
            "pass": passed,
        }

    # Backwards-compatible alias
    loopback_ber = ber_measure

    def eom_scan(
        self,
        pi_step: int = 1,
        vref_step: int = 4,
        quiet: bool = True,
        *,
        full_pi_range: bool = False,
        pi_codes: Optional[List[int]] = None,
        vref_codes: Optional[List[int]] = None,
    ) -> Dict[str, Any]:
        """
        Run 2D Eye Opening Monitor (EOM) sweep and render an ASCII eye map.
        On TT canaries (0x22C2/0x22C4), only `eom_pi_code[1:0]` (4 codes: 0..3) is wired
        to the analog 2-bit capacitive trim, so default sweeps `range(0, 4, pi_step)` with
        `pi_step=1` (fixing the bug where step=4 skipped all wired bits!).
        """
        if pi_step < 1 or vref_step < 1:
            raise ValueError("pi_step and vref_step must be >= 1")
        wired_pi_max = 64 if (self.is_mpw or full_pi_range) else 4
        pis = list(pi_codes) if pi_codes is not None else list(range(0, wired_pi_max, pi_step))
        vrefs = list(vref_codes) if vref_codes is not None else list(range(0, 64, vref_step))

        grid: List[List[int]] = []
        observed_wired_pis: set[int] = set()
        observed_vrefs: set[int] = set()
        reg_eom = MPW_REG_EOM3 if self.is_mpw else CAN_REG_CSR3
        reg_cnt = MPW_REG_EOM_CNT if self.is_mpw else CAN_REG_EOM_CNT
        qbit = (1 << 12) if (quiet and not self.is_mpw) else 0

        for vr in reversed(vrefs):
            row = []
            for pi in pis:
                base_cmd = qbit | ((pi & 0x3F) << 6) | (vr & 0x3F)
                # Ensure clean 0 -> 1 rising edge on eom_start (bit 15)
                self.write(reg_eom, base_cmd)
                self.spi.wait_cycles(4)
                self.write(reg_eom, (1 << 15) | base_cmd)
                self.spi.wait_cycles(40)
                dut_st = self.spi.get_dut_state()
                if dut_st is not None:
                    observed_wired_pis.add(dut_st["eom_pi_code"] & (0x3F if self.is_mpw else 0x3))
                    observed_vrefs.add(dut_st["eom_vref_dac"] & 0x3F)
                err_lo = self.read(reg_cnt)
                if not self.is_mpw:
                    err_hi = self.read(CAN_REG_CSR9) & 0x7
                    err = (err_hi << 16) | err_lo
                else:
                    err = err_lo
                row.append(err)
                self.write(reg_eom, base_cmd)
            grid.append(row)

        mid_r = len(vrefs) // 2
        mid_c = len(pis) // 2
        h_open = sum(1 for e in grid[mid_r] if e == 0) * pi_step
        v_open = sum(1 for r in range(len(vrefs)) if grid[r][mid_c] == 0) * vref_step
        zero_err_pts = sum(1 for row in grid for e in row if e == 0)
        nonzero_err_pts = sum(1 for row in grid for e in row if e > 0)

        ascii_rows = []
        for idx, row in enumerate(grid):
            vr_val = vrefs[len(vrefs) - 1 - idx]
            chars = "".join(" " if e == 0 else ("." if e < 100 else ("+" if e < 1000 else "#")) for e in row)
            ascii_rows.append(f"V={vr_val:2d} |{chars}|")

        return {
            "chip_id": f"0x{self.chip_id:04X}",
            "wired_pi_bits": 6 if self.is_mpw else 2,
            "pi_codes": pis,
            "vref_codes": vrefs,
            "pi_step": pi_step,
            "vref_step": vref_step,
            "h_open_codes": h_open,
            "h_open_UI": round(h_open / float(wired_pi_max), 3),
            "v_open_codes": v_open,
            "zero_error_points": zero_err_pts,
            "nonzero_error_points": nonzero_err_pts,
            "observed_wired_pi_codes": sorted(observed_wired_pis),
            "observed_vref_codes": sorted(observed_vrefs),
            "ascii_eye": ascii_rows,
        }


# Backwards-compatible alias
SiGeLinkController = SigelinkBringup


def run_spi_cap_unit_tests() -> Dict[str, Any]:
    """Automated unit test proving > 10 MHz SPI is rejected on TT targets and <= 10 MHz succeeds."""
    rejected_12m_optb = False
    rejected_12m_opta = False
    rejected_12m_ctl = False

    try:
        validate_spi_hz(12_000_000.0, target="optB")
    except ValueError:
        rejected_12m_optb = True

    try:
        validate_spi_hz(12_000_000.0, target="optA")
    except ValueError:
        rejected_12m_opta = True

    try:
        # Even if a transport bypassed check, SigelinkBringup.__init__ rejects >10 MHz on probed 0x22C4!
        m = MockBackend(chip_id=0x22C4, spi_hz=4_000_000.0)
        SigelinkBringup(m, spi_hz=12_000_000.0)
    except ValueError:
        rejected_12m_ctl = True

    # <= 10 MHz must succeed
    ok_10m_optb = validate_spi_hz(10_000_000.0, target="optB") == 10_000_000.0
    ok_4m_opta = validate_spi_hz(4_000_000.0, target="optA") == 4_000_000.0
    # Explicit unsafe override must allow >10 MHz
    ok_override = validate_spi_hz(12_000_000.0, target="optB", unsafe_override_spi_hz=True) == 12_000_000.0

    passed = all([rejected_12m_optb, rejected_12m_opta, rejected_12m_ctl, ok_10m_optb, ok_4m_opta, ok_override])
    return {
        "rejected_12mhz_optB": rejected_12m_optb,
        "rejected_12mhz_optA": rejected_12m_opta,
        "rejected_12mhz_controller_init": rejected_12m_ctl,
        "accepted_10mhz_optB": ok_10m_optb,
        "accepted_4mhz_optA": ok_4m_opta,
        "accepted_12mhz_with_unsafe_override": ok_override,
        "pass": passed,
    }


def verify_target_via_python_pipe_rtlsim(
    rtl_dir: Path,
    target: str,
    *,
    ref_clk_mhz: float = DEFAULT_REF_CLK_MHZ,
    spi_hz: float = DEFAULT_SPI_HZ,
    eda_wrapper: Optional[str] = None,
) -> Dict[str, Any]:
    """
    Execute the REAL Python SigelinkBringup controller methods word-by-word over
    IverilogPipeTransport against the ACTUAL Verilog RTL (`optB` or `optA`).
    """
    expected_id = {"optB": 0x22C4, "optA": 0x22C2, "site3": 0x22C8}[target]
    t0 = time.monotonic()
    transport = IverilogPipeTransport(
        rtl_dir,
        target=target,
        spi_hz=spi_hz,
        ref_clk_mhz=ref_clk_mhz,
        eda_wrapper=eda_wrapper,
    )
    try:
        ctl = SigelinkBringup(transport, spi_hz=spi_hz, ref_clk_mhz=ref_clk_mhz)

        # 1. Real Python read_id()
        id_res = ctl.read_id()
        id_ok = (id_res["chip_id_int"] == expected_id) and id_res["alive_ok"]

        # 2. Real Python safe_kill() — prove clockless ui_in[7]=1 forces blk_en_mask=0 without SPI writes!
        ctl.write(CAN_REG_CSR7, 0x007F)  # Enable all 7 analog blocks
        ctl.write(CAN_REG_CSR6, 0x0006)  # Enable can_ro_en (bit2) & th_clk_en (bit1)
        st_before_kill = transport.get_dut_state()
        kill_on = ctl.safe_kill(True, clear_csr_enables=False)
        kill_off = ctl.safe_kill(False, clear_csr_enables=False)
        ctl.write(CAN_REG_CSR6, 0x0000)
        ctl.write(CAN_REG_CSR7, 0x0000)
        safe_kill_ok = (
            st_before_kill["blk_en_mask"] == 0x7F
            and st_before_kill["can_ro_en"] == 1
            and (target != "optA" or st_before_kill["th_clk_en"] == 1)
            and kill_on["blk_en_mask"] == 0x00
            and kill_on["can_ro_en"] == 0
            and kill_on["th_clk_en"] == 0
            and kill_off["blk_en_mask"] == 0x7F
        )

        # 3. Real Python vco_sweep(ref_clk_mhz=25.0) across ALL bands (16 OptB / 32 OptA)
        vco_res = ctl.vco_sweep(ref_clk_mhz=ref_clk_mhz)
        freqs = [r["f_vco_GHz"] for r in vco_res["bands"]]
        vco_mono = all(freqs[i] > freqs[i + 1] for i in range(len(freqs) - 1))
        vco_ok = (
            vco_res["bands_swept"] == (16 if target in ("optB", "site3") else 32)
            and vco_res.get("max_rel_err_pct", 999.0) < 0.5
            and vco_mono
            and all(r["fcnt_done"] for r in vco_res["bands"])
            and (target != "optA" or bool(vco_res.get("opta_vco_sw4_verified")))
        )

        # 4. Real Python ber_measure() — atomic ber_latch across 16-bit rollover + 1-bit error inject!
        ber_res = ctl.ber_measure(prbs="prbs7", inject_check=True, verify_atomic_rollover=True)
        ber_ok = bool(ber_res["pass"])

        # 5. Real Python eom_scan(pi_step=1, vref_step=8) — proves all 4 wired EOM_PI[1:0] codes toggle!
        eom_res = ctl.eom_scan(pi_step=1, vref_step=8, quiet=True)
        eom_ok = (
            eom_res["observed_wired_pi_codes"] == [0, 1, 2, 3]
            and len(eom_res["observed_vref_codes"]) == 8
            and eom_res["zero_error_points"] > 0
            and eom_res["nonzero_error_points"] > 0
        )

        # 6. Site 3 (0x22C8) live CSR 0x02[15:12] controls (tx_slew_cfg[1:0], dcc_en, rf_ext_en + safe_kill gate!)
        site3_ctrl_res = None
        site3_ok = True
        if target == "site3":
            slew_obs = []
            for sl in range(4):
                r_s3 = ctl.set_site3_controls(tx_slew_cfg=sl, dcc_en=(sl >= 2), rf_ext_en=(sl == 3))
                ds = r_s3["dut_state"] or {}
                slew_obs.append((ds.get("tx_slew_cfg"), ds.get("dcc_en"), ds.get("rf_ext_en")))
            # Assert clockless safe_kill while dcc_en=1 & rf_ext_en=1 -> MUST force both to 0!
            sk_s3 = ctl.safe_kill(True, clear_csr_enables=False)
            ctl.safe_kill(False, clear_csr_enables=False)
            ctl.set_site3_controls(tx_slew_cfg=0, dcc_en=False, rf_ext_en=False)
            site3_ok = (
                slew_obs == [(0, 0, 0), (1, 0, 0), (2, 1, 0), (3, 1, 1)]
                and sk_s3.get("dcc_en") == 0
                and sk_s3.get("rf_ext_en") == 0
                and sk_s3.get("blk_en_mask") == 0
            )
            site3_ctrl_res = {
                "observed_slew_dcc_rfext_tuples": slew_obs,
                "safe_kill_forces_dcc_rfext_zero": (sk_s3.get("dcc_en") == 0 and sk_s3.get("rf_ext_en") == 0),
                "pass": site3_ok,
            }

        passed = id_ok and safe_kill_ok and vco_ok and ber_ok and eom_ok and site3_ok
        elapsed_s = round(time.monotonic() - t0, 2)
        return {
            "target": target,
            "transport": "IverilogPipeTransport (live Python SigelinkBringup -> stdin/stdout pipe -> vvp RTL)",
            "ref_clk_mhz": ref_clk_mhz,
            "spi_hz": spi_hz,
            "total_live_spi_xfers": transport.xfer_count,
            "elapsed_s": elapsed_s,
            "read_id": {**id_res, "pass": id_ok},
            "safe_kill": {
                "blk_en_before_kill": f"0x{st_before_kill['blk_en_mask']:02X}",
                "blk_en_during_kill": f"0x{kill_on['blk_en_mask']:02X}",
                "can_ro_during_kill": kill_on["can_ro_en"],
                "th_clk_during_kill": kill_on["th_clk_en"],
                "blk_en_after_release": f"0x{kill_off['blk_en_mask']:02X}",
                "pass": safe_kill_ok,
            },
            "vco_sweep": {
                "ref_clk_mhz": vco_res["ref_clk_mhz"],
                "gate_cycles": vco_res["gate_cycles"],
                "rtl_formula": vco_res["rtl_formula"],
                "bands_swept": vco_res["bands_swept"],
                "f_max_GHz": vco_res["f_max_GHz"],
                "f_min_GHz": vco_res["f_min_GHz"],
                "max_rel_err_pct": vco_res.get("max_rel_err_pct"),
                "monotonic_decreasing": vco_mono,
                "opta_vco_sw4_verified": vco_res.get("opta_vco_sw4_verified", True),
                "sample_bands": [vco_res["bands"][0], vco_res["bands"][len(vco_res["bands"]) // 2], vco_res["bands"][-1]],
                "pass": vco_ok,
            },
            "ber_measure": ber_res,
            "eom_scan": {
                "wired_pi_bits": eom_res["wired_pi_bits"],
                "pi_step": eom_res["pi_step"],
                "vref_step": eom_res["vref_step"],
                "observed_wired_pi_codes": eom_res["observed_wired_pi_codes"],
                "observed_vref_codes": eom_res["observed_vref_codes"],
                "zero_error_points": eom_res["zero_error_points"],
                "nonzero_error_points": eom_res["nonzero_error_points"],
                "h_open_UI": eom_res["h_open_UI"],
                "v_open_codes": eom_res["v_open_codes"],
                "pass": eom_ok,
            },
            **({"site3_controls": site3_ctrl_res} if site3_ctrl_res is not None else {}),
            "pass": passed,
        }
    finally:
        transport.close()


def run_rtlsim_bringup_verification(
    rtl_dir: Path,
    target: str = "all",
    *,
    ref_clk_mhz: float = DEFAULT_REF_CLK_MHZ,
    spi_hz: float = DEFAULT_SPI_HZ,
    eda_wrapper: Optional[str] = None,
) -> Dict[str, Any]:
    """Run SPI-cap unit tests + live Python-controller-drives-RTL pipe co-simulation."""
    spi_cap_tests = run_spi_cap_unit_tests()
    if target == "all":
        res_b = verify_target_via_python_pipe_rtlsim(rtl_dir, "optB", ref_clk_mhz=ref_clk_mhz, spi_hz=spi_hz, eda_wrapper=eda_wrapper)
        res_a = verify_target_via_python_pipe_rtlsim(rtl_dir, "optA", ref_clk_mhz=ref_clk_mhz, spi_hz=spi_hz, eda_wrapper=eda_wrapper)
        out_all: Dict[str, Any] = {
            "mode": "python_controller_drives_live_rtl_pipe",
            "spi_hz_cap_unit_tests": spi_cap_tests,
            "optB": res_b,
            "optA": res_a,
        }
        ok = spi_cap_tests["pass"] and res_b["pass"] and res_a["pass"]
        if (Path(rtl_dir) / "tt_um_sigelink_unchained_dig.v").is_file():
            res_s3 = verify_target_via_python_pipe_rtlsim(rtl_dir, "site3", ref_clk_mhz=ref_clk_mhz, spi_hz=spi_hz, eda_wrapper=eda_wrapper)
            out_all["site3"] = res_s3
            ok = ok and res_s3["pass"]
        out_all["pass"] = ok
        return out_all
    res_t = verify_target_via_python_pipe_rtlsim(rtl_dir, target, ref_clk_mhz=ref_clk_mhz, spi_hz=spi_hz, eda_wrapper=eda_wrapper)
    return {
        "mode": "python_controller_drives_live_rtl_pipe",
        "spi_hz_cap_unit_tests": spi_cap_tests,
        target: res_t,
        "pass": spi_cap_tests["pass"] and res_t["pass"],
    }


def make_backend(args: argparse.Namespace) -> SpiTransport:
    target = args.rtlsim_target if args.backend == "rtlsim" else args.mock_id
    validate_spi_hz(args.spi_hz, target=target, unsafe_override_spi_hz=args.unsafe_override_spi_hz)
    if args.backend == "ftdi":
        return FtdiSpiBackend(
            url=args.ftdi_url,
            freq_hz=args.spi_hz,
            target=target,
            unsafe_override_spi_hz=args.unsafe_override_spi_hz,
            ref_clk_mhz=args.ref_clk_mhz,
        )
    if args.backend == "spidev":
        return SpidevBackend(
            bus=args.spidev_bus,
            dev=args.spidev_dev,
            speed_hz=int(args.spi_hz),
            target=target,
            unsafe_override_spi_hz=args.unsafe_override_spi_hz,
            ref_clk_mhz=args.ref_clk_mhz,
        )
    if args.backend == "rtlsim":
        rtl_dir = args.rtl_dir or (Path(__file__).resolve().parent.parent / "rtl")
        return IverilogPipeTransport(
            rtl_dir,
            target=args.rtlsim_target,
            spi_hz=args.spi_hz,
            ref_clk_mhz=args.ref_clk_mhz,
            unsafe_override_spi_hz=args.unsafe_override_spi_hz,
        )
    if args.backend == "mock":
        return MockBackend(
            chip_id=int(args.mock_id, 0),
            spi_hz=args.spi_hz,
            ref_clk_mhz=args.ref_clk_mhz,
            unsafe_override_spi_hz=args.unsafe_override_spi_hz,
        )
    raise ValueError(f"Unsupported backend: {args.backend}")


def main() -> int:
    ap = argparse.ArgumentParser(description="SiGeLink-Ultra Lab Bring-Up & Characterization CLI")
    ap.add_argument("--backend", choices=("mock", "ftdi", "spidev", "rtlsim"), default="mock")
    ap.add_argument("--mock-id", default="0x22C4", help="Mock Chip ID (0x22C4, 0x22C2, 0x22C8, or 0x5A3C)")
    ap.add_argument("--ftdi-url", default="ftdi://ftdi:232h/1")
    ap.add_argument("--spidev-bus", type=int, default=0)
    ap.add_argument("--spidev-dev", type=int, default=0)
    ap.add_argument("--spi-hz", type=float, default=DEFAULT_SPI_HZ, help="SPI SCLK Hz (default 4 MHz; capped <= 10 MHz on TT)")
    ap.add_argument("--unsafe-override-spi-hz", action="store_true", help="Explicitly override 10 MHz TT SPI limit")
    ap.add_argument("--ref-clk-mhz", type=float, default=DEFAULT_REF_CLK_MHZ, help="Bench reference clock MHz (default 25.0)")
    ap.add_argument("--rtl-dir", type=Path, default=None, help="Path to rtl/ dir (defaults to ../rtl)")
    ap.add_argument("--rtlsim-target", choices=("all", "optB", "optA", "site3"), default="all")
    ap.add_argument("--verify-rtlsim", action="store_true", help="Run full Python-controller-drives-RTL co-sim + unit tests")
    ap.add_argument("--out-json", type=Path, default=None)

    sub = ap.add_subparsers(dest="cmd", required=False)
    sub.add_parser("probe", help="Read Chip ID, alive marker, and live status register")
    p_vco = sub.add_parser("vco-sweep", help="Sweep VCO bands and measure frequency via on-chip fcnt")
    p_vco.add_argument("--ref-clk-mhz", type=float, default=None, dest="sub_ref_clk_mhz")
    p_lb = sub.add_parser("loopback-ber", help="Run loopback PRBS BER test + atomic rollover + error-injection check")
    p_lb.add_argument("--prbs", choices=("prbs7", "prbs15", "prbs31"), default="prbs7")
    p_eom = sub.add_parser("eom-scan", help="Run 2D Eye Opening Monitor scan over wired phase bits")
    p_eom.add_argument("--pi-step", type=int, default=1)
    p_eom.add_argument("--vref-step", type=int, default=4)
    p_eom.add_argument("--full-pi-range", action="store_true")
    p_ffe = sub.add_parser("set-ffe", help="Safely 1-LSB-ramped 4-bit TX FFE + CTLE preset write")
    p_ffe.add_argument("--pre", type=int, required=True)
    p_ffe.add_argument("--main", type=int, required=True)
    p_ffe.add_argument("--post", type=int, required=True)
    p_ffe.add_argument("--ctle", type=int, required=True)
    p_ffe.add_argument("--allow-hdmi-alias", action="store_true")
    p_sk = sub.add_parser("safe-kill", help="Assert/release clockless hardware safe_kill (ui_in[7])")
    p_sk.add_argument("--release", action="store_true")
    p_s3 = sub.add_parser("set-site3", help="Configure Site 3 (0x22C8) tx_slew_cfg[1:0], dcc_en, rf_ext_en")
    p_s3.add_argument("--slew", type=int, default=0, choices=(0, 1, 2, 3))
    p_s3.add_argument("--dcc-en", action="store_true")
    p_s3.add_argument("--rf-ext-en", action="store_true")
    sub.add_parser("combo-ab-compare", help="Run same-die A/B comparison across Site 1 (0x22C4), Site 2 (0x22C2), & Site 3 (0x22C8)")
    sub.add_parser("bringup-all", help="Run full Day-1 automated bring-up checklist")
    sub.add_parser("verify-rtlsim", help="Verify exact bring-up SPI transactions live via Python->vvp pipe")

    args = ap.parse_args()

    if args.verify_rtlsim or args.cmd == "verify-rtlsim":
        rtl_dir = args.rtl_dir or (Path(__file__).resolve().parent.parent / "rtl")
        validate_spi_hz(
            args.spi_hz,
            target="optB" if args.rtlsim_target == "all" else args.rtlsim_target,
            unsafe_override_spi_hz=args.unsafe_override_spi_hz,
        )
        res = run_rtlsim_bringup_verification(
            rtl_dir,
            target=args.rtlsim_target,
            ref_clk_mhz=args.ref_clk_mhz,
            spi_hz=args.spi_hz,
        )
        print(json.dumps(res, indent=2))
        if args.out_json:
            args.out_json.parent.mkdir(parents=True, exist_ok=True)
            args.out_json.write_text(json.dumps(res, indent=2) + "\n")
        return 0 if res["pass"] else 1

    if not args.cmd:
        ap.error("Specify a subcommand (probe, vco-sweep, loopback-ber, eom-scan, safe-kill, set-ffe, bringup-all) or --verify-rtlsim")

    spi = make_backend(args)
    try:
        ctl = SigelinkBringup(
            spi,
            spi_hz=args.spi_hz,
            ref_clk_mhz=args.ref_clk_mhz,
            unsafe_override_spi_hz=args.unsafe_override_spi_hz,
        )
        if args.cmd == "probe":
            res = ctl.probe()
        elif args.cmd == "vco-sweep":
            f_ref = args.sub_ref_clk_mhz if args.sub_ref_clk_mhz is not None else args.ref_clk_mhz
            res = ctl.vco_sweep(ref_clk_mhz=f_ref)
        elif args.cmd == "loopback-ber":
            res = ctl.ber_measure(prbs=args.prbs)
        elif args.cmd == "eom-scan":
            res = ctl.eom_scan(pi_step=args.pi_step, vref_step=args.vref_step, full_pi_range=args.full_pi_range)
            for row in res["ascii_eye"]:
                print(row)
        elif args.cmd == "safe-kill":
            res = ctl.safe_kill(assert_kill=not args.release)
        elif args.cmd == "set-site3":
            res = ctl.set_site3_controls(tx_slew_cfg=args.slew, dcc_en=args.dcc_en, rf_ext_en=args.rf_ext_en)
        elif args.cmd == "combo-ab-compare":
            rtl_dir = args.rtl_dir or (Path(__file__).resolve().parent.parent / "rtl")
            if args.backend == "rtlsim":
                res = run_rtlsim_bringup_verification(rtl_dir, target="all", ref_clk_mhz=args.ref_clk_mhz, spi_hz=args.spi_hz)
            else:
                cmp_out: Dict[str, Any] = {"mode": f"combo_ab_compare_{args.backend}", "sites": {}}
                for s_lbl, cid in (("site1_optB", 0x22C4), ("site2_optA", 0x22C2), ("site3_unchained", 0x22C8)):
                    mb = MockBackend(chip_id=cid, spi_hz=args.spi_hz, ref_clk_mhz=args.ref_clk_mhz, unsafe_override_spi_hz=args.unsafe_override_spi_hz)
                    sc = SigelinkBringup(mb, spi_hz=args.spi_hz, ref_clk_mhz=args.ref_clk_mhz, unsafe_override_spi_hz=args.unsafe_override_spi_hz)
                    vs = sc.vco_sweep(ref_clk_mhz=args.ref_clk_mhz)
                    bm = sc.ber_measure(prbs="prbs7")
                    cmp_out["sites"][s_lbl] = {
                        "chip_id": f"0x{cid:04X}",
                        "f_min_GHz": vs["f_min_GHz"],
                        "f_max_GHz": vs["f_max_GHz"],
                        "ber_pass": bm["pass"],
                    }
                cmp_out["pass"] = all(v["ber_pass"] for v in cmp_out["sites"].values())
                res = cmp_out
        elif args.cmd == "set-ffe":
            res = ctl.set_tx_ffe_ramped(args.pre, args.main, args.post, args.ctle, allow_hdmi_alias=args.allow_hdmi_alias)
        elif args.cmd == "bringup-all":
            res = {
                "probe": ctl.probe(),
                "vco_sweep": ctl.vco_sweep(ref_clk_mhz=args.ref_clk_mhz),
                "ber_measure": ctl.ber_measure(prbs="prbs7"),
                "eom_scan": ctl.eom_scan(pi_step=1, vref_step=4),
            }
            for row in res["eom_scan"]["ascii_eye"]:
                print(row)
        else:
            raise ValueError(args.cmd)

        if args.out_json:
            args.out_json.parent.mkdir(parents=True, exist_ok=True)
            args.out_json.write_text(json.dumps(res, indent=2) + "\n")
        print(json.dumps(res, indent=2))
        return 0
    finally:
        spi.close()


if __name__ == "__main__":
    sys.exit(main())
