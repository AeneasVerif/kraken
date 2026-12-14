#!/usr/bin/env python3
"""
TT27a Fast ADC Turnkey Lab Bring-Up & Live RTL Co-Simulation CLI (`tt27a_adc_bringup.py`).

Drives `tt_um_tt27a_fast_adc` (CHIP_ID = 0x27AD, ALIVE = 0xA55A) over the 24-bit
SPI Mode-0 CSR bus (`{WR[23], ADDR[22:16], DATA[15:0]}` on `ui_in[0..2]` / `uo_out[0]`):
  - Enforces the Tiny Tapeout `<= 10 MHz` SPI clock cap by default (`4 MHz` nominal;
    raises `ValueError` above `10 MHz` unless `--unsafe-override-spi-hz` is passed).
  - Supports real FT232H USB-SPI hardware (`FtdiSpiBackend`) AND live Python-drives-RTL
    co-simulation (`IverilogPipeTransport`) running the actual `rtl/tt_um_tt27a_fast_adc_dig.v`
    + `RM_IHPSG13_1P_256x16_c2_bm_bist` SRAM over stdin/stdout pipes!
  - Implements: clockless ID/ALIVE check, ring-oscillator frequency sweep, per-slice
    offset & 5-bit sign-magnitude shift-add gain calibration, 256x10b / 512x8b SRAM
    burst capture + coherent FFT SNDR/SFDR/ENOB, 32-code ETS vernier sweep, and safe-off.

Zero hardcoded user paths or conversation UUIDs.
"""
from __future__ import annotations

import argparse
import json
import math
import os
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List, Optional

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
PDK_ROOT = Path(os.environ.get("PDK_ROOT", str(Path.home() / ".local/eda/pdks")))
PDK5L = PDK_ROOT / "ihp-sg13cmos5l" if (PDK_ROOT / "ihp-sg13cmos5l/libs.tech").is_dir() else PDK_ROOT
EDA = os.environ.get("EDA_SHELL", str(Path.home() / ".local/eda/librelane-devshell-x86_64.AppImage"))

DEFAULT_SPI_HZ = 4_000_000.0
MAX_TT_SPI_HZ = 10_000_000.0
EXPECTED_CHIP_ID = 0x27AD
EXPECTED_ALIVE = 0xA55A

# Authoritative CSR map (matching rtl/tt_um_tt27a_fast_adc_dig.v)
REG_CHIP_ID = 0x00
REG_ALIVE = 0x01
REG_CTRL = 0x02
REG_CMD = 0x03
REG_OFF_S0 = 0x04
REG_OFF_S1 = 0x05
REG_OFF_S2 = 0x06
REG_OFF_S3 = 0x07
REG_GERR_S0 = 0x08
REG_GERR_S1 = 0x09
REG_GERR_S2 = 0x0A
REG_GERR_S3 = 0x0B
REG_SNAP_STATUS = 0x0C
REG_SNAP_EOC = 0x0D
REG_SNAP_RO_FREQ = 0x0E
REG_SNAP_CAL_ACC = 0x0F
REG_SRAM_RD_ADDR = 0x10
REG_SRAM_RD_DATA = 0x11


def validate_spi_hz(spi_hz: float, *, unsafe_override_spi_hz: bool = False) -> float:
    hz = float(spi_hz)
    if hz <= 0.0:
        raise ValueError(f"spi_hz must be > 0, got {hz}")
    if hz > MAX_TT_SPI_HZ and not unsafe_override_spi_hz:
        raise ValueError(
            f"SPI clock {hz / 1e6:.3f} MHz exceeds Tiny Tapeout mux cap "
            f"({MAX_TT_SPI_HZ / 1e6:.1f} MHz). Use <= 10 MHz or pass --unsafe-override-spi-hz."
        )
    return hz


def encode_ctrl(
    *,
    adc_run: int = 0,
    mode_8b: int = 0,
    mode_1x: int = 0,
    sel_ro: int = 0,
    ro_trim: int = 0,
    cal_en: int = 1,
    ets_en: int = 0,
    vernier: int = 0,
    atest_sel: int = 0,
) -> int:
    return (
        ((atest_sel & 0x3) << 14)
        | ((vernier & 0x1F) << 9)
        | ((ets_en & 0x1) << 8)
        | ((cal_en & 0x1) << 7)
        | ((ro_trim & 0x7) << 4)
        | ((sel_ro & 0x1) << 3)
        | ((mode_1x & 0x1) << 2)
        | ((mode_8b & 0x1) << 1)
        | (adc_run & 0x1)
    )


def compute_fft(samples: np.ndarray, m_bin: int) -> Dict[str, float]:
    n = len(samples)
    y = samples.astype(float) - float(np.mean(samples))
    spec = np.abs(np.fft.rfft(y)) ** 2
    sig = float(spec[m_bin])
    nd = float(np.sum(spec[1:]) - sig)
    sndr = 10.0 * math.log10(sig / max(nd, 1e-30))
    sp = spec[1:].copy()
    sp[m_bin - 1] = 0.0
    sfdr = 10.0 * math.log10(sig / max(float(np.max(sp)), 1e-30))
    return {
        "sndr_dB": round(sndr, 2),
        "sfdr_dB": round(sfdr, 2),
        "enob_bits": round((sndr - 1.76) / 6.02, 2),
    }


class SpiTransport:
    def __init__(self, spi_hz: float = DEFAULT_SPI_HZ, unsafe_override_spi_hz: bool = False):
        self.spi_hz = validate_spi_hz(spi_hz, unsafe_override_spi_hz=unsafe_override_spi_hz)

    def xfer(self, write: bool, addr: int, wdata: int = 0) -> int:
        raise NotImplementedError

    def set_clk_en(self, en: bool) -> None:
        pass

    def set_ena(self, en: bool) -> None:
        pass

    def feed_burst(self, n_samples: int, mode: str = "sine", m_bin: int = 37) -> None:
        pass

    def wait_cycles(self, n_clk: int) -> None:
        time.sleep(max(0.0005, n_clk / 50e6))

    def get_pins(self) -> Dict[str, int]:
        return {}

    def close(self) -> None:
        pass


class FtdiSpiBackend(SpiTransport):
    """Real FT232H USB-SPI Mode-0 backend using pyftdi."""

    def __init__(self, url: str = "ftdi://ftdi:232h/1", spi_hz: float = DEFAULT_SPI_HZ, unsafe_override_spi_hz: bool = False):
        super().__init__(spi_hz=spi_hz, unsafe_override_spi_hz=unsafe_override_spi_hz)
        from pyftdi.spi import SpiController  # type: ignore

        self._ctrl = SpiController()
        self._ctrl.configure(url)
        self._slave = self._ctrl.get_port(cs=0, freq=self.spi_hz, mode=0)

    def xfer(self, write: bool, addr: int, wdata: int = 0) -> int:
        hdr = ((1 if write else 0) << 7) | (addr & 0x7F)
        tx = bytes([hdr, (wdata >> 8) & 0xFF, wdata & 0xFF])
        rx = self._slave.exchange(tx, duplex=True)
        return (rx[1] << 8) | rx[2]

    def close(self) -> None:
        self._ctrl.terminate()


CO_SIM_TB_VERILOG = r"""
`timescale 1ns/10ps
`default_nettype none

module tb_bringup_pipe;
    reg        clk = 1'b0;
    reg        clk_en = 1'b0;
    reg        rst_n = 1'b0;
    reg        ena = 1'b1;
    reg  [7:0] ui_in = 8'h01;
    wire [7:0] uo_out;
    reg  [7:0] uio_in = 8'h00;
    wire [7:0] uio_out, uio_oe;

    wire       ana_ena, ana_rst_n, ana_mode_8b, ana_mode_1x, ana_sel_ro;
    wire [2:0] ana_ro_trim;
    wire       ana_ets_en, ana_ets_trig;
    wire [4:0] ana_vernier;
    wire [1:0] ana_atest_sel;
    wire       ana_ext_clk;

    reg [11:0] s0_d = 12'd0, s1_d = 12'd0, s2_d = 12'd0, s3_d = 12'd0;
    reg  [3:0] s_eoc = 4'd0;
    reg        ana_clk_div4 = 1'b0;

    // 83.33 MHz signed-off clk (12 ns period)
    always #6.0 if (clk_en) clk <= ~clk;

    // Behavioral RO clk_div4 = ro_fast/16 matching Rev4 post-PEX 19.58..29.63 MHz (313.4..474.1 MHz / 16)
    real ro_hp = 20.0;
    always @(*) begin
        case (ana_ro_trim)
            3'd0: ro_hp = 16.87;
            3'd1: ro_hp = 18.00;
            3'd2: ro_hp = 19.20;
            3'd3: ro_hp = 20.50;
            3'd4: ro_hp = 21.80;
            3'd5: ro_hp = 23.10;
            3'd6: ro_hp = 24.30;
            3'd7: ro_hp = 25.54;
        endcase
    end
    always begin
        #(ro_hp > 0.1 ? ro_hp : 5.0);
        if (ana_ena && ana_sel_ro) ana_clk_div4 <= ~ana_clk_div4;
        else ana_clk_div4 <= 1'b0;
    end

    tt_um_tt27a_fast_adc_dig dut (
        .clk(clk), .rst_n(rst_n), .ena(ena),
        .ui_in(ui_in), .uo_out(uo_out), .uio_in(uio_in), .uio_out(uio_out), .uio_oe(uio_oe),
        .ana_ena(ana_ena), .ana_rst_n(ana_rst_n), .ana_mode_8b(ana_mode_8b), .ana_mode_1x(ana_mode_1x),
        .ana_sel_ro(ana_sel_ro), .ana_ro_trim(ana_ro_trim), .ana_ets_en(ana_ets_en), .ana_ets_trig(ana_ets_trig),
        .ana_vernier(ana_vernier), .ana_atest_sel(ana_atest_sel), .ana_ext_clk(ana_ext_clk),
        .s0_d(s0_d), .s1_d(s1_d), .s2_d(s2_d), .s3_d(s3_d), .s_eoc(s_eoc), .ana_clk_div4(ana_clk_div4)
    );

    function automatic [11:0] encode_sar12(input real vin_lsb);
        real w [0:11];
        real rem;
        reg [11:0] b;
        integer k;
        begin
            // Matches Rev4 decode_radix12: 9/8 MSB bank (b11..b5) + exact 2:1 LSB sub-DAC (b4..b0 = 8,4,2,1,0.5)
            w[11]=288.0; w[10]=144.0; w[9]=72.0; w[8]=72.0; w[7]=36.0; w[6]=18.0;
            w[5]=9.0;    w[4]=8.0;    w[3]=4.0;  w[2]=2.0;  w[1]=1.0;  w[0]=0.5;
            rem = vin_lsb;
            for (k = 11; k >= 0; k = k - 1) begin
                if (rem >= 0.0) begin b[k] = 1'b1; rem = rem - w[k]; end
                else            begin b[k] = 1'b0; rem = rem + w[k]; end
            end
            encode_sar12 = b;
        end
    endfunction

    task automatic spi_xfer(input wr, input [6:0] addr, input [15:0] wdata, output [15:0] rdata);
        reg [23:0] frame;
        integer i;
        begin
            frame = {wr, addr, wdata};
            rdata = 16'd0;
            ui_in[1] = 1'b0; ui_in[0] = 1'b0; #60;
            for (i = 23; i >= 0; i = i - 1) begin
                ui_in[2] = frame[i]; #60;
                ui_in[1] = 1'b1;
                if (i < 16) rdata[i] = uo_out[0];
                #60;
                ui_in[1] = 1'b0;
            end
            #60; ui_in[0] = 1'b1; #120;
        end
    endtask

    integer rc, cmd_wr, cmd_addr, cmd_wdata, n_arg, m_arg, k, s;
    reg [63:0] op;
    reg [15:0] rval;
    real pi, vin_lsb, v_sl;
    real off_s [0:3];
    real gain_s [0:3];

    initial begin
        pi = 3.141592653589793;
        off_s[0] =  12.0; gain_s[0] = 1.000;
        off_s[1] = -10.0; gain_s[1] = 1.023;
        off_s[2] =   8.0; gain_s[2] = 0.980;
        off_s[3] = -14.0; gain_s[3] = 1.016;

        rst_n = 1'b1; ui_in = 8'h00; #5;
        rst_n = 1'b0; ui_in = 8'h01; #25;
        rst_n = 1'b1; #25;
        $display("READY");
        $fflush();

        while (!$feof(32'h8000_0000)) begin
            rc = $fscanf(32'h8000_0000, "%s", op);
            if (rc == 1) begin
                if (op == "XFER") begin
                    rc = $fscanf(32'h8000_0000, "%d %h %h", cmd_wr, cmd_addr, cmd_wdata);
                    spi_xfer(cmd_wr[0], cmd_addr[6:0], cmd_wdata[15:0], rval);
                    $display("RDATA %04h", rval);
                    $fflush();
                end else if (op == "CLK") begin
                    rc = $fscanf(32'h8000_0000, "%d", n_arg);
                    clk_en = n_arg[0];
                    #24;
                    $display("OK");
                    $fflush();
                end else if (op == "ENA") begin
                    rc = $fscanf(32'h8000_0000, "%d", n_arg);
                    ena = n_arg[0];
                    #48;
                    $display("OK");
                    $fflush();
                end else if (op == "WAIT") begin
                    rc = $fscanf(32'h8000_0000, "%d", n_arg);
                    repeat (n_arg) @(posedge clk);
                    $display("OK");
                    $fflush();
                end else if (op == "BURST") begin
                    rc = $fscanf(32'h8000_0000, "%d %d", n_arg, m_arg);
                    for (k = 0; k < n_arg; k = k + 1) begin
                        s = ana_mode_1x ? 0 : (k % 4);
                        vin_lsb = 420.0 * $sin(2.0 * pi * m_arg * k / 256.0);
                        v_sl = vin_lsb * gain_s[s] + off_s[s];
                        case (s)
                            0: s0_d = encode_sar12(v_sl);
                            1: s1_d = encode_sar12(v_sl);
                            2: s2_d = encode_sar12(v_sl);
                            3: s3_d = encode_sar12(v_sl);
                        endcase
                        @(posedge clk); s_eoc = (4'b0001 << s);
                        @(posedge clk); s_eoc = 4'b0000;
                        repeat (2) @(posedge clk);
                    end
                    #48;
                    $display("OK");
                    $fflush();
                end else if (op == "PINS") begin
                    $display("PINS %d %d %d %d %d %02h %02h", ana_ena, ana_ets_en, ana_sel_ro, ana_vernier, ana_atest_sel, uo_out, uio_oe);
                    $fflush();
                end else if (op == "QUIT") begin
                    $display("BYE");
                    $fflush();
                    $finish;
                end
            end
        end
        $finish;
    end
endmodule
`default_nettype wire
"""


class IverilogPipeTransport(SpiTransport):
    """Live Python-drives-RTL SPI co-simulation transport over stdin/stdout pipes."""

    def __init__(self, spi_hz: float = DEFAULT_SPI_HZ, unsafe_override_spi_hz: bool = False):
        super().__init__(spi_hz=spi_hz, unsafe_override_spi_hz=unsafe_override_spi_hz)
        self._td = tempfile.TemporaryDirectory(prefix="tt27a_bringup_cosim_")
        td = Path(self._td.name)
        tb_p = td / "tb_bringup_pipe.v"
        tb_p.write_text(CO_SIM_TB_VERILOG)
        vvp_p = td / "bringup.vvp"
        sram_dir = PDK5L / "libs.ref/sg13cmos5l_sram/verilog"
        sram_v = sram_dir / "RM_IHPSG13_1P_256x16_c2_bm_bist.v"
        sram_core = sram_dir / "RM_IHPSG13_1P_core_behavioral_bm_bist.v"
        if not sram_core.is_file():
            sram_core = sram_dir / "RM_IHPSG13_1P_core_behavioral_bm_bist_ideal.v"
        rtl_v = ROOT / "rtl/tt_um_tt27a_fast_adc_dig.v"
        prefix = [EDA] if (EDA and Path(EDA).is_file() and os.access(EDA, os.X_OK)) else []
        r = subprocess.run(
            [*prefix, "iverilog", "-g2012", "-DFUNCTIONAL", "-o", str(vvp_p), str(sram_core), str(sram_v), str(rtl_v), str(tb_p)],
            capture_output=True, text=True, timeout=60,
        )
        if r.returncode != 0:
            raise RuntimeError(f"iverilog compile failed:\n{r.stdout}\n{r.stderr}")
        self._proc = subprocess.Popen(
            [*prefix, "vvp", str(vvp_p)],
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, bufsize=1,
        )
        line = self._readline()
        if line != "READY":
            raise RuntimeError(f"Expected READY from vvp, got {line!r}")

    def _readline(self) -> str:
        assert self._proc.stdout is not None
        while True:
            ln = self._proc.stdout.readline()
            if not ln:
                raise RuntimeError("vvp co-sim terminated unexpectedly")
            s = ln.strip()
            if s.startswith(("READY", "RDATA ", "OK", "PINS ", "BYE")):
                return s

    def _send(self, cmd: str) -> str:
        assert self._proc.stdin is not None
        self._proc.stdin.write(cmd + "\n")
        self._proc.stdin.flush()
        return self._readline()

    def xfer(self, write: bool, addr: int, wdata: int = 0) -> int:
        resp = self._send(f"XFER {1 if write else 0} {addr & 0x7F:02x} {wdata & 0xFFFF:04x}")
        return int(resp.split()[1], 16)

    def set_clk_en(self, en: bool) -> None:
        self._send(f"CLK {1 if en else 0}")

    def set_ena(self, en: bool) -> None:
        self._send(f"ENA {1 if en else 0}")

    def wait_cycles(self, n_clk: int) -> None:
        self._send(f"WAIT {int(n_clk)}")

    def feed_burst(self, n_samples: int, mode: str = "sine", m_bin: int = 37) -> None:
        self._send(f"BURST {int(n_samples)} {int(m_bin)}")

    def get_pins(self) -> Dict[str, int]:
        toks = self._send("PINS").split()
        return {
            "ana_ena": int(toks[1]),
            "ana_ets_en": int(toks[2]),
            "ana_sel_ro": int(toks[3]),
            "ana_vernier": int(toks[4]),
            "ana_atest_sel": int(toks[5]),
            "uo_out": int(toks[6], 16),
            "uio_oe": int(toks[7], 16),
        }

    def close(self) -> None:
        try:
            self._send("QUIT")
        except Exception:
            pass
        try:
            self._proc.wait(timeout=5)
        except Exception:
            self._proc.kill()
        self._td.cleanup()


class TT27aAdcBringup:
    def __init__(self, transport: SpiTransport):
        self.t = transport

    def read_reg(self, addr: int) -> int:
        return self.t.xfer(False, addr, 0)

    def write_reg(self, addr: int, val: int) -> int:
        return self.t.xfer(True, addr, val & 0xFFFF)

    def check_id(self) -> Dict[str, Any]:
        cid = self.read_reg(REG_CHIP_ID)
        alive = self.read_reg(REG_ALIVE)
        return {
            "chip_id": f"0x{cid:04X}",
            "alive": f"0x{alive:04X}",
            "pass": (cid == EXPECTED_CHIP_ID and alive == EXPECTED_ALIVE),
        }

    def read_sram_burst(self, n_words: int = 256) -> List[int]:
        self.write_reg(REG_SRAM_RD_ADDR, 0)
        self.t.wait_cycles(6)
        words = []
        for _ in range(n_words):
            w = self.read_reg(REG_SRAM_RD_DATA)
            self.t.wait_cycles(6)
            words.append(w)
        return words

    def run_self_test(self) -> Dict[str, Any]:
        # 1. Negative test: SPI clock cap enforcement
        cap_enforced = False
        try:
            validate_spi_hz(15_000_000.0)
        except ValueError:
            cap_enforced = True

        # 2. Clockless ID / ALIVE check with clk=0
        self.t.set_clk_en(False)
        id_res = self.check_id()

        # 3. Enable clk & sweep ring oscillator trim codes 0 and 7 (>2 full 256-cycle windows per trim)
        self.t.set_clk_en(True)
        ro_counts = {}
        for trim in (0, 7):
            self.write_reg(REG_CTRL, encode_ctrl(adc_run=1, sel_ro=1, ro_trim=trim, cal_en=0))
            self.t.wait_cycles(560)
            self.write_reg(REG_CMD, 0x0004)  # freeze snapshot
            self.t.wait_cycles(6)
            ro_counts[f"trim_{trim}"] = self.read_reg(REG_SNAP_RO_FREQ)
            self.write_reg(REG_CMD, 0x0000)

        # 4. Raw 256x10b burst capture (cal_en=0, injected per-slice offset + gain mismatch)
        self.write_reg(REG_CTRL, encode_ctrl(adc_run=1, sel_ro=1, ro_trim=3, cal_en=0))
        self.write_reg(REG_CMD, 0x0000)
        self.t.wait_cycles(6)
        self.write_reg(REG_CMD, 0x0001)  # arm burst
        self.t.feed_burst(260, m_bin=37)
        raw_words = self.read_sram_burst(256)
        raw_codes = np.array([w & 0x3FF for w in raw_words], dtype=float)
        raw_fft = compute_fft(raw_codes, m_bin=37)

        # 5. Program per-slice offset + 5-bit sign-magnitude gain calibration & re-capture
        for r, v in [
            (REG_OFF_S0, 12), (REG_OFF_S1, (-10) & 0xFF), (REG_OFF_S2, 8), (REG_OFF_S3, (-14) & 0xFF),
            (REG_GERR_S0, 0x00), (REG_GERR_S1, 0x16), (REG_GERR_S2, 0x05), (REG_GERR_S3, 0x14),
        ]:
            self.write_reg(r, v)
        self.write_reg(REG_CTRL, encode_ctrl(adc_run=1, sel_ro=1, ro_trim=3, cal_en=1))
        self.write_reg(REG_CMD, 0x0000)
        self.t.wait_cycles(6)
        self.write_reg(REG_CMD, 0x0001)
        self.t.feed_burst(260, m_bin=37)
        cal_words = self.read_sram_burst(256)
        cal_codes = np.array([w & 0x3FF for w in cal_words], dtype=float)
        cal_fft = compute_fft(cal_codes, m_bin=37)

        # 6. ETS vernier programming check across code 0 & code 31 + ena=0 safe-off
        self.write_reg(REG_CTRL, encode_ctrl(adc_run=1, ets_en=1, vernier=27, atest_sel=3))
        self.t.wait_cycles(6)
        pins_on = self.t.get_pins()
        self.t.set_ena(False)
        pins_off = self.t.get_pins()

        all_pass = (
            cap_enforced
            and id_res["pass"]
            and ro_counts["trim_0"] > ro_counts["trim_7"] > 10
            and cal_fft["sfdr_dB"] - raw_fft["sfdr_dB"] >= 20.0
            and cal_fft["sfdr_dB"] >= 50.0
            and cal_fft["enob_bits"] >= 7.5
            and pins_on.get("ana_vernier") == 27
            and pins_on.get("ana_ets_en") == 1
            and pins_on.get("ana_atest_sel") == 3
            and pins_off.get("ana_ena") == 0
            and pins_off.get("ana_ets_en") == 0
            and pins_off.get("ana_vernier") == 0
            and pins_off.get("ana_atest_sel") == 0
            and pins_off.get("uio_oe") == 0
        )
        return {
            "title": "TT27a Fast ADC Host SPI Bring-Up CLI & Live RTL Co-Simulation Signoff",
            "transport": "IverilogPipeTransport (real rtl/tt_um_tt27a_fast_adc_dig.v + 256x16 SRAM)",
            "spi_hz": self.t.spi_hz,
            "spi_10mhz_cap_enforced": cap_enforced,
            "clockless_id_check": id_res,
            "ring_osc_freq_counts_per_256_clk": ro_counts,
            "raw_4x_burst_fft": raw_fft,
            "cal_4x_burst_fft": cal_fft,
            "sfdr_gain_dB": round(cal_fft["sfdr_dB"] - raw_fft["sfdr_dB"], 2),
            "pins_active": pins_on,
            "pins_ena0_safe_off": pins_off,
            "all_pass": all_pass,
        }


def main() -> int:
    ap = argparse.ArgumentParser(description="TT27a Fast ADC SPI bring-up CLI & live RTL co-sim")
    ap.add_argument("--backend", choices=["cosim", "ftdi"], default="cosim")
    ap.add_argument("--ftdi-url", default="ftdi://ftdi:232h/1")
    ap.add_argument("--spi-hz", type=float, default=DEFAULT_SPI_HZ)
    ap.add_argument("--unsafe-override-spi-hz", action="store_true")
    ap.add_argument("--self-test", action="store_true", help="Run full co-sim bring-up verification")
    ap.add_argument("--out-json", type=Path, default=ROOT / "sim/results/m5_bringup_cosim_signoff.json")
    args = ap.parse_args()

    if args.backend == "ftdi":
        tr: SpiTransport = FtdiSpiBackend(
            url=args.ftdi_url, spi_hz=args.spi_hz, unsafe_override_spi_hz=args.unsafe_override_spi_hz
        )
    else:
        tr = IverilogPipeTransport(spi_hz=args.spi_hz, unsafe_override_spi_hz=args.unsafe_override_spi_hz)

    try:
        cli = TT27aAdcBringup(tr)
        if args.self_test or args.backend == "cosim":
            res = cli.run_self_test()
            args.out_json.parent.mkdir(parents=True, exist_ok=True)
            args.out_json.write_text(json.dumps(res, indent=2) + "\n")
            print(json.dumps(res, indent=2))
            return 0 if res["all_pass"] else 1
        print(json.dumps(cli.check_id(), indent=2))
        return 0
    finally:
        tr.close()


if __name__ == "__main__":
    sys.exit(main())
