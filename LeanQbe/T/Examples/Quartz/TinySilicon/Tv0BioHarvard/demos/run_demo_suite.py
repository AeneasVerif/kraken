#!/usr/bin/env python3
"""
TV0Bio-Harvard Programmable I/O Protocol Emulation Demo Suite — Master Runner
=============================================================================
One-command reproducible builder, wire-level RTL verifier, Verilator 12 ms NLP
verifier, and Dual-PDK Post-GRT Slow SDF (`1.08V 125C`, `5.44 ns` SRAM)
gate-level cross-checker targeting the locked 1,259-FF `TV0Bio-Harvard` ASIC
(`2b7251cd7` / `e819a7517`, ZERO RTL edits).

All builds and simulations run strictly bounded via:
  systemd-run --user --scope --quiet -p MemoryMax=4G -p MemorySwapMax=0 -p CPUQuota=200%

Usage:
  python3 run_demo_suite.py                   # Build + verify all 6 tracks (12 RTL runs + 12ms Verilator)
  python3 run_demo_suite.py --gls             # Also run all 4 Post-GRT Slow SDF GLS cross-checks!
  python3 run_demo_suite.py --track 3         # Run a single track (1..6)
  python3 run_demo_suite.py --only t4_eth10baset
"""
import argparse
import concurrent.futures
import json
import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

SUITE_ROOT = Path(__file__).resolve().parent
SDK_DIR = SUITE_ROOT / "sdk"
SIM_DIR = SUITE_ROOT / "sim"
DEMOS_DIR = SUITE_ROOT / "demos"
BUILD_DIR = SUITE_ROOT / "build"
RESULTS_DIR = SUITE_ROOT / "results"
LOGS_DIR = RESULTS_DIR / "logs"

sys.path.insert(0, str(SDK_DIR))
from build_fw import build_firmware  # noqa: E402

# ---------------------------------------------------------------------------
# Portable Environment-Driven Asset Resolution (with local dev fallbacks)
#   TV0BIO_RTL      : Path to tt_um_tv0bio_harvard Verilog RTL
#   TV0BIO_APPIMAGE : Path to LibreLane devshell AppImage (optional; uses PATH if unset/missing)
#   TV0BIO_CLANG_DIR: Path to LLVM bin directory (optional; auto-detected in sdk/build_fw.py)
#   TV0BIO_GLS_ROOT : Root directory holding Post-GRT netlists & SDF cache (optional)
#   TV0BIO_PDK_C5   : Path to ihp-sg13cmos5l PDK root
#   TV0BIO_PDK_G2   : Path to ihp-sg13g2 PDK root
#   TV0BIO_FF_LOCK  : Expected single-chip FF count for GLS lock check (default: 1259)
# ---------------------------------------------------------------------------
_DEFAULT_SCRATCH = Path("/usr/local/google/home/andreser/.gemini/jetski/brain/8b3a9b9f-f6a6-4ef5-b459-89e41997c914/scratch")
GLS_ROOT = Path(os.environ.get("TV0BIO_GLS_ROOT", str(_DEFAULT_SCRATCH)))


def _resolve_rtl() -> Path:
    if os.environ.get("TV0BIO_RTL"):
        return Path(os.environ["TV0BIO_RTL"])
    for cand in [
        SUITE_ROOT / "rtl/tt_um_tv0bio_harvard.v",
        SUITE_ROOT.parent / "rtl/tt_um_tv0bio_harvard.v",
        SUITE_ROOT.parent / "tools/tt_um_tv0bio_harvard.v",
        GLS_ROOT / "pass5bc_hardened/tt_um_tv0bio_harvard_p5bc_hard.v",
    ]:
        if cand.exists():
            return cand
    return GLS_ROOT / "pass5bc_hardened/tt_um_tv0bio_harvard_p5bc_hard.v"


GOLDEN_RTL = _resolve_rtl()
NL_C5_POSTGRT = Path(os.environ.get(
    "TV0BIO_NL_C5",
    str(GLS_ROOT / "fmax_campaign/wave4_ttihp27a_hillclimb/runs/R18_FIX_areaN8_f312_h020_t2/out.nl.v"),
))
NL_G2_POSTGRT = Path(os.environ.get(
    "TV0BIO_NL_G2",
    str(GLS_ROOT / "champion_synth_2b7251/sg13g2_wave5/runs/Run36_fmax_noDlyCrit_HU0p25/out.nl.v"),
))
SDF_CACHE = Path(os.environ.get("TV0BIO_SDF_CACHE", str(GLS_ROOT / "silicon_risk_sim/track_s3/sdf_cache")))
SDF_C5_SLOW = Path(os.environ.get("TV0BIO_SDF_C5", str(SDF_CACHE / "c5_r18_postgrt_slow.sdf")))
SDF_G2_SLOW = Path(os.environ.get("TV0BIO_SDF_G2", str(SDF_CACHE / "g2_run36_postgrt_slow.sdf")))
SRAM_C5_SLOW = Path(os.environ.get("TV0BIO_SRAM_C5", str(SDF_CACHE / "sram_c5_slow.v")))
SRAM_G2_SLOW = Path(os.environ.get("TV0BIO_SRAM_G2", str(SDF_CACHE / "sram_g2_slow.v")))
FF_LOCK = int(os.environ.get("TV0BIO_FF_LOCK", "1259"))

_APPIMAGE_ENV = os.environ.get("TV0BIO_APPIMAGE", os.path.expanduser("~/.local/eda/librelane-devshell-x86_64.AppImage"))
APPIMAGE = Path(_APPIMAGE_ENV) if (_APPIMAGE_ENV and Path(_APPIMAGE_ENV).exists()) else None
PDK_C5 = Path(os.environ.get("TV0BIO_PDK_C5", os.path.expanduser("~/.local/eda/pdks/ihp-sg13cmos5l")))
PDK_G2 = Path(os.environ.get("TV0BIO_PDK_G2", os.path.expanduser("~/.local/eda/pdks/ihp-sg13g2")))

if not os.environ.get("TV0BIO_NO_SCOPE") and shutil.which("systemd-run"):
    SCOPE = [
        "systemd-run", "--user", "--scope", "--quiet",
        "-p", "MemoryMax=4G", "-p", "MemorySwapMax=0", "-p", "CPUQuota=200%", "--",
        "nice", "-n", "10",
    ]
else:
    SCOPE = ["nice", "-n", "10"] if shutil.which("nice") else []


def eda_cmd(tool: str, *args: str) -> list[str]:
    if APPIMAGE is not None:
        return [str(APPIMAGE), "--", tool, *args]
    return [tool, *args]


def rel_path(p: Path | str) -> str:
    pp = Path(p)
    try:
        return str(pp.resolve().relative_to(SUITE_ROOT.resolve()))
    except ValueError:
        return str(pp)


def abs_path(p: Path | str) -> Path:
    pp = Path(p)
    return pp if pp.is_absolute() else (SUITE_ROOT / pp)

RTL_DEMOS = [
    {
        "id": "t1_sw_uart",
        "track": 1,
        "name": "SW UART TX + Auto-Baud RX (500 kbps & 1 Mbps)",
        "clk_mhz": 48.0,
        "boot_port": "10",
        "srcs": [DEMOS_DIR / "track1_biopio/sw_uart_autobaud.c"],
        "cflags": [],
        "tb": SIM_DIR / "tb_t1_sw_uart.sv",
        "plusargs": [],
        "pass_re": r"RESULT:\s+T1_SW_UART\s+PASS.*",
    },
    {
        "id": "t1_sw_spi",
        "track": 1,
        "name": "SW SPI Master & Slave (All 4 Modes 0-3)",
        "clk_mhz": 48.0,
        "boot_port": "10",
        "srcs": [DEMOS_DIR / "track1_biopio/sw_spi_master_slave.c"],
        "cflags": [],
        "tb": SIM_DIR / "tb_t1_sw_spi.sv",
        "plusargs": [],
        "pass_re": r"RESULT:\s+T1_SW_SPI\s+PASS.*",
    },
    {
        "id": "t1_sw_i2c",
        "track": 1,
        "name": "SW I2C Master & Slave w/ Dual Clock-Stretching",
        "clk_mhz": 48.0,
        "boot_port": "10",
        "srcs": [DEMOS_DIR / "track1_biopio/sw_i2c_master_slave.c"],
        "cflags": [],
        "tb": SIM_DIR / "tb_t1_sw_i2c.sv",
        "plusargs": [],
        "pass_re": r"RESULT:\s+T1_SW_I2C\s+PASS.*",
    },
    {
        "id": "t2_ws2812b",
        "track": 2,
        "name": "WS2812B 800 kHz NeoPixel (4 RGB LEDs, 96b)",
        "clk_mhz": 48.0,
        "boot_port": "00",
        "srcs": [DEMOS_DIR / "track2_timing_display/ws2812b_800khz.c"],
        "cflags": [],
        "tb": SIM_DIR / "tb_t2_ws2812b.sv",
        "plusargs": [],
        "pass_re": r"RESULT\s+T2_WS2812B\s+PASS.*",
    },
    {
        "id": "t2_onewire_manch",
        "track": 2,
        "name": "1-Wire DS18B20 (9B + CLMUL CRC-8) + Zbkb ZIP/UNZIP Manchester TX/RX",
        "clk_mhz": 48.0,
        "boot_port": "00",
        "srcs": [DEMOS_DIR / "track2_timing_display/onewire_manchester.c"],
        "cflags": ["-DOW_RESET_LOW_CYC=540u"],
        "tb": SIM_DIR / "tb_t2_onewire_manch.sv",
        "plusargs": [],
        "pass_re": r"RESULT\s+T2_ONEWIRE_MANCH\s+PASS.*",
    },
    {
        "id": "t2_dshot600",
        "track": 2,
        "name": "DShot600 (600 kbps ESC Frames + CRC-4)",
        "clk_mhz": 48.0,
        "boot_port": "00",
        "srcs": [DEMOS_DIR / "track2_timing_display/dshot600.c"],
        "cflags": [],
        "tb": SIM_DIR / "tb_t2_dshot600.sv",
        "plusargs": [],
        "pass_re": r"RESULT\s+T2_DSHOT600\s+PASS.*",
    },
    {
        "id": "t2_tft8080_turbo",
        "track": 2,
        "name": "8-Bit Parallel 8080 TFT w/ BIO-9 WR# (Turbo)",
        "clk_mhz": 48.0,
        "boot_port": "10",
        "srcs": [DEMOS_DIR / "track2_timing_display/tft8080_bio9.c"],
        "cflags": [],
        "tb": SIM_DIR / "tb_t2_tft8080.sv",
        "plusargs": [],
        "pass_re": r"RESULT\s+T2_TFT8080\s+PASS.*",
    },
    {
        "id": "t2_tft8080_safemux",
        "track": 2,
        "name": "8-Bit Parallel 8080 TFT w/ BIO-9 WR# (Safe TT-Mux)",
        "clk_mhz": 48.0,
        "boot_port": "10",
        "srcs": [DEMOS_DIR / "track2_timing_display/tft8080_bio9.c"],
        "cflags": ["-DTFT8080_SAFE_MUX"],
        "tb": SIM_DIR / "tb_t2_tft8080.sv",
        "plusargs": ["+SAFE_MUX=1"],
        "pass_re": r"RESULT\s+T2_TFT8080\s+PASS.*",
    },
    {
        "id": "t3_usb11_hid",
        "track": 3,
        "name": "1.5 Mbps Low-Speed USB 1.1 HID Keyboard Device",
        "clk_mhz": 48.0,
        "boot_port": "10",
        "srcs": [DEMOS_DIR / "track3_usb11_hid/usb11_hid_kbd.c"],
        "cflags": ["-DUSB_RESET_CYC=120u"],
        "tb": SIM_DIR / "tb_t3_usb11_hid.sv",
        "plusargs": [],
        "pass_re": r"TRACK3_USB11_HID_PASS.*",
    },
    {
        "id": "t4_eth10baset",
        "track": 4,
        "name": "10BASE-T Ethernet TX (10 Mbps ZIP Manchester + CLMUL CRC-32)",
        "clk_mhz": 80.0,
        "boot_port": "00",
        "srcs": [DEMOS_DIR / "track4_eth10baset/eth10baset_tx.c"],
        "cflags": ["-DTV0BIO_SLOW_SPI", "-DNLP_PERIOD_CYC=1200"],
        "tb": SIM_DIR / "tb_t4_eth10baset.sv",
        "plusargs": ["+NLP_PERIOD_CYC=1200"],
        "pass_re": r"T4_ETH10BASET_PASS.*",
        "verilator_12ms": True,
    },
    {
        "id": "t5_can20b",
        "track": 5,
        "name": "1 Mbps CAN 2.0B Extended (Arbitration Win/Loss + CLMUL CRC-15)",
        "clk_mhz": 48.0,
        "boot_port": "10",
        "srcs": [DEMOS_DIR / "track5_can20b/can20b_node.c"],
        "cflags": [],
        "tb": SIM_DIR / "tb_t5_can20b.sv",
        "plusargs": [],
        "pass_re": r"T5_CAN20B_PASS.*",
    },
    {
        "id": "t6_biobus8",
        "track": 6,
        "name": "2-Chip Coupled BIO-Bus8 (8+1, 2,518 FFs, +4.26% Drift, Burst + CLMUL CRC-16)",
        "clk_mhz": 48.0,
        "boot_port": "10",
        "two_chip": True,
        "srcs_a": [DEMOS_DIR / "track6_biobus8/biobus8_chip_a.c"],
        "srcs_b": [DEMOS_DIR / "track6_biobus8/biobus8_chip_b.c"],
        "cflags": [],
        "tb": SIM_DIR / "tb_t6_biobus8.sv",
        "plusargs": [
            "+CLK_A_NS=21.277", "+CLK_B_NS=20.408", "+CLK_B_PHASE_NS=7.1",
            "+T_MUX_NS=15.0", "+T_RC_RISE_NS=40.0", "+MAX_CYC=350000",
        ],
        "pass_re": r"T6_BIOBUS8_PASS.*",
    },
    {
        "id": "t7_sdr_am",
        "track": 7,
        "name": "Direct-RF 1.5 MHz 1-Bit Zbb CPOP IQ AM RX -> PWM1 Audio + NCO 2-FSK TX",
        "clk_mhz": 48.0,
        "boot_port": "00",
        "srcs": [DEMOS_DIR / "track7_sdr/sdr_am_rx_tx.c"],
        "cflags": [],
        "tb": SIM_DIR / "tb_t7_sdr_am.sv",
        "plusargs": [],
        "pass_re": r"RESULT\s+T7_SDR_AM\s+PASS.*",
    },
    {
        "id": "t7_sdr_adsb_aprs",
        "track": 7,
        "name": "1090 MHz ADS-B Mode-S DF17 RX + qAdcAssist + VHF APRS Bell 202 AFSK/HDLC",
        "clk_mhz": 48.0,
        "boot_port": "00",
        "srcs": [DEMOS_DIR / "track7_sdr/sdr_adsb_aprs.c"],
        "cflags": ["-DAPRS_TIME_SCALE=8"],
        "tb": SIM_DIR / "tb_t7_sdr_adsb_aprs.sv",
        "plusargs": ["+APRS_TIME_SCALE=8"],
        "pass_re": r"RESULT\s+T7_SDR_ADSB_APRS\s+PASS.*",
    },
    {
        "id": "t8_eth10baset_rx_tx",
        "track": 8,
        "name": "Full 10.000 Mbps 10BASE-T Ethernet RX + TX RFC 826 ARP Responder",
        "clk_mhz": 80.0,
        "boot_port": "00",
        "srcs": [DEMOS_DIR / "track8_eth10baset_rx/eth10baset_rx_tx.c"],
        "cflags": ["-DTV0BIO_SLOW_SPI"],
        "tb": SIM_DIR / "tb_t8_eth10baset_rx_tx.sv",
        "plusargs": [],
        "pass_re": r"RESULT\s+T8_ETH10BASET_RX_TX\s+PASS.*",
    },
    {
        "id": "t9_ps2",
        "track": 9,
        "name": "Bidirectional PS/2 Mouse Host + Keyboard Device (bootPort=01 Split Quad)",
        "clk_mhz": 48.0,
        "boot_port": "01",
        "srcs": [DEMOS_DIR / "track9_hid_ps2_kbd/ps2_host_device.c"],
        "cflags": ["-DPS2_INHIBIT_CYC=200u", "-DPS2_HALF_CYC=96u"],
        "tb": SIM_DIR / "tb_t9_ps2.sv",
        "plusargs": [],
        "pass_re": r"RESULT\s+T9_PS2_SPLITQUAD\s+PASS.*",
    },
    {
        "id": "t9_kbd_usb",
        "track": 9,
        "name": "Deep-Sleep 4x3 Matrix (WFI+EXTI+NKRO) -> Plug-and-Play USB 1.1 HID Bridge",
        "clk_mhz": 48.0,
        "boot_port": "10",
        "srcs": [DEMOS_DIR / "track9_hid_ps2_kbd/kbd_matrix_usb_bridge.c"],
        "cflags": ["-DUSB_RESET_CYC=120u"],
        "tb": SIM_DIR / "tb_t9_kbd_usb.sv",
        "plusargs": [],
        "pass_re": r"RESULT\s+T9_KBD_MATRIX_USB\s+PASS.*",
    },
    {
        "id": "t10_vga",
        "track": 10,
        "name": "Direct RGB332 256-Color VGA (320x240 @ 60 Hz, BIO-9 HSYNC, 0-Jitter)",
        "clk_mhz": 48.0,
        "boot_port": "10",
        "srcs": [DEMOS_DIR / "track10_vga_audio/vga_rgb332_bio9.c"],
        "cflags": ["-DVGA_ACTIVE_LINES=16", "-DVGA_VFP_LINES=2", "-DVGA_VSYNC_LINES=2", "-DVGA_VBP_LINES=2"],
        "tb": SIM_DIR / "tb_t10_vga.sv",
        "plusargs": [],
        "pass_re": r"RESULT\s+T10_VGA_RGB332\s+PASS.*",
    },
    {
        "id": "t10_audio",
        "track": 10,
        "name": "Digital Audio Suite (48 kHz S/PDIF BMC + 3.072 MHz PDM Mic + Stereo I2S)",
        "clk_mhz": 49.152,
        "boot_port": "00",
        "srcs": [DEMOS_DIR / "track10_vga_audio/audio_spdif_pdm.c"],
        "cflags": [],
        "tb": SIM_DIR / "tb_t10_audio.sv",
        "plusargs": [],
        "pass_re": r"RESULT\s+T10_AUDIO_SPDIF_PDM_I2S\s+PASS.*",
    },
    {
        "id": "t11_mil1553",
        "track": 11,
        "name": "MIL-STD-1553B 1.000 Mbps Bi-Phase Manchester II Avionics Bus (BC + RT#5)",
        "clk_mhz": 48.0,
        "boot_port": "00",
        "srcs": [DEMOS_DIR / "track11_avionics/mil1553b_bc_rt.c"],
        "cflags": [],
        "tb": SIM_DIR / "tb_t11_mil1553.sv",
        "plusargs": [],
        "pass_re": r"RESULT\s+T11_MIL1553B\s+PASS.*",
    },
    {
        "id": "t11_bidir_dshot",
        "track": 11,
        "name": "Bidirectional DShot600 (600 kbps TX + 750 kbps GCR 5b/4b eRPM Telemetry RX)",
        "clk_mhz": 48.0,
        "boot_port": "10",
        "srcs": [DEMOS_DIR / "track11_avionics/bidir_dshot600.c"],
        "cflags": [],
        "tb": SIM_DIR / "tb_t11_bidir_dshot.sv",
        "plusargs": [],
        "pass_re": r"RESULT\s+T11_BIDIR_DSHOT600\s+PASS.*",
    },
    {
        "id": "t12_swd",
        "track": 12,
        "name": "Bidirectional ARM ADIv5.2 SWD Debug Host Probe (IDCODE + WAIT + MEM-AP)",
        "clk_mhz": 48.0,
        "boot_port": "10",
        "srcs": [DEMOS_DIR / "track12_debug_la/arm_swd_probe.c"],
        "cflags": [],
        "tb": SIM_DIR / "tb_t12_swd.sv",
        "plusargs": [],
        "pass_re": r"RESULT\s+T12_ARM_SWD\s+PASS.*",
    },
    {
        "id": "t12_logic_analyzer",
        "track": 12,
        "name": "12.000 Msps 8-Channel Triggered Logic Analyzer w/ Zbb CTZ RLE + CLMUL CRC-8",
        "clk_mhz": 48.0,
        "boot_port": "10",
        "srcs": [DEMOS_DIR / "track12_debug_la/logic_analyzer_12msps.c"],
        "cflags": [],
        "tb": SIM_DIR / "tb_t12_logic_analyzer.sv",
        "plusargs": [],
        "pass_re": r"RESULT\s+T12_LOGIC_ANALYZER\s+PASS.*",
    },
    {
        "id": "t13_can_eth_gw",
        "track": 13,
        "name": "Wire-to-Wire 1 Mbps CAN 2.0B -> 10 Mbps 10BASE-T Ethernet/UDP ITCH Gateway",
        "clk_mhz": 80.0,
        "boot_port": "00",
        "srcs": [DEMOS_DIR / "track13_can_eth_gw/can_eth_gw.c"],
        "cflags": ["-DTV0BIO_SLOW_SPI"],
        "tb": SIM_DIR / "tb_t13_can_eth_gw.sv",
        "plusargs": [],
        "pass_re": r"RESULT\s+T13_CAN_ETH_GW\s+PASS.*",
    },
]


def run_bounded(cmd: list[str], cwd: Path | None = None) -> subprocess.CompletedProcess:
    return subprocess.run(
        SCOPE + cmd,
        cwd=str(cwd) if cwd else None,
        stdin=subprocess.DEVNULL,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    )


def assert_ff_lock(nl_path: Path) -> int:
    txt = nl_path.read_text(errors="replace")
    n = len(re.findall(r"\b(?:sg13cmos5l|sg13g2)_dfrbpq?_\d+\b", txt))
    if FF_LOCK > 0:
        assert n == FF_LOCK, f"FF count lock violated in {nl_path}: {n} != {FF_LOCK}"
    return n


def run_single_rtl(spec: dict, skip_verilator: bool = False) -> dict:
    did = spec["id"]
    t0 = time.monotonic()
    out_dir = BUILD_DIR / did
    out_dir.mkdir(parents=True, exist_ok=True)
    log_path = LOGS_DIR / f"{did}_rtl.log"

    if spec.get("two_chip"):
        fw_a = build_firmware(f"{did}_a", spec["srcs_a"], BUILD_DIR / f"{did}_a", spec["cflags"])
        fw_b = build_firmware(f"{did}_b", spec["srcs_b"], BUILD_DIR / f"{did}_b", spec["cflags"])
        fw_meta = {
            "chip_a": fw_a,
            "chip_b": fw_b,
            "text_bytes": fw_a["text_bytes"],
            "text_hot_bytes": max(fw_a["text_hot_bytes"], fw_b["text_hot_bytes"]),
            "dtcm_static_bytes": max(fw_a["dtcm_static_bytes"], fw_b["dtcm_static_bytes"]),
            "flash_bytes": fw_a["flash_bytes"],
            "static_clmul_insns": fw_a["static_clmul_insns"],
            "static_zip_unzip_insns": fw_a["static_zip_unzip_insns"],
        }
        plusargs = [f"+HEX_A={abs_path(fw_a['hex'])}", f"+HEX_B={abs_path(fw_b['hex'])}"] + spec["plusargs"]
    else:
        fw_meta = build_firmware(did, spec["srcs"], out_dir, spec["cflags"])
        plusargs = [f"+HEX_FILE={abs_path(fw_meta['hex'])}"] + spec["plusargs"]

    vvp = out_dir / f"{did}_rtl.vvp"
    comp = run_bounded(eda_cmd(
        "iverilog", "-g2012", "-o", str(vvp),
        str(SIM_DIR / "sim_cells.v"),
        str(SIM_DIR / "qspi_flash_model.sv"),
        str(SIM_DIR / "uart_rx_mon.sv"),
        str(GOLDEN_RTL),
        str(spec["tb"]),
    ))
    if comp.returncode != 0 or not vvp.exists():
        log_path.write_text(comp.stdout)
        return {
            "id": did, "track": spec["track"], "name": spec["name"],
            "status": "COMPILE_FAIL", "wall_s": round(time.monotonic() - t0, 2),
            "fw": fw_meta, "log": rel_path(log_path), "tail": comp.stdout[-500:],
        }

    sim = run_bounded(eda_cmd("vvp", str(vvp), *plusargs))
    log_path.write_text(sim.stdout)
    m = re.search(spec["pass_re"], sim.stdout)
    passed = bool(m and sim.returncode == 0)

    extra_verilator = None
    if passed and spec.get("verilator_12ms") and not skip_verilator:
        fw_12ms = build_firmware(f"{did}_12ms", spec["srcs"], out_dir, ["-DTV0BIO_SLOW_SPI"])
        vdir = out_dir / "verilator_12ms"
        vbin = vdir / "Vtb_t4_eth10baset"
        if not vbin.exists():
            vc = run_bounded(eda_cmd(
                "verilator", "--binary", "--timing",
                "-Wno-WIDTHEXPAND", "-Wno-WIDTHTRUNC", "-Wno-UNUSEDSIGNAL",
                "-Wno-LATCH", "-Wno-DECLFILENAME", "-Wno-MODDUP", "-Wno-CASEINCOMPLETE",
                "-Wno-STMTDLY", "-Wno-TIMESCALEMOD", "-Wno-BLKSEQ",
                "--Mdir", str(vdir), "--top-module", "tb_t4_eth10baset",
                str(SIM_DIR / "sim_cells.v"),
                str(SIM_DIR / "qspi_flash_model.sv"),
                str(SIM_DIR / "uart_rx_mon.sv"),
                str(GOLDEN_RTL),
                str(spec["tb"]),
            ))
            if vc.returncode != 0:
                passed = False
        if vbin.exists():
            vs = run_bounded([
                str(vbin), f"+HEX_FILE={abs_path(fw_12ms['hex'])}",
                "+NLP_PERIOD_CYC=960000", "+MAX_CYC=1200000",
            ])
            vlog = LOGS_DIR / f"{did}_verilator_12ms.log"
            vlog.write_text(vs.stdout)
            vm = re.search(spec["pass_re"], vs.stdout)
            extra_verilator = {
                "passed": bool(vm and vs.returncode == 0),
                "pass_line": vm.group(0).strip() if vm else "",
                "log": rel_path(vlog),
            }
            if not extra_verilator["passed"]:
                passed = False

    return {
        "id": did,
        "track": spec["track"],
        "name": spec["name"],
        "clk_mhz": spec["clk_mhz"],
        "boot_port": spec["boot_port"],
        "status": "PASS" if passed else "FAIL",
        "pass_line": m.group(0).strip() if m else "",
        "wall_s": round(time.monotonic() - t0, 2),
        "fw": fw_meta,
        "verilator_12ms": extra_verilator,
        "log": rel_path(log_path),
    }


def run_gls_crosscheck(case: dict) -> dict:
    cid = case["id"]
    t0 = time.monotonic()
    gdir = BUILD_DIR / "gls_suite"
    gdir.mkdir(parents=True, exist_ok=True)
    log_path = LOGS_DIR / f"{cid}.log"

    pdk = case["pdk"]
    nl = NL_C5_POSTGRT if pdk == "sg13cmos5l" else NL_G2_POSTGRT
    ff_count = assert_ff_lock(nl)

    if pdk == "sg13cmos5l":
        stdcells = [
            str(PDK_C5 / "libs.ref/sg13cmos5l_stdcell/verilog/sg13cmos5l_udp.v"),
            str(PDK_C5 / "libs.ref/sg13cmos5l_stdcell/verilog/sg13cmos5l_stdcell.v"),
        ]
        sram_core = str(PDK_C5 / "libs.ref/sg13cmos5l_sram/verilog/RM_IHPSG13_1P_core_behavioral_bm_bist.v")
        sram_wrap = str(SRAM_C5_SLOW)
        sdf_file = str(SDF_C5_SLOW)
    else:
        stdcells = [str(PDK_G2 / "libs.ref/sg13g2_stdcell/verilog/sg13g2_stdcell.v")]
        sram_core = str(PDK_G2 / "libs.ref/sg13g2_sram/verilog/RM_IHPSG13_1P_core_behavioral_bm_bist.v")
        sram_wrap = str(SRAM_G2_SLOW)
        sdf_file = str(SDF_G2_SLOW)

    if case.get("two_chip"):
        fw_a = build_firmware(f"{cid}_a", case["srcs_a"], gdir / f"{cid}_a", case["cflags"])
        fw_b = build_firmware(f"{cid}_b", case["srcs_b"], gdir / f"{cid}_b", case["cflags"])
        sdf_defs = ["-DUSE_SDF_A", "-DUSE_SDF_B"]
        plusargs = [f"+HEX_A={abs_path(fw_a['hex'])}", f"+HEX_B={abs_path(fw_b['hex'])}", f"+SDF_A={sdf_file}", f"+SDF_B={sdf_file}"] + case["plusargs"]
    else:
        fw = build_firmware(cid, case["srcs"], gdir / cid, case["cflags"])
        sdf_defs = ["-DUSE_SDF"]
        plusargs = [f"+HEX_FILE={abs_path(fw['hex'])}", f"+SDF_FILE={sdf_file}"] + case["plusargs"]

    vvp = gdir / f"{cid}.vvp"
    comp = run_bounded(eda_cmd(
        "iverilog", "-g2012", "-gspecify", "-ginterconnect", "-Tmax",
        *sdf_defs, "-o", str(vvp),
        *stdcells, sram_core, sram_wrap, str(nl),
        str(SIM_DIR / "qspi_flash_model.sv"),
        str(SIM_DIR / "uart_rx_mon.sv"),
        str(case["tb"]),
    ))
    if comp.returncode != 0 or not vvp.exists():
        log_path.write_text(comp.stdout)
        return {"id": cid, "status": "COMPILE_FAIL", "wall_s": round(time.monotonic() - t0, 2), "log": rel_path(log_path)}

    sim = run_bounded(eda_cmd("vvp", str(vvp), *plusargs))
    log_path.write_text(sim.stdout)
    m = re.search(case["pass_re"], sim.stdout)
    sdf_errs = sum(1 for l in sim.stdout.splitlines() if "SDF ERROR" in l)
    unexp_warns = sum(
        1 for l in sim.stdout.splitlines()
        if "SDF WARNING" in l and "TIMINGCHECK not supported" not in l
    )
    vvp_stops = sum(1 for l in sim.stdout.splitlines() if "VVP Stop" in l or "$stop called" in l)
    passed = bool(m and sim.returncode == 0 and sdf_errs == 0 and unexp_warns == 0 and vvp_stops == 0)

    return {
        "id": cid,
        "pdk": pdk,
        "corner": "Slow 1.08V 125C (5.44ns SRAM)",
        "ff_count_verified": ff_count * (2 if case.get("two_chip") else 1),
        "status": "PASS" if passed else "FAIL",
        "pass_line": m.group(0).strip() if m else "",
        "sdf_errors": sdf_errs,
        "unexp_sdf_warnings": unexp_warns,
        "vvp_stops": vvp_stops,
        "wall_s": round(time.monotonic() - t0, 2),
        "log": rel_path(log_path),
    }


GLS_CASES = [
    {
        "id": "gls_t2_ws2812b_cmos5l_slow",
        "pdk": "sg13cmos5l",
        "srcs": [DEMOS_DIR / "track2_timing_display/ws2812b_800khz.c"],
        "cflags": ["-DTV0BIO_SLOW_SPI"],
        "tb": SIM_DIR / "tb_t2_ws2812b.sv",
        "plusargs": [],
        "pass_re": r"RESULT\s+T2_WS2812B\s+PASS.*",
    },
    {
        "id": "gls_t2_tft8080_safemux_cmos5l_slow",
        "pdk": "sg13cmos5l",
        "srcs": [DEMOS_DIR / "track2_timing_display/tft8080_bio9.c"],
        "cflags": ["-DTV0BIO_SLOW_SPI", "-DTFT8080_SAFE_MUX"],
        "tb": SIM_DIR / "tb_t2_tft8080.sv",
        "plusargs": ["+SAFE_MUX=1"],
        "pass_re": r"RESULT\s+T2_TFT8080\s+PASS.*",
    },
    {
        "id": "gls_t4_eth10baset_sg13g2_slow",
        "pdk": "sg13g2",
        "srcs": [DEMOS_DIR / "track4_eth10baset/eth10baset_tx.c"],
        "cflags": ["-DTV0BIO_SLOW_SPI", "-DNLP_PERIOD_CYC=1200"],
        "tb": SIM_DIR / "tb_t4_eth10baset.sv",
        "plusargs": ["+NLP_PERIOD_CYC=1200"],
        "pass_re": r"T4_ETH10BASET_PASS.*",
    },
    {
        "id": "gls_t6_biobus8_2chip_cmos5l_slow",
        "pdk": "sg13cmos5l",
        "two_chip": True,
        "srcs_a": [DEMOS_DIR / "track6_biobus8/biobus8_chip_a.c"],
        "srcs_b": [DEMOS_DIR / "track6_biobus8/biobus8_chip_b.c"],
        "cflags": ["-DTV0BIO_SLOW_SPI"],
        "tb": SIM_DIR / "tb_t6_biobus8.sv",
        "plusargs": [
            "+CLK_A_NS=21.277", "+CLK_B_NS=20.408", "+CLK_B_PHASE_NS=7.1",
            "+T_MUX_NS=15.0", "+T_RC_RISE_NS=40.0", "+MAX_CYC=500000",
        ],
        "pass_re": r"T6_BIOBUS8_PASS.*",
    },
    {
        "id": "gls_t7_sdr_am_cmos5l_slow",
        "pdk": "sg13cmos5l",
        "srcs": [DEMOS_DIR / "track7_sdr/sdr_am_rx_tx.c"],
        "cflags": ["-DTV0BIO_SLOW_SPI"],
        "tb": SIM_DIR / "tb_t7_sdr_am.sv",
        "plusargs": [],
        "pass_re": r"RESULT\s+T7_SDR_AM\s+PASS.*",
    },
    {
        "id": "gls_t8_eth10baset_rx_tx_sg13g2_slow",
        "pdk": "sg13g2",
        "srcs": [DEMOS_DIR / "track8_eth10baset_rx/eth10baset_rx_tx.c"],
        "cflags": ["-DTV0BIO_SLOW_SPI"],
        "tb": SIM_DIR / "tb_t8_eth10baset_rx_tx.sv",
        "plusargs": [],
        "pass_re": r"RESULT\s+T8_ETH10BASET_RX_TX\s+PASS.*",
    },
    {
        "id": "gls_t10_vga_cmos5l_slow",
        "pdk": "sg13cmos5l",
        "srcs": [DEMOS_DIR / "track10_vga_audio/vga_rgb332_bio9.c"],
        "cflags": ["-DTV0BIO_SLOW_SPI", "-DVGA_ACTIVE_LINES=16", "-DVGA_VFP_LINES=2", "-DVGA_VSYNC_LINES=2", "-DVGA_VBP_LINES=2"],
        "tb": SIM_DIR / "tb_t10_vga.sv",
        "plusargs": [],
        "pass_re": r"RESULT\s+T10_VGA_RGB332\s+PASS.*",
    },
    {
        "id": "gls_t13_can_eth_gw_sg13g2_slow",
        "pdk": "sg13g2",
        "srcs": [DEMOS_DIR / "track13_can_eth_gw/can_eth_gw.c"],
        "cflags": ["-DTV0BIO_SLOW_SPI"],
        "tb": SIM_DIR / "tb_t13_can_eth_gw.sv",
        "plusargs": [],
        "pass_re": r"RESULT\s+T13_CAN_ETH_GW\s+PASS.*",
    },
]


def main():
    global GOLDEN_RTL, FF_LOCK
    ap = argparse.ArgumentParser(description="TV0Bio-Harvard 13-Track Protocol Demo Suite Runner")
    ap.add_argument("--track", type=int, choices=list(range(1, 14)), help="Run only one track (1..13)")
    ap.add_argument("--only", action="append", default=[], help="Run only specific demo or GLS ID(s)")
    ap.add_argument("--workers", type=int, default=2, help="Bounded parallel worker count")
    ap.add_argument("--rtl", type=str, help="Override path to tt_um_tv0bio_harvard Verilog RTL (or set TV0BIO_RTL)")
    ap.add_argument("--ff-lock", type=int, help="Override single-chip FF lock check for GLS (or set TV0BIO_FF_LOCK)")
    ap.add_argument("--skip-verilator", action="store_true", help="Skip Track 4 12ms Verilator check")
    ap.add_argument("--gls", action="store_true", help="Run Dual-PDK Post-GRT Slow SDF GLS cross-checks")
    ap.add_argument("--gls-only", action="store_true", help="Run only the GLS SDF cross-checks")
    args = ap.parse_args()
    if args.rtl:
        GOLDEN_RTL = Path(args.rtl)
    if args.ff_lock is not None:
        FF_LOCK = args.ff_lock

    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    LOGS_DIR.mkdir(parents=True, exist_ok=True)
    t_start = time.monotonic()

    selected = list(RTL_DEMOS)
    if args.track is not None:
        selected = [d for d in selected if d["track"] == args.track]
    if args.only:
        selected = [d for d in selected if d["id"] in args.only]

    rtl_results = []
    if not args.gls_only:
        print(f"=== Running {len(selected)} RTL Protocol Demos (max_workers={args.workers}, bounded 4G/200% nice 10) ===", flush=True)
        # Schedule longest-running sims first for optimal packing
        priority = {
            "t9_kbd_usb": 0, "t3_usb11_hid": 1, "t7_sdr_adsb_aprs": 2,
            "t5_can20b": 3, "t6_biobus8": 4, "t7_sdr_am": 5,
        }
        submit_order = sorted(selected, key=lambda d: priority.get(d["id"], 10))
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.workers) as ex:
            futs = {ex.submit(run_single_rtl, d, args.skip_verilator): d["id"] for d in submit_order}
            by_id = {}
            for fut in concurrent.futures.as_completed(futs):
                r = fut.result()
                by_id[r["id"]] = r
                fw = r.get("fw", {})
                print(
                    f"  [T{r['track']:02d}] {r['id']:20s} -> {r['status']:4s} "
                    f"(.text.hot={fw.get('text_hot_bytes',0):3d}/512B "
                    f"D-TCM={fw.get('dtcm_static_bytes',0):3d}/512B "
                    f"{r['wall_s']:5.1f}s) | {r.get('pass_line','')[:88]}",
                    flush=True,
                )
            rtl_results = [by_id[d["id"]] for d in selected]

    gls_results = []
    if args.gls or args.gls_only:
        selected_gls = list(GLS_CASES)
        if args.only:
            selected_gls = [c for c in selected_gls if c["id"] in args.only]
        print(f"\n=== Running {len(selected_gls)} Dual-PDK Post-GRT Slow SDF Cross-Checks (SDF ERROR == 0) ===", flush=True)
        gls_submit = sorted(selected_gls, key=lambda c: 0 if c.get("two_chip") else 1)
        with concurrent.futures.ThreadPoolExecutor(max_workers=min(args.workers, max(1, len(selected_gls)))) as ex:
            futs = {ex.submit(run_gls_crosscheck, c): c["id"] for c in gls_submit}
            by_id = {}
            for fut in concurrent.futures.as_completed(futs):
                r = fut.result()
                by_id[r["id"]] = r
                print(
                    f"  [GLS] {r['id']:36s} -> {r['status']:4s} "
                    f"(FFs={r.get('ff_count_verified',0)} sdf_err={r.get('sdf_errors',-1)} "
                    f"warns={r.get('unexp_sdf_warnings',-1)} {r['wall_s']:5.1f}s)",
                    flush=True,
                )
            gls_results = [by_id[c["id"]] for c in selected_gls]

    rtl_ok = all(r["status"] == "PASS" for r in rtl_results)
    gls_ok = all(r["status"] == "PASS" for r in gls_results)
    out_json = RESULTS_DIR / "demo_suite_results.json"
    if args.gls_only and not args.only:
        gls_json = RESULTS_DIR / "gls_crosscheck_summary.json"
        gls_summary = {
            "rtl_lock": "tt_um_tv0bio_harvard_p5bc_hard.v (1,259 Pure-FFs = 171 AON + 1,088 gated; 2b7251cd7/e819a7517)",
            "wall_s": round(time.monotonic() - t_start, 2),
            "gls_passed": sum(1 for r in gls_results if r["status"] == "PASS"),
            "gls_total": len(gls_results),
            "all_passed": gls_ok,
            "results": gls_results,
        }
        gls_json.write_text(json.dumps(gls_summary, indent=2) + "\n")
        print(f"GLS Summary JSON: {gls_json}")
    elif not args.only and args.track is None:
        summary = {
            "rtl_lock": "tt_um_tv0bio_harvard_p5bc_hard.v (1,259 Pure-FFs = 171 AON + 1,088 gated; 2b7251cd7/e819a7517)",
            "wall_s": round(time.monotonic() - t_start, 2),
            "rtl_passed": sum(1 for r in rtl_results if r["status"] == "PASS"),
            "rtl_total": len(rtl_results),
            "gls_passed": sum(1 for r in gls_results if r["status"] == "PASS"),
            "gls_total": len(gls_results),
            "all_passed": rtl_ok and gls_ok,
            "rtl_results": rtl_results,
            "gls_results": gls_results,
        }
        out_json.write_text(json.dumps(summary, indent=2) + "\n")
        print(f"Results JSON: {out_json}")

    print("\n======================================================================")
    parts = []
    if rtl_results:
        parts.append(f"RTL {sum(1 for r in rtl_results if r['status']=='PASS')}/{len(rtl_results)} PASS")
    if gls_results:
        parts.append(f"GLS SDF {sum(1 for r in gls_results if r['status']=='PASS')}/{len(gls_results)} PASS")
    print(f"TV0BIO-HARVARD 13-TRACK DEMO SUITE: {' | '.join(parts)} | Wall {round(time.monotonic()-t_start, 2)}s")
    print("======================================================================")
    if not (rtl_ok and gls_ok):
        sys.exit(1)


if __name__ == "__main__":
    main()
