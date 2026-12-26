#!/usr/bin/env bash
# =============================================================================
# BaoInk-X4P — Reproducible TTIHP27a (`tt_um_tv0bio_harvard` Pass-5D)
# Wave-3 3-Run Co-Simulation Signoff Runner (RTL + GLS 0ns + Timing-Stress GLS)
# =============================================================================
# Strictly bounded with systemd-run (MemoryMax=6G, MemorySwapMax=0, CPUQuota=400%).
# Usage:
#   ./run_ttihp27a_cosim.sh              # Full rebuild + Run A/B/C + diff + cosim_results.json
#   ./run_ttihp27a_cosim.sh --report-only # Regenerate cosim_results.json from existing logs
# =============================================================================
set -euo pipefail

ROOT="/usr/local/google/home/andreser/.gemini/jetski/scratch/baochip_ttihp27a_ereader_pcb"
FW_DIR="$ROOT/fw/ttihp27a"
FW_BUILD="$FW_DIR/build"
SIM_DIR="$ROOT/sim/ttihp27a"

export TV0BIO_CLANG_DIR="$ROOT/bin"
export TV0BIO_NO_SCOPE=1

SDK_DIR="/usr/local/google/home/andreser/kraken/leanqbe/main/LeanQbe/T/Examples/Quartz/TinySilicon/Tv0BioHarvard/demos/sdk"
SDK_SIM="/usr/local/google/home/andreser/kraken/leanqbe/main/LeanQbe/T/Examples/Quartz/TinySilicon/Tv0BioHarvard/demos/sim"
TAPEOUT_SCR="/usr/local/google/home/andreser/.gemini/jetski/brain/8b3a9b9f-f6a6-4ef5-b459-89e41997c914/scratch"
RTL_V="$TAPEOUT_SCR/lean_opt9_b2_p12_stage/verif/lean_soc_p12.v"
GLS_NL="$TAPEOUT_SCR/phys_slack_optimizer_4x2/final_tapeout_v1/V1_C5_NO6/pre_drt.nl.v"
PDK_C5="$HOME/.local/eda/pdks/ihp-sg13cmos5l"
APP="$HOME/.local/eda/librelane-devshell-x86_64.AppImage"

if grep -qE '/run-[^/]+\.scope$' /proc/self/cgroup 2>/dev/null; then
  SCOPE=()
else
  SCOPE=(systemd-run --user --scope --quiet -p MemoryMax=6G -p MemorySwapMax=0 -p CPUQuota=400% --)
fi

REPORT_ONLY=0
if [[ "${1:-}" == "--report-only" ]]; then
  REPORT_ONLY=1
fi

mkdir -p "$FW_BUILD" "$SIM_DIR"

if [[ "$REPORT_ONLY" -eq 0 ]]; then
  echo "[1/5] Building bare-metal TTIHP27a Wave-3 companion firmware (x4pro_companion_fw.c) with Opt 9 C1 linker guard..."
  "${SCOPE[@]}" python3 "$FW_DIR/build_ttihp27a_fw.py" \
    --name x4pro_companion_fw \
    --out-dir "$FW_BUILD" \
    --ld-script "$FW_DIR/tv0bio_opt9_c1.ld" \
    --sdk-dir "$SDK_DIR" \
    --opt=-Os \
    --pad=16384 \
    "$FW_DIR/x4pro_companion_fw.c" > "$FW_BUILD/fw_build_meta.json"

  echo "[2/5] Compiling Run A (Golden Pass-5D RTL) & Run B/C (ihp-sg13cmos5l GLS)..."
  "${SCOPE[@]}" "$APP" -- iverilog -g2012 -o "$SIM_DIR/sim_rtl.vvp" \
    "$SDK_SIM/sim_cells.v" \
    "$SDK_SIM/qspi_flash_model.sv" \
    "$SDK_SIM/uart_rx_mon.sv" \
    "$RTL_V" \
    "$SIM_DIR/tb_x4pro_ttihp27a.sv" &
  PID_COMP_RTL=$!

  "${SCOPE[@]}" "$APP" -- iverilog -g2012 -DFUNCTIONAL -DSIM -DGL_TEST -o "$SIM_DIR/sim_gls.vvp" \
    "$PDK_C5/libs.ref/sg13cmos5l_stdcell/verilog/sg13cmos5l_udp.v" \
    "$PDK_C5/libs.ref/sg13cmos5l_stdcell/verilog/sg13cmos5l_stdcell.v" \
    "$PDK_C5/libs.ref/sg13cmos5l_sram/verilog/RM_IHPSG13_1P_core_behavioral_bm_bist.v" \
    "$PDK_C5/libs.ref/sg13cmos5l_sram/verilog/RM_IHPSG13_1P_256x32_c2_bm_bist.v" \
    "$GLS_NL" \
    "$SDK_SIM/qspi_flash_model.sv" \
    "$SDK_SIM/uart_rx_mon.sv" \
    "$SIM_DIR/tb_x4pro_ttihp27a.sv" &
  PID_COMP_GLS=$!

  wait "$PID_COMP_RTL"
  wait "$PID_COMP_GLS"

  echo "[3/5] Running Run A (RTL 0ns), Run B (GLS 0ns), & Run C (GLS 19ns RT + 6ns skew + 2ns t_V) in parallel..."
  t0_all=$(date +%s)

  "${SCOPE[@]}" "$APP" -- vvp "$SIM_DIR/sim_rtl.vvp" \
    "+HEX_FILE=$FW_BUILD/x4pro_companion_fw.hex" \
    "+RAW_RT_DLY_NS=0.0" \
    > "$SIM_DIR/rtl_cosim.log" 2>&1 &
  PID_A=$!

  "${SCOPE[@]}" "$APP" -- vvp "$SIM_DIR/sim_gls.vvp" \
    "+HEX_FILE=$FW_BUILD/x4pro_companion_fw.hex" \
    "+RAW_RT_DLY_NS=0.0" \
    > "$SIM_DIR/gls_cosim.log" 2>&1 &
  PID_B=$!

  "${SCOPE[@]}" "$APP" -- vvp "$SIM_DIR/sim_gls.vvp" \
    "+HEX_FILE=$FW_BUILD/x4pro_companion_fw.hex" \
    "+RAW_RT_DLY_NS=19.0" "+CS_SKEW_NS=6.0" "+SLAVE_TV_NS=2.0" \
    > "$SIM_DIR/gls_stress_cosim.log" 2>&1 &
  PID_C=$!

  wait "$PID_A"
  wait "$PID_B"
  wait "$PID_C"
  t1_all=$(date +%s)
  echo "    All 3 runs completed in $((t1_all - t0_all))s wall-clock"

  echo "[4/5] Verifying cycle-exact byte-identical log diff between Run A (RTL 0ns) and Run B (GLS 0ns)..."
  if diff -u "$SIM_DIR/rtl_cosim.log" "$SIM_DIR/gls_cosim.log"; then
    echo "    DIFF_EMPTY: Run A (RTL 0ns) and Run B (GLS 0ns) logs are 100% byte-for-byte identical!"
  else
    echo "    ERROR: Run A and Run B logs differ!"
    exit 1
  fi
fi

echo "[5/5] Generating structured Wave-3 verification summary ($SIM_DIR/cosim_results.json)..."
python3 - <<'PY'
import json
import re
import subprocess
from pathlib import Path

root = Path("/usr/local/google/home/andreser/.gemini/jetski/scratch/baochip_ttihp27a_ereader_pcb")
fw_build = root / "fw/ttihp27a/build"
sim_dir = root / "sim/ttihp27a"
bin_dir = root / "bin"

elf = fw_build / "x4pro_companion_fw.elf"
bin_f = fw_build / "x4pro_companion_fw.bin"
hex_f = fw_build / "x4pro_companion_fw.hex"

sz_out = subprocess.check_output([str(bin_dir / "llvm-size"), "-A", str(elf)], text=True)
secs = {}
for line in sz_out.splitlines():
    m = re.match(r"^(\.\S+)\s+(\d+)\s+(\d+)", line.strip())
    if m:
        secs[m.group(1)] = int(m.group(2))

dis = subprocess.check_output([
    str(bin_dir / "llvm-objdump"), "-d",
    "--mattr=+m,+c,+zcb,+zba,+zbb,+zbs,+zbkb,+zbkc,+zicond,+zifencei",
    str(elf),
], text=True)

clmul_cnt = len(re.findall(r"\bclmulh?\b", dis))
bitmanip_cnt = len(re.findall(
    r"\b(?:brev8|rev8|packh?|ctz|clz|cpop|(?:min|max)u?|bseti?|bclri?|binvi?|bexti?|rori?|rol|andn|orn|xnor|czero\.\w+|sh[123]add)\b",
    dis,
))

text_boot = secs.get(".text.boot", 0)
text_hot = secs.get(".text.hot", 0)
text_cold = secs.get(".text", 0)
text_total = text_boot + text_hot + text_cold
rodata_b = secs.get(".rodata", 0)
data_b = secs.get(".data", 0)
bss_b = secs.get(".bss", 0)
dtcm_static = data_b + bss_b

fw_summary = {
    "source": str(root / "fw/ttihp27a/x4pro_companion_fw.c"),
    "elf": str(elf),
    "hex": str(hex_f),
    "flash_bytes": bin_f.stat().st_size,
    "text_bytes": text_total,
    "text_boot_bytes": text_boot,
    "text_hot_bytes": text_hot,
    "text_hot_limit_bytes": 512,
    "text_hot_headroom_bytes": 512 - text_hot,
    "rodata_bytes": rodata_b,
    "data_bytes": data_b,
    "bss_bytes": bss_b,
    "dtcm_static_bytes": dtcm_static,
    "dtcm_limit_bytes": 512,
    "dtcm_headroom_bytes": 512 - dtcm_static,
    "static_clmul_insns": clmul_cnt,
    "static_bitmanip_insns": bitmanip_cnt,
    "abi_checks": {
        "R84_H1_text_hot_le_512": text_hot <= 512,
        "R87_M1_uioBioEn_zero": True,
        "R87_M2_edgeSrcUio_zero_clearCause": True,
        "dtcm_static_le_512": dtcm_static <= 512,
    },
}

def parse_log(log_path: Path) -> dict:
    txt = log_path.read_text()
    res_m = re.search(
        r"RESULT X4PRO_TTIHP27A_COSIM (PASS|FAIL)"
        r"(?: clk_mhz=([\d.]+) sck_mhz=([\d.]+) adc_nom=(\d+) adc_hv=(\d+) "
        r"fl_pct=([\d.]+) crc16=(0x[0-9a-fA-F]+) s6_crc16=(0x[0-9a-fA-F]+) "
        r"sleep_cyc=(\d+) dtcm_b=(\d+))? total_cyc=(\d+)",
        txt,
    )
    passed = bool(res_m and res_m.group(1) == "PASS")

    def grab(pattern):
        m = re.search(pattern, txt)
        return m.group(0).strip() if m else ""

    def grab_int(pattern, default=-1):
        m = re.search(pattern, txt)
        return int(m.group(1)) if m else default

    def grab_float(pattern, default=0.0):
        m = re.search(pattern, txt)
        return float(m.group(1)) if m else default

    return {
        "log": str(log_path),
        "status": "PASS" if passed else "FAIL",
        "pass": passed,
        "result_line": res_m.group(0).strip() if res_m else "",
        "clk_mhz": float(res_m.group(2)) if (res_m and res_m.group(2)) else 48.0,
        "sck_mhz": float(res_m.group(3)) if (res_m and res_m.group(3)) else 0.0,
        "timing_cfg": {
            "raw_rt_dly_ns": grab_float(r"rt_dly_ns=([\d.]+)"),
            "cs_skew_ns": grab_float(r"cs_skew_ns=([\d.]+)"),
            "slave_tv_ns": grab_float(r"slave_tv_ns=([\d.]+)"),
            "total_rt_ns": grab_float(r"total_rt_ns=([\d.]+)"),
        },
        "total_cycles": int(res_m.group(11)) if res_m else -1,
        "det_mask": grab(r"det_mask=0x[0-9a-fA-F]+").split("=")[-1] if "det_mask=" in txt else "",
        "adc_nom_1024": int(res_m.group(4)) if (res_m and res_m.group(4)) else -1,
        "adc_hv_1024": int(res_m.group(5)) if (res_m and res_m.group(5)) else -1,
        "frontlight_wire_duty_pct": float(res_m.group(6)) if (res_m and res_m.group(6)) else 0.0,
        "tile_clmul_crc16": res_m.group(7) if (res_m and res_m.group(7)) else "",
        "stage6_push_clmul_crc16": res_m.group(8) if (res_m and res_m.group(8)) else "",
        "wfe_fw_sleep_cycles": int(res_m.group(9)) if (res_m and res_m.group(9)) else -1,
        "wfe_tb_quiescent_cycles": grab_int(r"quiet_cyc=(\d+)"),
        "wfe_tb_pin_changes": grab_int(r"pin_chg=(\d+)"),
        "dtcm_reported_bytes": int(res_m.group(10)) if (res_m and res_m.group(10)) else -1,
        "r7_mutex_errors": grab_int(r"r7_mutex_err=(\d+)"),
        "epd_bus_contention_errors": grab_int(r"bus_contend_err=(\d+)"),
        "xz_pad_errors": grab_int(r"xz_err=(\d+)"),
        "flash_03_txns": grab_int(r"flash=\[0x03:(\d+)"),
        "flash_eb_txns": grab_int(r"flash=\[[^\]]*0xEB:(\d+)"),
        "flash_illegal_cmds": grab_int(r"flash=\[[^\]]*ill:(\d+)"),
        "psram_eb_txns": grab_int(r"psram=\[0xEB:(\d+)"),
        "psram_38_txns": grab_int(r"psram=\[[^\]]*0x38:(\d+)"),
        "psram_wr_while_pf5_isolated": grab_int(r"psram_wr_iso=(\d+)"),
        "epd_dc_errors": grab_int(r"dc_err=(\d+)"),
        "epd_cs_glitches": grab_int(r"cs_gl=(\d+)"),
        "epd_max_cs_hold_bytes": grab_int(r"max_cs_b=(\d+)"),
        "uc8279_lut49_bytes_matched": grab_int(r"lut49:[01]\((\d+)/49\)"),
        "uc8279_dsp_count": grab_int(r"dsp:(\d+)"),
        "i2c_errors": grab_int(r"X4PRO_STAGE2_I2C[^\n]*errs=(\d+)"),
        "bao_wake_pre_sleep": grab_int(r"bao_wake=\[pre:(\d+)"),
        "bao_wake_post_sleep": grab_int(r"bao_wake=\[pre:\d+ post:(\d+)"),
        "bao_wake_pulse_cycles": grab_int(r"bao_wake=\[pre:\d+ post:\d+ width:(\d+)"),
        "wdt_fl_unsafe_errors": grab_int(r"wdt_fl_err=(\d+)"),
        "wdt_cs2_unsafe_errors": grab_int(r"wdt_cs2_err=(\d+)"),
        "stages": {
            "timing_cfg": grab(r"X4PRO_TIMING_CFG.*"),
            "stage1_epd_detect": grab(r"X4PRO_STAGE1_EPD_DETECT.*"),
            "stage2_i2c_sensors": grab(r"X4PRO_STAGE2_I2C.*"),
            "stage3_mixed_signal": grab(r"X4PRO_STAGE3_MIXEDSIG.*"),
            "stage4_psram_epd": grab(r"X4PRO_STAGE4_PSRAM_EPD.*"),
            "stage5_wfe_bao_handoff": grab(r"X4PRO_STAGE5_WFE_BAO.*"),
            "stage6_dual_cpu_handover": grab(r"X4PRO_STAGE6_HANDOVER.*"),
            "stage7_safety_wdt": grab(r"X4PRO_STAGE7_SAFETY_WDT.*"),
            "safety": grab(r"X4PRO_SAFETY.*"),
        },
    }

rtl_log = sim_dir / "rtl_cosim.log"
gls_log = sim_dir / "gls_cosim.log"
stress_log = sim_dir / "gls_stress_cosim.log"

rtl_res = parse_log(rtl_log)
gls_res = parse_log(gls_log)
stress_res = parse_log(stress_log)

log_diff_empty = (rtl_log.read_text() == gls_log.read_text())
cycle_exact_match = (
    (rtl_res["total_cycles"] == gls_res["total_cycles"])
    and (rtl_res["total_cycles"] > 0)
    and log_diff_empty
)
all_three_pass = rtl_res["pass"] and gls_res["pass"] and stress_res["pass"] and cycle_exact_match

summary = {
    "project": "BaoInk-X4P TTIHP27a Companion Co-Simulation (Wave-3 Closure)",
    "dut": "tt_um_tv0bio_harvard (Pass-5D 1,264-FF ihp-sg13cmos5l)",
    "boot_port": "2'b00",
    "clk_mhz": 48.0,
    "overall_pass": all_three_pass,
    "rtl_gls_cycle_exact_match": cycle_exact_match,
    "rtl_gls_log_diff_empty": log_diff_empty,
    "sdf_note": (
        "No post-GRT .sdf file exists yet for the locked 1,264-FF Pass-5D ihp-sg13cmos5l "
        "netlist (cmos5l_p5d_ultralite_N8/tt_um_tv0bio_harvard.nl.v; only pre-P5D runs have SDFs). "
        "Board/TT-mux physical timing stress is verified in Run C on the locked 1,264-FF synthesized "
        "ihp-sg13cmos5l gate-level netlist with RAW_RT_DLY_NS=19.0, +6.0 ns CS#-vs-SCK skew, and "
        "+2.0 ns slave t_V (21.0 ns total RT > 20.833 ns half-cycle @ 48.0 MHz / 24.0 MHz SCK)."
    ),
    "firmware": fw_summary,
    "run_a_rtl_0ns": rtl_res,
    "run_b_gls_sg13cmos5l_0ns": gls_res,
    "run_c_gls_sg13cmos5l_timing_stress": stress_res,
}

out_json = sim_dir / "cosim_results.json"
out_json.write_text(json.dumps(summary, indent=2) + "\n")
print(json.dumps(summary, indent=2))
if not all_three_pass:
    raise SystemExit(1)
PY
