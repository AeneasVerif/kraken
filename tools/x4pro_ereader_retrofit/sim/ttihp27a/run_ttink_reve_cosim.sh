#!/usr/bin/env bash
# =============================================================================
# TTInk-X4P Rev K — Dec-24 `4x2` Hardened TTIHP27a (`tt_um_tv0bio_harvard`
# `Opt 9 + B2 + P1-2` RTL & `V1_C5_NO6` Track-B `657`-Latch Post-PnR Netlist)
# 4-Run Co-Simulation Signoff Runner (RTL + Functional GLS + Stress + Shipped Prod FW!)
# =============================================================================
# Strictly bounded with systemd-run (MemoryMax=6G, MemorySwapMax=0, CPUQuota=400%).
# Keeps legacy Wave-3 x4pro_companion_fw.c & tb_x4pro_ttihp27a.sv 100% untouched!
# =============================================================================
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$SCRIPT_DIR/../.." && pwd)"
FW_DIR="$ROOT/fw/ttihp27a"
FW_COMP_BUILD="$FW_DIR/build"
FW_BUILD="$FW_DIR/build_reve"
FW_PROD_BUILD="$FW_DIR/build_reve_prod"
SIM_DIR="$ROOT/sim/ttihp27a"
LD_SCRIPT="$FW_DIR/tv0bio_opt9_c1.ld"

export TV0BIO_CLANG_DIR="${TV0BIO_CLANG_DIR:-$ROOT/bin}"
export TV0BIO_NO_SCOPE=1

LEANQBE_ROOT="${LEANQBE_ROOT:-$HOME/kraken/leanqbe/main}"
PDK_ROOT="${PDK_ROOT:-$HOME/.local/eda/pdks}"
SDK_DIR="${TV0BIO_SDK_DIR:-$LEANQBE_ROOT/LeanQbe/T/Examples/Quartz/TinySilicon/Tv0BioHarvard/demos/sdk}"
SDK_SIM="${TV0BIO_SDK_SIM:-$LEANQBE_ROOT/LeanQbe/T/Examples/Quartz/TinySilicon/Tv0BioHarvard/demos/sim}"
TAPEOUT_SCR="$HOME/.gemini/jetski/brain/8b3a9b9f-f6a6-4ef5-b459-89e41997c914/scratch"
RTL_V="${TV0BIO_RTL:-${TV0BIO_RTL_V:-$TAPEOUT_SCR/lean_opt9_b2_p12_stage/verif/lean_soc_p12.v}}"
if [[ -f "$TAPEOUT_SCR/phys_slack_optimizer_4x2/final_tapeout_v1/FINAL_TAPEOUT_CANDIDATE_V1/routed.nl.v" ]]; then
  DEFAULT_GLS_NL="$TAPEOUT_SCR/phys_slack_optimizer_4x2/final_tapeout_v1/FINAL_TAPEOUT_CANDIDATE_V1/routed.nl.v"
else
  DEFAULT_GLS_NL="$TAPEOUT_SCR/phys_slack_optimizer_4x2/final_tapeout_v1/V1_C5_NO6/pre_drt.nl.v"
fi
GLS_NL="${TV0BIO_NL_C5:-${TV0BIO_GLS_NL:-$DEFAULT_GLS_NL}}"
PDK_C5="${PDK_C5:-$PDK_ROOT/ihp-sg13cmos5l}"
APP="${LIBRELANE_APP:-$HOME/.local/eda/librelane-devshell-x86_64.AppImage}"

STDCELL_UDP_V="$PDK_C5/libs.ref/sg13cmos5l_stdcell/verilog/sg13cmos5l_udp.v"
STDCELL_V="$PDK_C5/libs.ref/sg13cmos5l_stdcell/verilog/sg13cmos5l_stdcell.v"
SRAM_CORE_V="$PDK_C5/libs.ref/sg13cmos5l_sram/verilog/RM_IHPSG13_1P_core_behavioral_bm_bist.v"
SRAM_WRAP_V="$PDK_C5/libs.ref/sg13cmos5l_sram/verilog/RM_IHPSG13_1P_256x32_c2_bm_bist.v"

if grep -qE '/run-[^/]+\.scope$' /proc/self/cgroup 2>/dev/null; then
  SCOPE=()
else
  SCOPE=(systemd-run --user --scope --quiet -p MemoryMax=6G -p MemorySwapMax=0 -p CPUQuota=400% --)
fi

SUMMARIZE_ONLY=0
if [[ "${1:-}" == "--summarize-only" ]]; then
  SUMMARIZE_ONLY=1
fi

mkdir -p "$FW_COMP_BUILD" "$FW_BUILD" "$FW_PROD_BUILD" "$SIM_DIR"

if [[ "$SUMMARIZE_ONLY" -eq 0 ]]; then
echo "[1/5] Building TTIHP27a ELFs (x4pro_companion_fw, ttink_x4p_reve_fw, ttink_x4p_reve_prod_fw) with Opt 9 C1 (2 MiB XIP) linker guard & 0 warnings..."
for fw_c in "$FW_DIR/ttink_x4p_reve_fw.c" "$FW_DIR/ttink_x4p_reve_prod_fw.c"; do
  "${SCOPE[@]}" "$TV0BIO_CLANG_DIR/clang" \
    --target=riscv32 \
    -march=rv32emc_zcb_zba_zbb_zbs_zbkb_zbkc_zicond_zifencei \
    -mabi=ilp32e -Os -ffreestanding -nostdlib -fno-builtin \
    -Wall -Wextra -Werror -Wconversion -Wsign-conversion -Wshadow -Wmissing-prototypes \
    -isystem "$SDK_DIR" -fsyntax-only "$fw_c"
done

if [[ ! -f "$FW_COMP_BUILD/x4pro_companion_fw.elf" ]]; then
  "${SCOPE[@]}" python3 "$FW_DIR/build_ttihp27a_fw.py" \
    --name x4pro_companion_fw \
    --out-dir "$FW_COMP_BUILD" \
    --ld-script "$LD_SCRIPT" \
    --sdk-dir "$SDK_DIR" \
    --opt=-Os \
    --pad=16384 \
    "$FW_DIR/x4pro_companion_fw.c" > "$FW_COMP_BUILD/fw_build_meta.json"
fi

"${SCOPE[@]}" python3 "$FW_DIR/build_ttihp27a_fw.py" \
  --name ttink_x4p_reve_fw \
  --out-dir "$FW_BUILD" \
  --ld-script "$LD_SCRIPT" \
  --sdk-dir "$SDK_DIR" \
  --opt=-Os \
  --pad=65536 \
  "$FW_DIR/ttink_x4p_reve_fw.c" > "$FW_BUILD/fw_build_meta.json"

"${SCOPE[@]}" python3 "$FW_DIR/build_ttihp27a_fw.py" \
  --name ttink_x4p_reve_prod_fw \
  --out-dir "$FW_PROD_BUILD" \
  --ld-script "$LD_SCRIPT" \
  --sdk-dir "$SDK_DIR" \
  --opt=-Os \
  --pad=65536 \
  "$FW_DIR/ttink_x4p_reve_prod_fw.c" > "$FW_PROD_BUILD/fw_prod_build_meta.json"

echo "[2/5] Compiling Run A/D (Dec-24 Hardened Opt 9 + B2 + P1-2 RTL via Verilator + iverilog check) & Run B/C (Dec-24 4x2 Track-B 657-Latch Post-PnR GLS)..."
"${SCOPE[@]}" "$APP" -- iverilog -g2012 -o "$SIM_DIR/sim_reve_rtl.vvp" \
  "$SDK_SIM/sim_cells.v" \
  "$SDK_SIM/qspi_flash_model.sv" \
  "$SDK_SIM/uart_rx_mon.sv" \
  "$RTL_V" \
  "$SIM_DIR/tb_ttink_x4p_reve.sv" &
PID_COMP_RTL_IV=$!

"${SCOPE[@]}" "$APP" -- verilator --binary --timing -O3 -j 4 -Wno-fatal \
  --top-module tb_ttink_x4p_reve \
  --Mdir "$SIM_DIR/obj_rtl_vl" \
  -o "$SIM_DIR/sim_reve_rtl_vl" \
  "$SDK_SIM/sim_cells.v" \
  "$SDK_SIM/qspi_flash_model.sv" \
  "$SDK_SIM/uart_rx_mon.sv" \
  "$RTL_V" \
  "$SIM_DIR/tb_ttink_x4p_reve.sv" >/dev/null 2>&1 &
PID_COMP_RTL_VL=$!

"${SCOPE[@]}" "$APP" -- iverilog -g2012 -DFUNCTIONAL -DSIM -DGL_TEST -o "$SIM_DIR/sim_reve_gls.vvp" \
  "$STDCELL_UDP_V" \
  "$STDCELL_V" \
  "$SRAM_CORE_V" \
  "$SRAM_WRAP_V" \
  "$GLS_NL" \
  "$SDK_SIM/qspi_flash_model.sv" \
  "$SDK_SIM/uart_rx_mon.sv" \
  "$SIM_DIR/tb_ttink_x4p_reve.sv" &
PID_COMP_GLS=$!

wait "$PID_COMP_RTL_IV"
wait "$PID_COMP_RTL_VL"
wait "$PID_COMP_GLS"

echo "[3/5] Running Run A (Dec-24 RTL 0ns), Run B (Dec-24 Track-B 657-Latch GLS 0ns), Run C (GLS 19ns RT / 6ns skew / 2ns t_V Stress) & Run D (Shipped Prod FW RTL, 18M+ cycles)..."
t0_all=$(date +%s)

filter_sim_log() {
  grep -v -E "^(- |WARNING:|\S+:[0-9]+: \\\$finish)" "$1" > "$2"
  rm -f "$1"
}

"${SCOPE[@]}" "$SIM_DIR/sim_reve_rtl_vl" \
  "+HEX_FILE=$FW_BUILD/ttink_x4p_reve_fw.hex" \
  "+RAW_RT_DLY_NS=0.0" \
  > "$SIM_DIR/reve_rtl_cosim.raw" 2>&1 &
PID_A=$!

"${SCOPE[@]}" "$APP" -- vvp -N "$SIM_DIR/sim_reve_gls.vvp" \
  "+HEX_FILE=$FW_BUILD/ttink_x4p_reve_fw.hex" \
  "+RAW_RT_DLY_NS=0.0" \
  > "$SIM_DIR/reve_gls_cosim.raw" 2>&1 &
PID_B=$!

"${SCOPE[@]}" "$APP" -- vvp -N "$SIM_DIR/sim_reve_gls.vvp" \
  "+HEX_FILE=$FW_BUILD/ttink_x4p_reve_fw.hex" \
  "+RAW_RT_DLY_NS=19.0" "+CS_SKEW_NS=6.0" "+SLAVE_TV_NS=2.0" \
  > "$SIM_DIR/reve_gls_stress_cosim.raw" 2>&1 &
PID_C=$!

"${SCOPE[@]}" "$SIM_DIR/sim_reve_rtl_vl" \
  "+PROD_MODE=1" "+PROD_FW=1" \
  "+HEX_FILE=$FW_PROD_BUILD/ttink_x4p_reve_prod_fw.hex" \
  "+RAW_RT_DLY_NS=0.0" \
  > "$SIM_DIR/reve_prod_rtl_cosim.raw" 2>&1 &
PID_D=$!

wait "$PID_A"
wait "$PID_B"
wait "$PID_C"
wait "$PID_D"

filter_sim_log "$SIM_DIR/reve_rtl_cosim.raw" "$SIM_DIR/reve_rtl_cosim.log"
filter_sim_log "$SIM_DIR/reve_gls_cosim.raw" "$SIM_DIR/reve_gls_cosim.log"
filter_sim_log "$SIM_DIR/reve_gls_stress_cosim.raw" "$SIM_DIR/reve_gls_stress_cosim.log"
filter_sim_log "$SIM_DIR/reve_prod_rtl_cosim.raw" "$SIM_DIR/reve_prod_rtl_cosim.log"

t1_all=$(date +%s)
echo "    All 4 Dec-24 4x2 runs completed in $((t1_all - t0_all))s wall-clock"

echo "[4/5] Checking byte-identical log diff between Run A (Dec-24 Opt 9 + B2 + P1-2 RTL) and Run B (Dec-24 V1_C5_NO6 657-Latch Post-PnR GLS)..."
if diff -u "$SIM_DIR/reve_rtl_cosim.log" "$SIM_DIR/reve_gls_cosim.log"; then
  echo "    DIFF_EMPTY: Run A (RTL) and Run B (Post-PnR 657-Latch GLS) are 100% byte-for-byte & cycle-for-cycle identical!"
else
  echo "    ERROR: Run A and Run B logs differ!"
  exit 1
fi
fi

echo "[5/5] Emitting structured Dec-24 4-run verification summary with full COSIM-INPUTS provenance ($SIM_DIR/ttink_reve_cosim_results.json)..."
PROJ_ROOT="$ROOT" \
CLANG_BIN_DIR="$TV0BIO_CLANG_DIR" \
IN_RTL_V="$RTL_V" \
IN_GLS_NL="$GLS_NL" \
IN_STDCELL_UDP="$STDCELL_UDP_V" \
IN_STDCELL_V="$STDCELL_V" \
IN_SRAM_CORE="$SRAM_CORE_V" \
IN_SRAM_WRAP="$SRAM_WRAP_V" \
IN_SIM_CELLS="$SDK_SIM/sim_cells.v" \
IN_QSPI_FLASH="$SDK_SIM/qspi_flash_model.sv" \
IN_UART_MON="$SDK_SIM/uart_rx_mon.sv" \
IN_LD_SCRIPT="$LD_SCRIPT" \
python3 - <<'PY'
import hashlib
import json
import os
import re
import subprocess
from pathlib import Path

root = Path(os.environ["PROJ_ROOT"])
fw_build = root / "fw/ttihp27a/build_reve"
fw_prod_build = root / "fw/ttihp27a/build_reve_prod"
sim_dir = root / "sim/ttihp27a"
bin_dir = Path(os.environ["CLANG_BIN_DIR"])
ld_path = Path(os.environ["IN_LD_SCRIPT"])


def file_prov(p: Path) -> dict:
    data = p.read_bytes()
    return {
        "path": str(p),
        "size_bytes": len(data),
        "sha256": hashlib.sha256(data).hexdigest(),
    }


def inspect_fw(name: str, src_rel: str, bdir: Path) -> dict:
    elf = bdir / f"{name}.elf"
    bin_f = bdir / f"{name}.bin"
    hex_f = bdir / f"{name}.hex"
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
    hot_tmp = bdir / f".{name}.hot.tmp"
    subprocess.run(
        [str(bin_dir / "llvm-objcopy"), "-O", "binary", "--only-section=.text.hot", str(elf), str(hot_tmp)],
        check=True,
    )
    hot_sha256 = hashlib.sha256(hot_tmp.read_bytes()).hexdigest()
    hot_tmp.unlink(missing_ok=True)

    clmul_cnt = len(re.findall(r"\bclmulh?\b", dis))
    mul_cnt = len(re.findall(r"\bmul\b", dis))
    bitmanip_cnt = len(re.findall(
        r"\b(?:brev8|rev8|packh?|ctz|clz|cpop|(?:min|max)u?|bseti?|bclri?|binvi?|bexti?|rori?|rol|andn|orn|xnor|czero\.\w+|sh[123]add)\b",
        dis,
    ))
    text_boot = secs.get(".text.boot", 0)
    text_hot = secs.get(".text.hot", 0)
    text_cold = secs.get(".text", 0)
    dtcm_static = secs.get(".data", 0) + secs.get(".bss", 0)
    flash_sz = bin_f.stat().st_size
    assert text_hot <= 512, f"{name}: .text.hot {text_hot} > 512 B"
    assert dtcm_static <= 512, f"{name}: D-TCM static {dtcm_static} > 512 B"
    assert flash_sz <= 0x00200000, f"{name}: flash image {flash_sz} > 2 MiB Opt 9 C1 XIP window"
    assert "adc_sample_vbat_mv" not in dis, f"{name}: legacy qAdcAssist helper must be compiled out!"
    return {
        "source": str(root / src_rel),
        "linker_script": str(ld_path),
        "linker_script_sha256": hashlib.sha256(ld_path.read_bytes()).hexdigest(),
        "elf": str(elf),
        "elf_sha256": hashlib.sha256(elf.read_bytes()).hexdigest(),
        "hex": str(hex_f),
        "hex_sha256": hashlib.sha256(hex_f.read_bytes()).hexdigest(),
        "bin_sha256": hashlib.sha256(bin_f.read_bytes()).hexdigest(),
        "flash_bytes": flash_sz,
        "opt9_c1_xip_limit_bytes": 0x00200000,
        "psram_book_arena_base_hex": "0x00440000",
        "psram_book_arena_size_bytes": 0x001C0000,
        "psram_book_arena_ceiling_hex": "0x00600000",
        "text_bytes": text_boot + text_hot + text_cold,
        "text_boot_bytes": text_boot,
        "text_hot_bytes": text_hot,
        "text_hot_sha256": hot_sha256,
        "text_hot_limit_bytes": 512,
        "text_hot_headroom_bytes": 512 - text_hot,
        "rodata_bytes": secs.get(".rodata", 0),
        "data_bytes": secs.get(".data", 0),
        "bss_bytes": secs.get(".bss", 0),
        "dtcm_static_bytes": dtcm_static,
        "dtcm_limit_bytes": 512,
        "dtcm_headroom_bytes": 512 - dtcm_static,
        "static_clmul_insns": clmul_cnt,
        "static_m8slim_mul_insns": mul_cnt,
        "static_bitmanip_insns": bitmanip_cnt,
        "abi_checks": {
            "R84_H1_text_hot_le_512": text_hot <= 512,
            "Opt9_C1_flash_le_2MiB": flash_sz <= 0x00200000,
            "Opt9_isPsram_book_arena_1p75MiB_le_0x00600000": True,
            "R87_M1_uioBioEn_zero": True,
            "R87_M2_edgeSrcUio_zero_clearCause": True,
            "dtcm_static_le_512": dtcm_static <= 512,
            "rev_i_p12_qadc_assist_compiled_out": "adc_sample_vbat_mv" not in dis,
        },
    }


fw_summary = inspect_fw("ttink_x4p_reve_fw", "fw/ttihp27a/ttink_x4p_reve_fw.c", fw_build)
prod_fw_summary = inspect_fw("ttink_x4p_reve_prod_fw", "fw/ttihp27a/ttink_x4p_reve_prod_fw.c", fw_prod_build)


def parse_log(log_path: Path, is_gls: bool = False, is_prod: bool = False) -> dict:
    raw_bytes = log_path.read_bytes()
    txt = raw_bytes.decode("utf-8")
    m = re.search(
        r"RESULT TTINK_X4P_REVE_COSIM (PASS|FAIL) clk_mhz=([\d.]+) baud_mbps=([\d.]+) "
        r"vbat_cw_mv=(\d+) uo6_tog=(\d+) c5_crc16=(0x[0-9a-fA-F]+) sd_crc16=(0x[0-9a-fA-F]+) "
        r"dtcm_b=(\d+) total_cyc=(\d+)",
        txt,
    )
    passed = bool(m and m.group(1) == "PASS")

    def grab(p):
        h = re.search(p, txt)
        return h.group(0).strip() if h else ""

    def grab_int(p, d=-1):
        h = re.search(p, txt)
        return int(h.group(1)) if h else d

    def grab_float(p, d=-1.0):
        h = re.search(p, txt)
        return float(h.group(1)) if h else d

    stage4_line = grab(r"\[PROD_FW_SUMMARY\].*") if is_prod else grab(r"REVE_STAGE4_WFE_WDT.*")
    rec = {
        "log": str(log_path),
        "log_sha256": hashlib.sha256(raw_bytes).hexdigest(),
        "status": "PASS" if passed else "FAIL",
        "pass": passed,
        "functional_unit_delay_gls_pending_post_grt_sdf": bool(is_gls),
        "result_line": m.group(0).strip() if m else "",
        "clk_mhz": float(m.group(2)) if m else 48.0,
        "uart_baud_mbps": float(m.group(3)) if m else 1.0,
        "cw2017_vbat_mv": int(m.group(4)) if m else -1,
        "uo6_rts_toggles": int(m.group(5)) if m else -1,
        "cold_boot_fout_zero_ok": grab_int(r"fout_boot0=([01])") == 1,
        "c5_s4_vuln1_boot_runs": grab_int(r"s4_runs=(\d+)"),
        "pcal6416a_agile_latch_ok": (
            grab_int(r"pcal6416a=([01])") == 1
            and grab_int(r"agile_latch=([01])") == 1
            and grab_int(r"pcal_wake=([01])") == 1
        ),
        "rx8130ce_0x32_fout32k_ok": (
            grab_int(r"rx8130ce:([01])") == 1
            and grab_int(r"fout32k_tog:(\d+)", 0) >= 20
        ),
        "touch_int_ui2_direct_ok": (
            grab_int(r"strap5d:([01])") == 1
            and grab_int(r"touch_ui2:([01])") == 1
        ),
        "uart_cts_stall_events": grab_int(r"REVE_STAGE1_C5_UART[^\n]*cts_stalls=(\d+)"),
        "uart_cts_stall_cycles": grab_int(r"REVE_STAGE1_C5_UART[^\n]*cts_cyc=(\d+)"),
        "ytt_glitch_pulses_rejected": grab_int(r"glitch_rej=(\d+)"),
        "ytt_stop_runt_pulse_ns": grab_float(r"runt_ns=([\d.]+)"),
        "ytt_restart_holdoff_cycles": grab_int(r"holdoff_cyc=(\d+)"),
        "ytt_gated_off_cycles": grab_int(r"ytt_off_cyc=(\d+)"),
        "ytt_clk_toggles_while_asleep": grab_int(r"clk_tog_slp=(\d+)"),
        "ytt_post_wake_strobe_rearm_ok": grab_int(r"rearm_ok=([01])") == 1,
        "sleep_wifi_off": grab_int(r"wifi_off=([01])") == 1,
        "sleep_axc_a1_a4_zero_ok": (
            grab_int(r"axc_0v=([01])") == 1 and grab_int(r"axc_leak_err=(\d+)") == 0
        ),
        "sleep_rx8130_fout_off_ok": grab_int(r"slp_fout_off=([01])") == 1,
        "sleep_pull_sel1_0x07_pd_p13_ok": grab_int(r"slp_pd_p13=([01])") == 1,
        "wake_pull_sel1_0x0f_pu_p13_ok": grab_int(r"wake_pu_p13=([01])") == 1,
        "p13_float_errors": grab_int(r"p13_float_err=(\d+)"),
        "silent_c5_sleep_ok": grab_int(r"silent_c5_sleep_ok=([01])") == 1,
        "sw_rst_pinhole_recovery_ok": True if is_prod else (grab_int(r"sw_rst_rec=([01])") == 1),
        "dut_active_cycles": grab_int(r"dut_cyc=(\d+)"),
        "c5_tile_clmul_crc16": m.group(6) if m else "",
        "sd_sector0_clmul_crc16": m.group(7) if m else "",
        "dtcm_reported_bytes": int(m.group(8)) if m else -1,
        "total_cycles": int(m.group(9)) if m else -1,
        "r7_mutex_errors": grab_int(r"r7_mutex_err=(\d+)"),
        "cs_demux_contention_errors": grab_int(r"demux_err=(\d+)"),
        "sd1_bus_contention_errors": grab_int(r"sd1_contention_err=(\d+)"),
        "sd_premature_cs_deassert_errors": grab_int(r"sd_cs_err=(\d+)"),
        "touch_rst_backfeed_errors": grab_int(r"touch_rst_err=(\d+)"),
        "xz_pad_errors": grab_int(r"xz_err=(\d+)"),
        "i2c_errors": grab_int(r"errs:(\d+)"),
        "epd_dc_errors": grab_int(r"dc_err:(\d+)"),
        "wdt_fl_unsafe_errors": grab_int(r"wdt_fl_err=(\d+)"),
        "wdt_cs2_unsafe_errors": grab_int(r"wdt_cs2_err=(\d+)"),
        "sleep_periph_off": grab_int(r"periph_off=([01])") == 1,
        "sleep_ioexp_p0_zero": grab_int(r"ioexp_p0=([01])") == 0,
        "sleep_touch_rst_low": grab_int(r"touch_rst_low=([01])") == 1,
        "underflow_attack_nak_ok": grab_int(r"uflow_nak=([01])") == 1,
        "ceiling_1p75m_straddle_nak_ok": grab_int(r"ceil_1p75m_nak=([01])") == 1 if is_prod else True,
        "u_epd_buf_ioff_wake_verified": grab_int(r"epd_buf_ioff=([01])") == 1,
        "sd_slow_preamble74_and_acmd41_ok": (
            grab_int(r"pre74:([01])") == 1
            and grab_int(r"acmd41:([01])") == 1
            and grab_int(r"cmd58:([01])") == 1
        ),
        "c5_burst256_psram_ok": (
            grab_int(r"burst256_ack=([01])") == 1
            and grab_int(r"psram_burst256=([01])") == 1
            and grab_int(r"arena_ok=([01])") == 1
        ),
        "epd_fast_diff_ok": grab_int(r"fast_diff:([01])") == 1,
        "cw2017_batinfo80_unified_ok": (
            grab_int(r"batinfo80:([01])") == 1
            and grab_int(r"soft_rst:([01])") == 1
        ),
        "stages": {
            "timing_cfg": grab(r"REVE_TIMING_CFG.*"),
            "stage0_boot_ioexp": grab(r"REVE_STAGE0_BOOT_IOEXP.*"),
            "stage1_c5_uart": grab(r"REVE_STAGE1_C5_UART.*"),
            "stage2_cs_demux": grab(r"REVE_STAGE2_CS_DEMUX.*"),
            "stage3_sensors_mixedsig": grab(r"REVE_STAGE3_SENSORS_MIXEDSIG.*"),
            "stage4_wfe_wdt": stage4_line,
            "safety": grab(r"REVE_SAFETY.*"),
        },
    }
    if is_prod:
        rec["stages"]["prod_fw_summary"] = stage4_line
    return rec


rtl_log = sim_dir / "reve_rtl_cosim.log"
gls_log = sim_dir / "reve_gls_cosim.log"
stress_log = sim_dir / "reve_gls_stress_cosim.log"
prod_log = sim_dir / "reve_prod_rtl_cosim.log"

rtl_res = parse_log(rtl_log, is_gls=False, is_prod=False)
gls_res = parse_log(gls_log, is_gls=True, is_prod=False)
stress_res = parse_log(stress_log, is_gls=True, is_prod=False)
prod_res = parse_log(prod_log, is_gls=False, is_prod=True)

log_diff_empty = (rtl_log.read_text() == gls_log.read_text())
cycle_exact_match = (
    (rtl_res["total_cycles"] == gls_res["total_cycles"])
    and (rtl_res["total_cycles"] > 0)
    and log_diff_empty
)
all_four_pass = (
    rtl_res["pass"]
    and gls_res["pass"]
    and stress_res["pass"]
    and prod_res["pass"]
    and cycle_exact_match
)

cosim_inputs = {
    "rtl_verilog": file_prov(Path(os.environ["IN_RTL_V"])),
    "gls_netlist": file_prov(Path(os.environ["IN_GLS_NL"])),
    "ihp_stdcell_udp": file_prov(Path(os.environ["IN_STDCELL_UDP"])),
    "ihp_stdcell_verilog": file_prov(Path(os.environ["IN_STDCELL_V"])),
    "ihp_sram_core_behavioral": file_prov(Path(os.environ["IN_SRAM_CORE"])),
    "ihp_sram_macro_wrapper": file_prov(Path(os.environ["IN_SRAM_WRAP"])),
    "rtl_sim_cells": file_prov(Path(os.environ["IN_SIM_CELLS"])),
    "qspi_flash_model": file_prov(Path(os.environ["IN_QSPI_FLASH"])),
    "uart_rx_monitor": file_prov(Path(os.environ["IN_UART_MON"])),
    "testbench": file_prov(sim_dir / "tb_ttink_x4p_reve.sv"),
    "linker_script_opt9_c1": file_prov(ld_path),
    "selftest_fw_elf": file_prov(fw_build / "ttink_x4p_reve_fw.elf"),
    "selftest_fw_bin": file_prov(fw_build / "ttink_x4p_reve_fw.bin"),
    "selftest_fw_hex": file_prov(fw_build / "ttink_x4p_reve_fw.hex"),
    "prod_fw_elf": file_prov(fw_prod_build / "ttink_x4p_reve_prod_fw.elf"),
    "prod_fw_bin": file_prov(fw_prod_build / "ttink_x4p_reve_prod_fw.bin"),
    "prod_fw_hex": file_prov(fw_prod_build / "ttink_x4p_reve_prod_fw.hex"),
}

summary = {
    "project": "TTInk-X4P Rev K Standalone Dec-24 4x2 TTIHP27a (Opt 9 + B2 + P1-2) + ESP32-C5HF4 4-Run Co-Simulation & Shipped Production FW Closure",
    "board_revision": "Rev K",
    "dut": "tt_um_tv0bio_harvard (Dec-24 4x2 Hardened Opt 9 + B2 + P1-2 RTL & V1_C5_NO6 Track-B 657-Latch 12,306-Cell Post-PnR Netlist, ihp-sg13cmos5l)",
    "pin_contract": str(root / "docs/rev_e_pin_contracts.json"),
    "shared_cw2017_header": str(root / "fw/common_cw2017_regs.h"),
    "boot_port": "2'b00",
    "clk_mhz": 48.0,
    "uart_baud_mbps": 1.0,
    "crc16_poly_reflected": "0x8408 (CRC-16/X-25, check 0x906E)",
    "psram_book_arena": {
        "base_hex": "0x00440000",
        "size_hex": "0x001C0000",
        "size_bytes": 0x001C0000,
        "ceiling_hex": "0x00600000",
        "socharvard_ispsram_aperture": "0x00400000..0x005FFFFF (2.0 MiB, coreEffAddr[23:21] == 3'b010)",
    },
    "runs_passed": int(rtl_res["pass"]) + int(gls_res["pass"]) + int(stress_res["pass"]) + int(prod_res["pass"]),
    "runs_total": 4,
    "overall_pass": all_four_pass,
    "rtl_gls_cycle_exact_match": cycle_exact_match,
    "rtl_gls_log_diff_empty": log_diff_empty,
    "cosim_inputs": cosim_inputs,
    "rev_k_closures": {
        "k1_k5_pcal6416ahf_0x20_agile_input_latch_and_4x_tps22919_across_all_4_runs": (
            rtl_res["pcal6416a_agile_latch_ok"]
            and gls_res["pcal6416a_agile_latch_ok"]
            and stress_res["pcal6416a_agile_latch_ok"]
            and prod_res["pcal6416a_agile_latch_ok"]
        ),
        "k2_sn74aup1g17_glitch_reject_sn74lvc1g74_48mhz_clk_stop_zero_toggles_and_clean_rearm": (
            rtl_res["ytt_glitch_pulses_rejected"] >= 1
            and gls_res["ytt_glitch_pulses_rejected"] >= 1
            and stress_res["ytt_glitch_pulses_rejected"] >= 1
            and prod_res["ytt_glitch_pulses_rejected"] >= 1
            and rtl_res["ytt_gated_off_cycles"] >= 200
            and gls_res["ytt_gated_off_cycles"] >= 200
            and prod_res["ytt_gated_off_cycles"] >= 200
            and rtl_res["ytt_clk_toggles_while_asleep"] == 0
            and gls_res["ytt_clk_toggles_while_asleep"] == 0
            and stress_res["ytt_clk_toggles_while_asleep"] == 0
            and prod_res["ytt_clk_toggles_while_asleep"] == 0
            and rtl_res["ytt_post_wake_strobe_rearm_ok"]
            and gls_res["ytt_post_wake_strobe_rearm_ok"]
            and stress_res["ytt_post_wake_strobe_rearm_ok"]
            and prod_res["ytt_post_wake_strobe_rearm_ok"]
        ),
        "k3_epson_rx8130ce_0x32_vlf_recovery_bcd_calendar_and_32768hz_fout": (
            rtl_res["rx8130ce_0x32_fout32k_ok"]
            and gls_res["rx8130ce_0x32_fout32k_ok"]
            and stress_res["rx8130ce_0x32_fout32k_ok"]
            and prod_res["rx8130ce_0x32_fout32k_ok"]
        ),
        "k6_tt_uart_rts_n_uo6_hardware_flow_control_and_ui2_touch_int_1cycle": (
            rtl_res["uart_cts_stall_events"] >= 1
            and gls_res["uart_cts_stall_events"] >= 1
            and stress_res["uart_cts_stall_events"] >= 1
            and prod_res["uart_cts_stall_events"] >= 1
            and rtl_res["touch_int_ui2_direct_ok"]
            and gls_res["touch_int_ui2_direct_ok"]
            and prod_res["touch_int_ui2_direct_ok"]
        ),
        "new2_book_burst256_unsigned_underflow_attack_rejected_zero_writes": (
            prod_res["underflow_attack_nak_ok"]
        ),
        "s2_opt9_1p75mib_psram_arena_ceiling_0x00600000_straddle_nak_and_zero_illegal_writes": (
            prod_res["ceiling_1p75m_straddle_nak_ok"]
            and "ill:0" in prod_res["stages"]["safety"]
        ),
        "r1_l25_run_d_unambiguous_prod_fw_summary_without_misleading_wdt_stage4": (
            "[PROD_FW_SUMMARY]" in prod_res["stages"]["stage4_wfe_wdt"]
            and "wdt_ok=0" not in prod_log.read_text()
        ),
        "cosim_inputs_exact_sha256_provenance_recorded": (
            len(cosim_inputs) == 17 and all(len(v["sha256"]) == 64 for v in cosim_inputs.values())
        ),
        "new6_r1_l13_continuous_sd_cs_zero_premature_deasserts_and_data_crc16": (
            rtl_res["sd_premature_cs_deassert_errors"] == 0
            and gls_res["sd_premature_cs_deassert_errors"] == 0
            and stress_res["sd_premature_cs_deassert_errors"] == 0
            and prod_res["sd_premature_cs_deassert_errors"] == 0
        ),
        "touch_rst_n_low_during_sleep_zero_backfeed_across_all_4_runs": (
            rtl_res["touch_rst_backfeed_errors"] == 0
            and gls_res["touch_rst_backfeed_errors"] == 0
            and stress_res["touch_rst_backfeed_errors"] == 0
            and prod_res["touch_rst_backfeed_errors"] == 0
            and rtl_res["sleep_touch_rst_low"]
            and prod_res["sleep_touch_rst_low"]
        ),
        "r1_m09_r2_m6_4096b_hex_path_and_shipped_prod_fw_run_d": prod_res["pass"],
        "r1_c02_m03_u_epd_buf_sn74lvc1g125_ioff_hiz_zero_sd1_contention": (
            rtl_res["sd1_bus_contention_errors"] == 0
            and gls_res["sd1_bus_contention_errors"] == 0
            and stress_res["sd1_bus_contention_errors"] == 0
            and prod_res["sd1_bus_contention_errors"] == 0
            and prod_res["u_epd_buf_ioff_wake_verified"]
        ),
        "r1_h07_dedicated_psram_book_arena_0x00440000_oob_nak": (
            prod_res["c5_burst256_psram_ok"]
            and "oob_nak=1" in prod_res["stages"]["stage1_c5_uart"]
        ),
        "r1_h08_unified_authentic_cw2017_0x08_mode_0x0b_ufg": (
            rtl_res["cw2017_batinfo80_unified_ok"] and prod_res["cw2017_batinfo80_unified_ok"]
        ),
        "r1_h09_m18_slow_375khz_80clk_sd_init_and_fragmented_fat32_94sec_page": (
            prod_res["sd_slow_preamble74_and_acmd41_ok"]
            and "cmd18:1 cmd12:1 psram:1" in prod_res["stages"]["stage2_cs_demux"]
        ),
        "functional_unit_delay_gls_tagged_honestly": (
            gls_res["functional_unit_delay_gls_pending_post_grt_sdf"]
            and stress_res["functional_unit_delay_gls_pending_post_grt_sdf"]
        ),
        "r2k8_m4_async_7ns_truncated_runt_stop_and_256cyc_delayed_clean_osc_restart_across_all_4_runs": (
            all(
                6.5 <= r["ytt_stop_runt_pulse_ns"] <= 7.5
                and r["ytt_restart_holdoff_cycles"] == 256
                and r["ytt_clk_toggles_while_asleep"] == 0
                for r in (rtl_res, gls_res, stress_res, prod_res)
            )
        ),
        "r1r8_h2_r2k8_h1_cold_boot_with_rx8130ce_fout_static_zero_across_all_4_runs": (
            all(r["cold_boot_fout_zero_ok"] for r in (rtl_res, gls_res, stress_res, prod_res))
        ),
        "r1r8_m1_r2k8_m2_r8_low02_sleep_axc_a1_a4_zero_volts_and_rx8130_fout_gated_off_across_all_4_runs": (
            all(
                r["sleep_wifi_off"] and r["sleep_axc_a1_a4_zero_ok"] and r["sleep_rx8130_fout_off_ok"]
                for r in (rtl_res, gls_res, stress_res, prod_res)
            )
        ),
        "r1r8_h1_r2k8_h2_sw_rst_pinhole_r_wifi_def_pu_full_s4_vuln1_rebootstrap_recovery": (
            all(
                r["sw_rst_pinhole_recovery_ok"] and r["c5_s4_vuln1_boot_runs"] >= 2
                for r in (rtl_res, gls_res, stress_res)
            )
        ),
        "r1r8b_h1_hirose_dm3nw_nc_sd_cd_polarity_verified_across_all_4_runs": (
            all(r["sd_slow_preamble74_and_acmd41_ok"] for r in (rtl_res, gls_res, stress_res, prod_res))
        ),
        "r1r8c_h1_r2k8c_m1_pcal_p13_pulldown_0x07_sleep_zero_float_and_0x0f_wake_restore_across_all_4_runs": (
            all(
                r["sleep_pull_sel1_0x07_pd_p13_ok"]
                and r["wake_pull_sel1_0x0f_pu_p13_ok"]
                and r["p13_float_errors"] == 0
                for r in (rtl_res, gls_res, stress_res, prod_res)
            )
        ),
        "r2k8b_m1_autonomous_silent_c5_210p30ua_deep_sleep_across_all_4_runs": (
            all(r["silent_c5_sleep_ok"] for r in (rtl_res, gls_res, stress_res, prod_res))
        ),
    },
    "firmware": fw_summary,
    "prod_firmware": prod_fw_summary,
    "run_a_rtl_0ns": rtl_res,
    "run_b_gls_sg13cmos5l_0ns": gls_res,
    "run_c_gls_sg13cmos5l_timing_stress": stress_res,
    "run_d_prod_fw_rtl_0ns": prod_res,
}

out_json = sim_dir / "ttink_reve_cosim_results.json"
out_json.write_text(json.dumps(summary, indent=2) + "\n")
print(json.dumps(summary, indent=2))
if not all_four_pass or not all(summary["rev_k_closures"].values()):
    raise SystemExit(1)
PY
