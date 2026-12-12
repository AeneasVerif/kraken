#!/usr/bin/env bash
# Reusable simulation runner for TV0Bio-Harvard v2 Quartz RTL & Post-P&R GLS (+ optional SDF)
set -euo pipefail

SIM_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
APP="${APP:-$HOME/.local/eda/librelane-devshell-x86_64.AppImage}"
PDK="${PDK:-$HOME/.local/eda/pdks/ihp-sg13g2}"
DUT="$SIM_DIR/../rtl/tt_um_tv0bio_harvard_v2.v"
SDF=""
SDF_MTM="max"
POWER_PINS=0
CLK_NS="20.0"
BOARD_DLY_NS="0.0"
SRAM_TACC_NS=""
SKIP_GEN=0
RUN_FUNC=1
RUN_RST360=1
RUN_RST360_EXT=1
RUN_STRAPS=1
RST360_PHASES=32
MAX_CYC=120000
LOG_FILE="$SIM_DIR/sim_quartz.log"
VVP_FILE="$SIM_DIR/tb_tv0bio_harvard_quartz.vvp"

while [[ $# -gt 0 ]]; do
  case "$1" in
    --dut)            DUT="$2"; shift 2 ;;
    --sdf)            SDF="$2"; shift 2 ;;
    --sdf-mtm)        SDF_MTM="$2"; shift 2 ;;
    --power-pins)     POWER_PINS=1; shift ;;
    --clk-ns)         CLK_NS="$2"; shift 2 ;;
    --board-dly-ns)   BOARD_DLY_NS="$2"; shift 2 ;;
    --sram-tacc-ns)   SRAM_TACC_NS="$2"; shift 2 ;;
    --skip-gen)       SKIP_GEN=1; shift ;;
    --no-func)        RUN_FUNC=0; shift ;;
    --no-rst360)      RUN_RST360=0; shift ;;
    --no-rst360-ext)  RUN_RST360_EXT=0; shift ;;
    --no-straps)      RUN_STRAPS=0; shift ;;
    --rst360-phases)  RST360_PHASES="$2"; shift 2 ;;
    --max-cyc)        MAX_CYC="$2"; shift 2 ;;
    --log)            LOG_FILE="$2"; shift 2 ;;
    --vvp)            VVP_FILE="$2"; shift 2 ;;
    *) echo "Unknown arg: $1" >&2; exit 2 ;;
  esac
done

if [[ "$SKIP_GEN" -eq 0 ]]; then
  python3 "$SIM_DIR/gen_firmware_harvard.py" --out-dir "$SIM_DIR"
fi

DEFINES=("-g2012")
if [[ -z "$SDF" ]]; then
  DEFINES+=("-DFUNCTIONAL")
else
  case "$SDF_MTM" in
    min) DEFINES+=("-gspecify" "-ginterconnect" "-Tmin" "-DUSE_SDF" "-DSDF_MTM_STR=\"MINIMUM\"") ;;
    typ) DEFINES+=("-gspecify" "-ginterconnect" "-Ttyp" "-DUSE_SDF" "-DSDF_MTM_STR=\"TYPICAL\"") ;;
    max) DEFINES+=("-gspecify" "-ginterconnect" "-Tmax" "-DUSE_SDF" "-DSDF_MTM_STR=\"MAXIMUM\"") ;;
    *) echo "Invalid --sdf-mtm: $SDF_MTM (use min|typ|max)" >&2; exit 2 ;;
  esac
fi
if [[ "$POWER_PINS" -eq 1 ]]; then
  DEFINES+=("-DUSE_POWER_PINS")
fi

SRAM_WRAPPER="$PDK/libs.ref/sg13g2_sram/verilog/RM_IHPSG13_1P_256x32_c2_bm_bist.v"
if [[ -n "$SRAM_TACC_NS" ]]; then
  # Corner-parameterized SRAM wrapper injecting exact foundry T_ACC (Slow=5.44ns, Typ=3.25ns, Fast=1.84ns)
  SRAM_WRAPPER="${VVP_FILE%.vvp}.sram_tacc.v"
  python3 - "$PDK/libs.ref/sg13g2_sram/verilog/RM_IHPSG13_1P_256x32_c2_bm_bist.v" "$SRAM_WRAPPER" "$SRAM_TACC_NS" <<'PY'
import re, sys
src = open(sys.argv[1]).read()
tacc = sys.argv[3]
# Replace default `1.0` delay on A_DOUT / specify path or assign delay with exact corner T_ACC
src = re.sub(r"\(A_CLK\s*=>\s*A_DOUT\)\s*=\s*\([^)]+\)", f"(A_CLK => A_DOUT) = ({tacc}, {tacc})", src)
src = re.sub(r"parameter\s+access_time\s*=\s*[0-9.]+", f"parameter access_time = {tacc}", src)
open(sys.argv[2], "w").write(src)
PY
fi

echo "[RUN] Compiling tb_tv0bio_harvard.sv against $DUT ..."
"$APP" -- iverilog "${DEFINES[@]}" -o "$VVP_FILE" \
  "$PDK/libs.ref/sg13g2_stdcell/verilog/sg13g2_stdcell.v" \
  "$PDK/libs.ref/sg13g2_sram/verilog/RM_IHPSG13_1P_core_behavioral_bm_bist.v" \
  "$SRAM_WRAPPER" \
  "$DUT" \
  "$SIM_DIR/tb_tv0bio_harvard.sv" 2>&1 | grep -v "ifnone with an edge-sensitive" || true

PLUSARGS=(
  "+HEX_FILE=$SIM_DIR/quartz_full_soc.hex"
  "+STRAP_HEX=$SIM_DIR/strap_probe.hex"
  "+WFE_HEX=$SIM_DIR/rst360_wfe.hex"
  "+PWM_PSRAM_HEX=$SIM_DIR/rst360_pwm_psram.hex"
  "+CLK_PERIOD_NS=$CLK_NS"
  "+QSPI_BOARD_DELAY_NS=$BOARD_DLY_NS"
  "+RUN_FUNC=$RUN_FUNC"
  "+RUN_RST360=$RUN_RST360"
  "+RUN_RST360_EXT=$RUN_RST360_EXT"
  "+RUN_STRAPS=$RUN_STRAPS"
  "+RST360_PHASES=$RST360_PHASES"
  "+MAX_CYC=$MAX_CYC"
)
if [[ -n "$SDF" ]]; then
  CLEAN_SDF="${VVP_FILE%.vvp}.clean.sdf"
  python3 "$SIM_DIR/sanitize_sdf_for_iverilog.py" --in "$SDF" --out "$CLEAN_SDF"
  PLUSARGS+=("+SDF_FILE=$CLEAN_SDF")
fi

echo "[RUN] Executing vvp $VVP_FILE ..."
stdbuf -oL "$APP" -- vvp "$VVP_FILE" "${PLUSARGS[@]}" | tee "$LOG_FILE"
