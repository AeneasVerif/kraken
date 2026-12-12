#!/usr/bin/env bash
# Reproducible post-P&R gate-level simulation (GLS) runner for `tt_um_leanqbe_tv0bio` (`TV0Bio`).
#
# Usage:
#   bash tools/tiny_silicon/run_gls.sh <pdk> <postpnr_nl_v> <rom_hex> <work_dir> [tb_sv]
#
# Examples:
#   bash tools/tiny_silicon/run_gls.sh ihp-sg13g2 /path/final/nl/tt_um_leanqbe_tv0bio.nl.v /path/tv0bio_rom.hex /tmp/gls_ihp
#   bash tools/tiny_silicon/run_gls.sh gf180mcuD  /path/final/nl/tt_um_leanqbe_tv0bio.nl.v /path/tv0bio_rom.hex /tmp/gls_gf180
set -euo pipefail

PDK="${1:?pdk required: ihp-sg13g2 or gf180mcuD}"
POSTPNR_NL_V="${2:?path to post-P&R netlist (.nl.v) required}"
ROM_HEX="${3:?path to ROM hex image required}"
WORK_DIR="${4:?work_dir required}"

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
TB_SV="${5:-$SCRIPT_DIR/tb_tv0bio.sv}"

APP="${LIBRELANE_APPIMAGE:-$HOME/.local/eda/librelane-devshell-x86_64.AppImage}"
PDK_ROOT="${PDK_ROOT:-$HOME/.local/eda/pdks}"
MEM_MAX="${GLS_MEMORY_MAX:-8G}"
CPU_QUOTA="${GLS_CPU_QUOTA:-250%}"

if [[ ! -x "$APP" ]]; then
  echo "ERROR: LibreLane AppImage not found or not executable: $APP" >&2
  exit 1
fi
if [[ ! -f "$POSTPNR_NL_V" ]]; then
  echo "ERROR: post-P&R netlist not found: $POSTPNR_NL_V" >&2
  exit 1
fi
if [[ ! -f "$ROM_HEX" ]]; then
  echo "ERROR: ROM hex file not found: $ROM_HEX" >&2
  exit 1
fi
if [[ ! -f "$TB_SV" ]]; then
  echo "ERROR: testbench not found: $TB_SV" >&2
  exit 1
fi

POSTPNR_NL_ABS="$(realpath "$POSTPNR_NL_V")"
ROM_HEX_ABS="$(realpath "$ROM_HEX")"
TB_SV_ABS="$(realpath "$TB_SV")"

mkdir -p "$WORK_DIR"
WORK_DIR_ABS="$(realpath "$WORK_DIR")"

declare -a STDCELL_V=()
declare -a IVERILOG_DEFS=("-DFUNCTIONAL")

if [[ "$PDK" == "ihp-sg13g2" ]]; then
  # Official IHP SG13G2 behavioral stdcell Verilog (self-contained UDPs; no USE_POWER_PINS/UNIT_DELAY).
  STDCELL_V=(
    "$PDK_ROOT/ihp-sg13g2/libs.ref/sg13g2_stdcell/verilog/sg13g2_stdcell.v"
  )
  for f in "${STDCELL_V[@]}"; do
    if [[ ! -f "$f" ]]; then
      echo "ERROR: PDK stdcell Verilog library not found: $f" >&2
      exit 1
    fi
  done
elif [[ "$PDK" == "gf180mcuD" ]]; then
  # Official GF180MCU 7T 5V behavioral stdcell Verilog:
  # - `primitives.v` defines the UDP flip-flops/latches referenced by `gf180mcu_fd_sc_mcu7t5v0.v`.
  # - `-DFUNCTIONAL` disables `specify` blocks and timing-check spec_gates.
  # - Do NOT define `USE_POWER_PINS` because LibreLane `final/nl/*.nl.v` omits power pins.
  # - Generate a scratch unit-delay (`#1`) copy for the 12 `udp_*iq_ff` DFF primitives so
  #   functional post-CTS GLS (where different clock-tree branches have unequal zero-delay buffer
  #   depths) never suffers Verilog delta-cycle shoot-through while real hold is signed off by STA.
  GF_PRIMS="$PDK_ROOT/gf180mcuD/libs.ref/gf180mcu_fd_sc_mcu7t5v0/verilog/primitives.v"
  GF_CELLS="$PDK_ROOT/gf180mcuD/libs.ref/gf180mcu_fd_sc_mcu7t5v0/verilog/gf180mcu_fd_sc_mcu7t5v0.v"
  for f in "$GF_PRIMS" "$GF_CELLS"; do
    if [[ ! -f "$f" ]]; then
      echo "ERROR: PDK stdcell Verilog library not found: $f" >&2
      exit 1
    fi
  done

  GF_CELLS_UNIT="$WORK_DIR_ABS/gf180mcu_fd_sc_mcu7t5v0_unit_dff.v"
  python3 - "$GF_CELLS" "$GF_CELLS_UNIT" <<'PYEOF'
import re, sys

src_path, dst_path = sys.argv[1], sys.argv[2]
text = open(src_path, "r", encoding="utf-8").read()
patched, count = re.subn(
    r"(gf180mcu_fd_sc_mcu7t5v0__udp_(?:h?n)_iq_ff)\s*\(",
    r"\1 #1 (",
    text,
)
if count != 12:
    raise SystemExit(
        f"ERROR: expected 12 GF180 udp_*iq_ff DFF primitive instantiations, patched {count}"
    )
with open(dst_path, "w", encoding="utf-8") as f:
    f.write("`timescale 1ns/1ps\n")
    f.write(patched)
PYEOF

  STDCELL_V=(
    "$GF_PRIMS"
    "$GF_CELLS_UNIT"
  )
else
  echo "ERROR: Unsupported PDK: $PDK (expected ihp-sg13g2 or gf180mcuD)" >&2
  exit 1
fi

SIM_BIN="$WORK_DIR_ABS/gls_${PDK}.vvp"
COMPILE_LOG="$WORK_DIR_ABS/gls_compile.log"
SIM_LOG="$WORK_DIR_ABS/gls_sim.log"

echo "=== Compiling Post-P&R Gate-Level Simulation [$PDK] ==="
echo "  Netlist : $POSTPNR_NL_ABS"
echo "  Stdcells: ${STDCELL_V[*]}"
echo "  TB      : $TB_SV_ABS"
echo "  ROM     : $ROM_HEX_ABS"
echo "  Work dir: $WORK_DIR_ABS"

systemd-run --user --scope --quiet -p "MemoryMax=${MEM_MAX}" -p "CPUQuota=${CPU_QUOTA}" \
  "$APP" iverilog -g2012 "${IVERILOG_DEFS[@]}" -o "$SIM_BIN" \
    "${STDCELL_V[@]}" \
    "$POSTPNR_NL_ABS" \
    "$TB_SV_ABS" \
  2>&1 | tee "$COMPILE_LOG"

echo "=== Running Post-P&R Gate-Level Simulation [$PDK] ==="
systemd-run --user --scope --quiet -p "MemoryMax=${MEM_MAX}" -p "CPUQuota=${CPU_QUOTA}" \
  "$APP" vvp "$SIM_BIN" "+ROM=${ROM_HEX_ABS}" \
  2>&1 | tee "$SIM_LOG"

echo "=== Post-P&R GLS PASSED [$PDK] (log: $SIM_LOG) ==="
