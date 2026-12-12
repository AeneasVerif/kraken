#!/usr/bin/env bash
# Reproducible physical synthesis, placement, routing, optimization, DRC/LVS/STA signoff
# runner for `tt_um_leanqbe_tv0bio` (`TV0Bio`).
#
# Usage:
#   bash tools/tiny_silicon/run_signoff.sh <pdk> <rtl_v> <work_dir> <tag> [clock_ns] [synth_strategy] [density_pct] [heuristic_diodes]
#
# Optional environment overrides:
#   TILE_SIZE=4x2                  (2x2 | 3x2 | 4x2; exact Tiny Tapeout foundry tile grid)
#   SYNTH_ABC_BUFFERING=true       (enable ABC fanout buffering for AREA 0..2 / DELAY 0..3)
#   DESIGN_REPAIR_TIE_FANOUT=true  (OpenROAD tie-cell fanout replication)
#   DRT_THREADS=4                  (TritonRoute detailed routing threads)
#   SIGNOFF_DRY_RUN=0              (set to 1 to emit config JSON and exit without running PnR)
#
# Examples:
#   bash tools/tiny_silicon/run_signoff.sh ihp-sg13g2 /path/tt_um_leanqbe_tv0bio_v2.v /tmp/ll_ihp ihp_v2_area3 10.5 "AREA 3" 75
#   bash tools/tiny_silicon/run_signoff.sh gf180mcuD  /path/tt_um_leanqbe_tv0bio_v2.v /tmp/ll_gf  gf180_v2_area3 44.0 "AREA 3" 68
set -euo pipefail

PDK="${1:?pdk required: ihp-sg13g2 or gf180mcuD}"
RTL_V="${2:?path to tt_um_leanqbe_tv0bio.v required}"
WORK_DIR="${3:?work_dir required}"
TAG="${4:?run tag required}"
CLOCK_NS="${5:-20.0}"
SYNTH_STRAT="${6:-AREA 3}"
DENSITY_PCT="${7:-68}"
HEURISTIC_DIODES="${8:-false}"

TILE_SIZE="${TILE_SIZE:-4x2}"
SYNTH_ABC_BUF="${SYNTH_ABC_BUFFERING:-true}"
TIE_FANOUT="${DESIGN_REPAIR_TIE_FANOUT:-true}"
DRT_THREADS="${DRT_THREADS:-4}"

APP="${LIBRELANE_APPIMAGE:-$HOME/.local/eda/librelane-devshell-x86_64.AppImage}"
PDK_ROOT="${PDK_ROOT:-$HOME/.local/eda/pdks}"
MEM_MAX="${EDA_MEMORY_MAX:-10G}"
CPU_QUOTA="${EDA_CPU_QUOTA:-250%}"

mkdir -p "$WORK_DIR"
cp -f "$RTL_V" "$WORK_DIR/tt_um_leanqbe_tv0bio.v"

if [[ "$PDK" == "ihp-sg13g2" ]]; then
  # Official Tiny Tapeout IHP SG13G2 tile grid (1x1 = 202.08 x 154.98 um; site 0.48 x 3.78 um)
  case "$TILE_SIZE" in
    2x2) DIE_AREA="[0, 0, 404.16, 309.96]" ;;
    3x2) DIE_AREA="[0, 0, 606.24, 309.96]" ;;
    4x2) DIE_AREA="[0, 0, 808.32, 309.96]" ;;
    *) echo "Unsupported TILE_SIZE for ihp-sg13g2: $TILE_SIZE (expected 2x2, 3x2, or 4x2)" >&2; exit 1 ;;
  esac
  EXTRA_CFG=',
  "CTS_SINK_CLUSTERING_SIZE": 10,
  "DESIGN_REPAIR_MAX_SLEW_PCT": 20,
  "DESIGN_REPAIR_MAX_CAP_PCT": 20,
  "GRT_DESIGN_REPAIR_MAX_SLEW_PCT": 28,
  "GRT_DESIGN_REPAIR_MAX_CAP_PCT": 20,
  "PL_RESIZER_SETUP_MAX_UTIL_PCT": 88,
  "GRT_RESIZER_SETUP_MAX_UTIL_PCT": 90'
elif [[ "$PDK" == "gf180mcuD" ]]; then
  # Official Tiny Tapeout GF180MCU D tile grid (1x1 = 346.64 x 160.72 um; site 0.56 x 3.92 um; TTGF27a).
  # Includes OpenRCX-calibrated LAYERS_RC (ohm/um, pF/um per gf180mcu_fd_sc_mcu7t5v0 .lib units)
  # because the GF180 PDK leaves LAYERS_RC=None and nom.tlef omits lateral coupling cap (~3x low).
  # Caps GPL/RSZ utilization growth to prevent post-repair DPL-0036 / 500um legalizer displacement,
  # and disables post-GRT setup unbuffering so slew/cap repair buffers are preserved into DRT.
  case "$TILE_SIZE" in
    2x2) DIE_AREA="[0, 0, 693.28, 321.44]" ;;
    3x2) DIE_AREA="[0, 0, 1039.92, 321.44]" ;;
    4x2) DIE_AREA="[0, 0, 1386.56, 321.44]" ;;
    *) echo "Unsupported TILE_SIZE for gf180mcuD: $TILE_SIZE (expected 2x2, 3x2, or 4x2)" >&2; exit 1 ;;
  esac
  EXTRA_CFG=',
  "STD_CELL_LIBRARY": "gf180mcu_fd_sc_mcu7t5v0",
  "MAX_FANOUT_CONSTRAINT": 8,
  "MAX_TRANSITION_CONSTRAINT": 3.0,
  "MAX_CAPACITANCE_CONSTRAINT": 0.2,
  "PL_WIRE_LENGTH_COEF": 0.25,
  "PL_KEEP_RESIZE_BELOW_OVERFLOW": 0.25,
  "PL_RESIZER_SETUP_MAX_UTIL_PCT": 82,
  "PL_RESIZER_SETUP_MAX_BUFFER_PCT": 25,
  "GRT_RESIZER_SETUP_MAX_UTIL_PCT": 85,
  "GRT_RESIZER_SETUP_BUFFER_REMOVAL": false,
  "DESIGN_REPAIR_MAX_SLEW_PCT": 20,
  "DESIGN_REPAIR_MAX_CAP_PCT": 20,
  "DESIGN_REPAIR_MAX_WIRE_LENGTH": 0,
  "GRT_DESIGN_REPAIR_MAX_SLEW_PCT": 28,
  "GRT_DESIGN_REPAIR_MAX_CAP_PCT": 20,
  "GRT_DESIGN_REPAIR_MAX_WIRE_LENGTH": 0,
  "CTS_MAX_CAP": 0.14,
  "CTS_CLK_MAX_WIRE_LENGTH": 300,
  "CTS_SINK_CLUSTERING_SIZE": 8,
  "LAYERS_RC": {
    "min_*": {
      "Metal1": {"res": 0.330, "cap": 0.00019},
      "Metal2": {"res": 0.271, "cap": 0.00019},
      "Metal3": {"res": 0.271, "cap": 0.00019},
      "Metal4": {"res": 0.271, "cap": 0.00019},
      "Metal5": {"res": 0.114, "cap": 0.00017}
    },
    "nom_*": {
      "Metal1": {"res": 0.391, "cap": 0.00023},
      "Metal2": {"res": 0.321, "cap": 0.00023},
      "Metal3": {"res": 0.321, "cap": 0.00023},
      "Metal4": {"res": 0.321, "cap": 0.00023},
      "Metal5": {"res": 0.136, "cap": 0.00021}
    },
    "max_*": {
      "Metal1": {"res": 0.452, "cap": 0.00029},
      "Metal2": {"res": 0.371, "cap": 0.00029},
      "Metal3": {"res": 0.371, "cap": 0.00029},
      "Metal4": {"res": 0.371, "cap": 0.00029},
      "Metal5": {"res": 0.159, "cap": 0.00026}
    }
  }'
else
  echo "Unsupported PDK: $PDK" >&2
  exit 1
fi

CFG_JSON="$WORK_DIR/config_${TAG}.json"
cat > "$CFG_JSON" <<EOF
{
  "DESIGN_NAME": "tt_um_leanqbe_tv0bio",
  "VERILOG_FILES": ["dir::tt_um_leanqbe_tv0bio.v"],
  "CLOCK_PORT": "clk",
  "CLOCK_PERIOD": ${CLOCK_NS},
  "FP_SIZING": "absolute",
  "DIE_AREA": ${DIE_AREA},
  "SYNTH_STRATEGY": "${SYNTH_STRAT}",
  "SYNTH_SIZING": true,
  "SYNTH_ABC_BUFFERING": ${SYNTH_ABC_BUF},
  "SYNTH_SHARE_RESOURCES": true,
  "PL_TARGET_DENSITY_PCT": ${DENSITY_PCT},
  "PL_TIMING_DRIVEN": true,
  "PL_ROUTABILITY_DRIVEN": true,
  "DESIGN_REPAIR_TIE_FANOUT": ${TIE_FANOUT},
  "GRT_OVERFLOW_ITERS": 100,
  "GRT_ANTENNA_REPAIR_ITERS": 15,
  "RUN_POST_GRT_DESIGN_REPAIR": true,
  "RUN_POST_GRT_RESIZER_TIMING": true,
  "RUN_HEURISTIC_DIODE_INSERTION": ${HEURISTIC_DIODES},
  "RUN_ANTENNA_REPAIR": true,
  "DRT_THREADS": ${DRT_THREADS},
  "DRT_OPT_ITERS": 64${EXTRA_CFG}
}
EOF

if [[ "${SIGNOFF_DRY_RUN:-0}" == "1" ]]; then
  echo "=== Dry-run: wrote $CFG_JSON (TILE_SIZE=$TILE_SIZE; skipping LibreLane execution) ==="
  exit 0
fi

echo "=== Launching LibreLane 3.0.17 [$PDK | $TAG | tile=$TILE_SIZE | T=${CLOCK_NS}ns | $SYNTH_STRAT | dens=${DENSITY_PCT}%] ==="
systemd-run --user --scope --quiet -p "MemoryMax=${MEM_MAX}" -p "CPUQuota=${CPU_QUOTA}" \
  "$APP" librelane --pdk-root "$PDK_ROOT" --pdk "$PDK" --run-tag "$TAG" --overwrite "$CFG_JSON"

METRICS="$WORK_DIR/runs/$TAG/final/metrics.json"
echo "=== Final Signoff Metrics ($METRICS) ==="
python3 - "$METRICS" <<'PYEOF'
import json, sys
m = json.load(open(sys.argv[1]))
keys = [
  "design__instance__count__stdcell",
  "design__instance__area__stdcell",
  "design__instance__utilization__stdcell",
  "design__die__area",
  "design__core__area",
  "route__wirelength",
  "route__drc_errors",
  "magic__drc_error__count",
  "klayout__drc_error__count",
  "design__lvs_error__count",
  "antenna__violating__nets",
  "antenna__violating__pins",
  "timing__setup__ws",
  "timing__setup__tns",
  "timing__setup_vio__count",
  "timing__hold__ws",
  "timing__hold__tns",
  "timing__hold_vio__count",
  "design__max_slew_violation__count",
  "design__max_cap_violation__count",
  "design__max_fanout_violation__count",
  "power__total"
]
for k in keys:
  if k in m:
    print(f"  {k}: {m[k]}")
PYEOF
