#!/usr/bin/env bash
# Portable end-to-end reproduction driver for TT27a Fast ADC (IHP SG13CMOS5L, Rev4).
# Zero hardcoded user home directories, symlinks, or conversation UUIDs.
#
# Usage:
#   ./scripts/reproduce_all.sh --quick    # Fast portability, consistency, Verilator lint, JSON check & live RTL co-sim (~10s)
#   ./scripts/reproduce_all.sh --spice    # Pre-layout ngspice-47 M1/M3 characterization & MC suites
#   ./scripts/reproduce_all.sh --pnr      # Harden sar_logic_slice, analog_support_dig & dig_backend in LibreLane
#   ./scripts/reproduce_all.sh --rtl      # Verilator lint + Icarus RTL + 3-corner OpenSTA + 3-corner SDF GLS + bring-up co-sim
#   ./scripts/reproduce_all.sh --layout   # Rebuild SAR slice, analog support & TT27a 4x2 top + DRC/LVS/Precheck/RC-PEX
#   ./scripts/reproduce_all.sh --rcpex    # Post-layout real Magic RC-PEX PVT, FFTs, high-fin BW, 32-code ETS & 4x bank
#   ./scripts/reproduce_all.sh --pcb      # Regenerate 4-layer KiCad 8 eval PCB, ERC/DRC, live ngspice PCB-SIM & 132-item checklist audit
#   ./scripts/reproduce_all.sh --figures  # Regenerate all analytical matplotlib & KLayout layout PNG figures
#   ./scripts/reproduce_all.sh --all      # Run every stage end-to-end
set -euo pipefail

_CLEANUP_DIRS=()
_cleanup_tmpdirs() {
  local d
  for d in "${_CLEANUP_DIRS[@]:-}"; do
    if [ -n "$d" ]; then rm -rf "$d"; fi
  done
}
trap _cleanup_tmpdirs EXIT

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
cd "$ROOT_DIR"

export PDK_ROOT="${PDK_ROOT:-$HOME/.local/eda/pdks}"
if [ -d "$PDK_ROOT/ihp-sg13cmos5l/libs.tech" ]; then
  PDK5L="$PDK_ROOT/ihp-sg13cmos5l"
elif [ -d "$PDK_ROOT/libs.tech" ]; then
  PDK5L="$PDK_ROOT"
else
  PDK5L="$PDK_ROOT/ihp-sg13cmos5l"
fi

if [ -z "${NGSPICE:-}" ]; then
  if [ -x "$HOME/.local/eda/ngspice/bin/ngspice" ]; then
    NGSPICE="$HOME/.local/eda/ngspice/bin/ngspice"
  elif command -v ngspice >/dev/null 2>&1; then
    NGSPICE="$(command -v ngspice)"
  else
    NGSPICE="ngspice"
  fi
fi
export NGSPICE

if [ -z "${EDA_SHELL+x}" ]; then
  if [ -x "$HOME/.local/eda/librelane-devshell-x86_64.AppImage" ]; then
    EDA_SHELL="$HOME/.local/eda/librelane-devshell-x86_64.AppImage"
  else
    EDA_SHELL=""
  fi
fi
export EDA_SHELL

if [ -z "${PYTHON_AMS:-}" ]; then
  if [ -x "$HOME/.mamba/envs/ams/bin/python" ]; then
    PYTHON_AMS="$HOME/.mamba/envs/ams/bin/python"
  else
    PYTHON_AMS="$(command -v python3)"
  fi
fi
export PYTHON_AMS

export QT_QPA_PLATFORM="${QT_QPA_PLATFORM:-offscreen}"
export KLAYOUT_PATH="${KLAYOUT_PATH:-$PDK5L/libs.tech/klayout}"
export KLAYOUT_HOME="${KLAYOUT_HOME:-$PDK5L/libs.tech/klayout}"
export OMP_NUM_THREADS="${OMP_NUM_THREADS:-1}"
export OPENBLAS_NUM_THREADS="${OPENBLAS_NUM_THREADS:-1}"

run_eda() {
  if [ -n "$EDA_SHELL" ] && [ -x "$EDA_SHELL" ]; then
    "$EDA_SHELL" "$@"
  else
    "$@"
  fi
}

build_temp_pdk_overlay() {
  # Build a transient symlink overlay in TMPDIR so git remains 100% symlink-free!
  local ov="$1"
  mkdir -p "$ov/ihp-sg13cmos5l/libs.tech/librelane/sg13cmos5l_stdcell"
  ln -s "$PDK5L/libs.ref" "$ov/ihp-sg13cmos5l/libs.ref"
  for d in gnucap klayout magic netgen ngspice parasitics verilog-a xschem xyce; do
    [ -e "$PDK5L/libs.tech/$d" ] && ln -s "$PDK5L/libs.tech/$d" "$ov/ihp-sg13cmos5l/libs.tech/$d"
  done
  for f in IHP_rcx_patterns.rules config.tcl sg13cmos5l_io; do
    [ -e "$PDK5L/libs.tech/librelane/$f" ] && ln -s "$PDK5L/libs.tech/librelane/$f" "$ov/ihp-sg13cmos5l/libs.tech/librelane/$f"
  done
  for f in latch_map.v pnr_exclude.cells synth_exclude.cells tracks.info tribuff_map.v; do
    [ -e "$PDK5L/libs.tech/librelane/sg13cmos5l_stdcell/$f" ] && \
      ln -s "$PDK5L/libs.tech/librelane/sg13cmos5l_stdcell/$f" "$ov/ihp-sg13cmos5l/libs.tech/librelane/sg13cmos5l_stdcell/$f"
  done
  cp "$ROOT_DIR/pnr/pdk_overlay/sg13cmos5l_stdcell_config.tcl" \
     "$ov/ihp-sg13cmos5l/libs.tech/librelane/sg13cmos5l_stdcell/config.tcl"
}

usage() {
  cat <<'EOF'
Usage: ./scripts/reproduce_all.sh [OPTIONS]

Options (may be combined):
  --quick    Fast portability & integrity check: PDK/tool check, Doc<->RTL<->Layout
             consistency & mutation gate, Verilator RTL lint, syntax & JSON NaN check,
             and live host-SPI RTL co-sim self-test (~10 s).
  --spice    Pre-layout ngspice-47 M1/M3 schematic verification & Monte Carlo suites.
  --pnr      Harden sar_logic_slice, analog_support_dig, and dig_backend in LibreLane.
  --rtl      Verilator lint, Icarus RTL regression, 3-corner OpenSTA & SDF GLS, bring-up CLI.
  --layout   Build SAR slice, analog support & TT27a 4x2 top + DRC, antenna, LVS, Precheck & PEX.
  --rcpex    Run all real Magic RC-PEX verification suites (PVT, FFTs, high-fin BW, ETS, 4x bank).
  --pcb      Regenerate KiCad 8 eval PCB schematics/BOM/layout, ERC/DRC, live ngspice PCB-SIM & 132-item azonenberg checklist audit.
  --figures  Regenerate analytical matplotlib figures and KLayout GDS renders into docs/img/.
  --all      Execute all stages end-to-end.
EOF
}

DO_QUICK=0; DO_SPICE=0; DO_PNR=0; DO_RTL=0; DO_LAYOUT=0; DO_RCPEX=0; DO_PCB=0; DO_FIGURES=0
[ $# -eq 0 ] && { usage; exit 1; }
while [ $# -gt 0 ]; do
  case "$1" in
    --quick)   DO_QUICK=1 ;;
    --spice)   DO_SPICE=1 ;;
    --pnr)     DO_PNR=1 ;;
    --rtl)     DO_RTL=1 ;;
    --layout)  DO_LAYOUT=1 ;;
    --rcpex)   DO_RCPEX=1 ;;
    --pcb)     DO_PCB=1 ;;
    --figures) DO_FIGURES=1 ;;
    --all)     DO_SPICE=1; DO_PNR=1; DO_LAYOUT=1; DO_RCPEX=1; DO_RTL=1; DO_PCB=1; DO_FIGURES=1; DO_QUICK=1 ;;
    -h|--help) usage; exit 0 ;;
    *) echo "ERROR: Unknown option: $1" >&2; usage >&2; exit 2 ;;
  esac
  shift
done

check_env() {
  echo "[ENV] ROOT_DIR   = $ROOT_DIR"
  echo "[ENV] PDK5L      = $PDK5L"
  echo "[ENV] NGSPICE    = $NGSPICE"
  echo "[ENV] EDA_SHELL  = ${EDA_SHELL:-<PATH>}"
  echo "[ENV] PYTHON_AMS = $PYTHON_AMS"
  [ -d "$PDK5L/libs.tech" ] || { echo "ERROR: ihp-sg13cmos5l PDK not found at $PDK5L" >&2; exit 1; }
}

ensure_osdi() {
  # Locate or compile required Verilog-A OSDI libraries (psp103, r3_cmc, cap_cmomi) on fresh checkouts.
  local cands=()
  [ -n "${OSDI_DIR:-}" ] && cands+=("$OSDI_DIR")
  cands+=("$PDK5L/libs.tech/ngspice/osdi" "$ROOT_DIR/osdi")
  for d in "${cands[@]}"; do
    if [ -f "$d/psp103.osdi" ] && [ -f "$d/r3_cmc.osdi" ] && [ -f "$d/cap_cmomi.osdi" ]; then
      export OSDI_DIR="$d"
      echo "[ENV] OSDI_DIR   = $OSDI_DIR"
      return 0
    fi
  done
  local build_dir="${OSDI_DIR:-${TMPDIR:-/tmp}/tt27a_osdi_cache}"
  local ovaf=""
  if [ -n "${OPENVAF:-}" ] && [ -x "$OPENVAF" ]; then ovaf="$OPENVAF"
  elif command -v openvaf-r >/dev/null 2>&1; then ovaf="$(command -v openvaf-r)"
  elif command -v openvaf >/dev/null 2>&1; then ovaf="$(command -v openvaf)"
  elif [ -x "$HOME/.local/eda/openvaf/bin/openvaf-r" ]; then ovaf="$HOME/.local/eda/openvaf/bin/openvaf-r"
  else
    local cand
    for cand in "$HOME"/.local/eda/openvaf/*/bin/openvaf-r "$HOME"/.local/eda/openvaf/*/bin/openvaf; do
      if [ -x "$cand" ]; then ovaf="$cand"; break; fi
    done
  fi
  if [ -n "$ovaf" ] && [ -d "$PDK5L/libs.tech/verilog-a" ]; then
    mkdir -p "$build_dir"
    local ovaf_ld="${LD_LIBRARY_PATH:-}"
    [ -d "$HOME/.mamba/envs/ams/lib" ] && ovaf_ld="$HOME/.mamba/envs/ams/lib${ovaf_ld:+:$ovaf_ld}"
    echo "[OSDI] Compiling missing .osdi models into $build_dir with $ovaf..."
    for va in psp103/psp103.va r3_cmc/r3_cmc.va cap_cmomi/cap_cmomi.va; do
      local src="$PDK5L/libs.tech/verilog-a/$va"
      local base="$(basename "$va" .va)"
      [ -f "$build_dir/${base}.osdi" ] || LD_LIBRARY_PATH="$ovaf_ld" "$ovaf" -D__NGSPICE__ -o "$build_dir/${base}.osdi" "$src"
    done
    export OSDI_DIR="$build_dir"
    return 0
  fi
  echo "ERROR: Missing {psp103,r3_cmc,cap_cmomi}.osdi. Set OSDI_DIR or compile via $PDK5L/libs.tech/verilog-a/openvaf-compile-va.sh" >&2
  exit 1
}

run_quick() {
  echo "=== [QUICK 1/5] Environment & PDK Check ==="
  check_env

  echo "=== [QUICK 2/5] Doc <-> RTL <-> Layout Consistency & Mutation Gate ==="
  local tmp_cons
  tmp_cons="$(mktemp "${TMPDIR:-/tmp}/tt27a_cons_XXXXXX.json")"
  "$PYTHON_AMS" sim/verify_doc_rtl_cdl_consistency.py --run-mutation-tests --out-json "$tmp_cons"
  rm -f "$tmp_cons"

  echo "=== [QUICK 3/5] Verilator RTL Lint ==="
  run_eda verilator --lint-only -Wall \
    -Wno-DECLFILENAME -Wno-UNUSEDSIGNAL -Wno-PINCONNECTEMPTY -Wno-SYNCASYNCNET \
    --top-module tt_um_tt27a_fast_adc_dig \
    pnr/dig_backend/RM_IHPSG13_1P_256x16_c2_bm_bist_bb.v rtl/tt_um_tt27a_fast_adc_dig.v

  echo "=== [QUICK 4/5] Live Host-SPI Co-Simulation Self-Test ==="
  local tmp_co
  tmp_co="$(mktemp "${TMPDIR:-/tmp}/tt27a_cosim_XXXXXX.json")"
  "$PYTHON_AMS" scripts/tt27a_adc_bringup.py --self-test --out-json "$tmp_co" | tail -n 6
  rm -f "$tmp_co"

  echo "=== [QUICK 5/5] Script Syntax & Primary JSON Integrity Check ==="
  bash -n scripts/reproduce_all.sh
  "$PYTHON_AMS" - "$ROOT_DIR" <<'PYEOF'
import ast, json, math, sys
from pathlib import Path

root = Path(sys.argv[1])
def finite(x):
    if isinstance(x, float): return not (math.isnan(x) or math.isinf(x))
    if isinstance(x, dict): return all(finite(v) for v in x.values())
    if isinstance(x, list): return all(finite(v) for v in x)
    return True

jsons = sorted((root / "sim/results").glob("*.json")) + sorted((root / "eval_pcb/tt27a_eval_carrier").glob("*.json")) + [
    root / "layout/sar_slice_build_summary.json",
    root / "layout/analog_support_build_summary.json",
    root / "layout/tt27a_top_summary.json",
    root / "layout/tt27a_top_connectivity.json",
]
for jp in jsons:
    assert jp.is_file(), f"Missing JSON: {jp}"
    assert finite(json.loads(jp.read_text())), f"NaN/Inf in {jp}"

pys = [p for p in root.rglob("*.py") if "runs" not in p.parts and "__pycache__" not in p.parts]
for py in pys:
    ast.parse(py.read_text(), filename=str(py.relative_to(root)))

print(f"[QUICK] Verified {len(jsons)} JSONs (0 NaN/Inf) and {len(pys)} Python scripts.")
PYEOF
  echo "=== [QUICK] ALL PORTABILITY SMOKE CHECKS PASSED ==="
}

run_spice() {
  check_env
  ensure_osdi
  "$PYTHON_AMS" sim/m1_char_blocks.py
  "$PYTHON_AMS" sim/m1_verify_sar_slice.py
  "$PYTHON_AMS" sim/m3_verify_ti_and_edge.py
  "$PYTHON_AMS" sim/m3b_verify_vref_damp_and_idle.py
}

run_pnr() {
  check_env
  local ov_dir
  ov_dir="$(mktemp -d "${TMPDIR:-/tmp}/tt27a_pdk_ov_XXXXXX")"
  _CLEANUP_DIRS+=("$ov_dir")
  build_temp_pdk_overlay "$ov_dir"
  local skip_steps=(-S Odb.CheckDesignAntennaProperties -S Magic.SpiceExtraction -S Checker.IllegalOverlap)
  run_eda librelane --manual-pdk --pdk ihp-sg13cmos5l --pdk-root "$ov_dir" \
    "${skip_steps[@]}" \
    --run-tag "${SAR_LOGIC_RUN_TAG:-v6_rev4}" --overwrite pnr/sar_logic_slice/config.json
  run_eda librelane --manual-pdk --pdk ihp-sg13cmos5l --pdk-root "$ov_dir" \
    "${skip_steps[@]}" \
    --run-tag "${SUP_DIG_RUN_TAG:-v4_rev4}" --overwrite pnr/analog_support_dig/config.json
  run_eda librelane --manual-pdk --pdk ihp-sg13cmos5l --pdk-root "$ov_dir" \
    "${skip_steps[@]}" \
    --run-tag "${DIG_RUN_TAG:-v15_rev4}" --overwrite pnr/dig_backend/config.json
}

run_rtl() {
  check_env
  "$PYTHON_AMS" sim/run_rtl_and_gls_signoff.py
  "$PYTHON_AMS" scripts/tt27a_adc_bringup.py --self-test
}

run_layout() {
  check_env
  local rpt_dir
  rpt_dir="$(mktemp -d "${TMPDIR:-/tmp}/tt27a_layout_rpt_XXXXXX")"
  _CLEANUP_DIRS+=("$rpt_dir")
  run_eda klayout -zz -r layout/build_sar_slice_hybrid.py
  run_eda klayout -zz -r layout/build_analog_support_hybrid.py
  run_eda klayout -zz -r layout/build_tt27a_top.py
  run_eda klayout -zz -r layout/verify_tt27a_top_connectivity.py

  # Strict flat KLayout LVS on both custom analog macros (explicitly assert Match string; KLayout exits 0 on mismatch!)
  local lvs_deck="$PDK5L/libs.tech/klayout/tech/lvs/sg13cmos5l.lvs"
  run_eda klayout -zz -b -r "$lvs_deck" \
    -rd input="$ROOT_DIR/layout/sar_async_slice_1v2.gds" -rd topcell=sar_async_slice_1v2 \
    -rd schematic="$ROOT_DIR/layout/sar_async_slice_1v2_hybrid.cdl" \
    -rd report="$rpt_dir/sar_slice_lvs.lvsdb" \
    -rd target_netlist="$rpt_dir/sar_slice_ext.cir" \
    -rd top_lvl_pins=true 2>&1 | tee "$rpt_dir/sar_lvs.log" | tail -n 5
  grep -q "Congratulations! Netlists match\." "$rpt_dir/sar_lvs.log" || { echo "ERROR: sar_async_slice_1v2 LVS FAILED!" >&2; exit 1; }

  run_eda klayout -zz -b -r "$lvs_deck" \
    -rd input="$ROOT_DIR/layout/tt27a_analog_support.gds" -rd topcell=tt27a_analog_support \
    -rd schematic="$ROOT_DIR/layout/tt27a_analog_support_hybrid.cdl" \
    -rd report="$rpt_dir/analog_support_lvs.lvsdb" \
    -rd target_netlist="$rpt_dir/analog_support_ext.cir" \
    -rd top_lvl_pins=true 2>&1 | tee "$rpt_dir/sup_lvs.log" | tail -n 5
  grep -q "Congratulations! Netlists match\." "$rpt_dir/sup_lvs.log" || { echo "ERROR: tt27a_analog_support LVS FAILED!" >&2; exit 1; }

  # Official TT27a precheck_pin_check (requires gdstk; uses PYTHON_EM if available, else PYTHON_AMS)
  local py_em="${PYTHON_EM:-$HOME/.mamba/envs/em/bin/python}"
  [ -x "$py_em" ] || py_em="$PYTHON_AMS"
  "$py_em" - "$ROOT_DIR" <<'PYEOF'
import sys
from pathlib import Path
root = Path(sys.argv[1])
sys.path.insert(0, str(root / "pnr/tt_templates"))
from precheck_pin_check import pin_check
pin_check(
    gds=str(root / "layout/tt_um_tt27a_fast_adc.gds"),
    lef=str(root / "layout/tt_um_tt27a_fast_adc.lef"),
    template_def=str(root / "pnr/tt_templates/ihp_tt_block_4x2_pgvdd.def"),
    toplevel="tt_um_tt27a_fast_adc",
    uses_vapwr=False,
    tech="ihp-sg13cmos5l",
)
print("[PRECHECK] pin_check PASSED (0 LEF errors, 0 GDS errors)")
PYEOF

  local drc_rep="$rpt_dir/tt27a_top_drc.lyrdb"
  local ant_rep="$rpt_dir/tt27a_top_ant.lyrdb"
  run_eda klayout -zz -b -r "$PDK5L/libs.tech/klayout/tech/drc/rule_decks/sg13cmos5l_maximal.drc" \
    -rd input="$ROOT_DIR/layout/tt_um_tt27a_fast_adc.gds" -rd topcell=tt_um_tt27a_fast_adc \
    -rd report="$drc_rep" -rd fillerRules=false
  run_eda klayout -zz -b -r "$PDK5L/libs.tech/klayout/tech/drc/rule_decks/antenna.drc" \
    -rd input="$ROOT_DIR/layout/tt_um_tt27a_fast_adc.gds" -rd topcell=tt_um_tt27a_fast_adc \
    -rd report="$ant_rep"

  # Explicitly parse KLayout .lyrdb XML reports and fail loudly on any violation (>0 items)
  "$PYTHON_AMS" - "$drc_rep" "$ant_rep" <<'PYEOF'
import sys, xml.etree.ElementTree as ET
for label, p in [("maximal DRC", sys.argv[1]), ("antenna DRC", sys.argv[2])]:
    root = ET.parse(p).getroot()
    items = root.findall(".//item")
    print(f"[DRC] {label}: {len(items)} violations ({p})")
    if items:
        sys.exit(f"ERROR: {label} reported {len(items)} violations!")
PYEOF

  "$PYTHON_AMS" - "$ROOT_DIR" <<'PYEOF'
import json, sys
from pathlib import Path
root = Path(sys.argv[1])
sys.path.insert(0, str(root / "sim"))
from sg13cmos5l_pex import extract_cmos5l_pex
pex_dir = root / "layout/pex"
pex_dir.mkdir(parents=True, exist_ok=True)
for tag, rs, cs in [("nominal", 1.0, 1.0), ("slow_hot", 1.58, 1.20), ("fast_cold", 0.64, 0.80)]:
    meta = extract_cmos5l_pex(
        gds_path=root / "layout/sar_async_slice_1v2.gds", top_cell="sar_async_slice_1v2",
        out_spice=pex_dir / f"sar_async_slice_1v2_rc_{tag}.spice",
        mode="rc", r_scale=rs, c_scale=cs, new_top_name=f"sar_slice_rc_{tag}",
    )
    (pex_dir / f"sar_async_slice_1v2_rc_{tag}_meta.json").write_text(json.dumps(meta, indent=2) + "\n")
sup_meta = extract_cmos5l_pex(
    gds_path=root / "layout/tt27a_analog_support.gds", top_cell="tt27a_analog_support",
    out_spice=pex_dir / "tt27a_analog_support_rc_nominal.spice",
    mode="rc", r_scale=1.0, c_scale=1.0, new_top_name="tt27a_analog_support_rc",
)
(pex_dir / "tt27a_analog_support_rc_meta.json").write_text(json.dumps(sup_meta, indent=2) + "\n")
PYEOF
}

run_rcpex() {
  check_env
  ensure_osdi
  "$PYTHON_AMS" sim/m2_rev2_signoff.py
  "$PYTHON_AMS" sim/m2_rcpex_highfin_sweep.py
  "$PYTHON_AMS" sim/m3_ets_rcpex_32code.py
  "$PYTHON_AMS" sim/m3_verify_analog_support_rcpex.py
  "$PYTHON_AMS" sim/m3_verify_4x_rcpex_bank.py
}

check_pcb_env() {
  # PCB generation, DRC, ngspice PCB-SIM, and 132-item checklist audit require ONLY Python + ngspice (zero IC PDK dependency!).
  command -v "$PYTHON_AMS" >/dev/null 2>&1 || { echo "ERROR: Python not found ($PYTHON_AMS)" >&2; exit 1; }
  command -v "$NGSPICE"    >/dev/null 2>&1 || { echo "ERROR: ngspice not found ($NGSPICE)" >&2; exit 1; }
}

run_pcb() {
  check_pcb_env
  NGSPICE_BIN="$NGSPICE" "$PYTHON_AMS" eval_pcb/gen_tt27a_eval_kicad.py
  "$PYTHON_AMS" eval_pcb/gen_tt27a_eval_pcb.py
  NGSPICE_BIN="$NGSPICE" "$PYTHON_AMS" eval_pcb/verify_tt27a_pcb_sim.py
  "$PYTHON_AMS" eval_pcb/audit_azonenberg_checklist.py
}

run_figures() {
  check_env
  export FIG_OUT_DIR="${FIG_OUT_DIR:-$ROOT_DIR/docs/img}"
  mkdir -p "$FIG_OUT_DIR"
  "$PYTHON_AMS" sim/generate_report_figures.py
  "$PYTHON_AMS" eval_pcb/generate_pcb_fig.py --out "$FIG_OUT_DIR/fig8_tt27a_eval_pcb_sim_layout.png"
  run_eda klayout -zz -r layout/render_layouts.py
}

if [ "$DO_SPICE"   -eq 1 ]; then run_spice; fi
if [ "$DO_PNR"     -eq 1 ]; then run_pnr; fi
if [ "$DO_LAYOUT"  -eq 1 ]; then run_layout; fi
if [ "$DO_RCPEX"   -eq 1 ]; then run_rcpex; fi
if [ "$DO_RTL"     -eq 1 ]; then run_rtl; fi
if [ "$DO_PCB"     -eq 1 ]; then run_pcb; fi
if [ "$DO_FIGURES" -eq 1 ]; then run_figures; fi
if [ "$DO_QUICK"   -eq 1 ]; then run_quick; fi
