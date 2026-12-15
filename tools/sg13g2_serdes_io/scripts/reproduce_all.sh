#!/usr/bin/env bash
# Portable end-to-end reproduction driver for SiGeLink-Ultra (IHP SG13G2 4-Site OpenMPW Combo Die).
# Zero hardcoded user home directories or conversation UUIDs.
#
# Usage:
#   ./scripts/reproduce_all.sh --quick        # Fast portability, consistency, 132-item PCB checklist, SPICE device & RTL lint smoke
#   ./scripts/reproduce_all.sh --combo        # 4-Site 2.0x2.0 mm OpenMPW Combo Die (Site 3 PnR/analog/RC-PEX, Site 4, combo top, adapter & fig7)
#   ./scripts/reproduce_all.sh --pcb          # Eval Carrier + Combo Mezzanine KiCad 8 ERC/PCB DRC, PCB-SIM-1..4 (ngspice+openEMS), 132-item checklist, bringup CLI & fig8/fig9
#   ./scripts/reproduce_all.sh --figures      # Regenerate overview/layout PNGs (fig1-9 + 3x3 Combo layer audit; skips unbuilt GDS/.kicad_pcb panels gracefully)
#   ./scripts/reproduce_all.sh --figures-fast # Fast (<10 s) JSON-only PNG regeneration on a text-only clone (fig1, fig2, fig6; fig8/fig9 if .kicad_pcb present)
#   ./scripts/reproduce_all.sh --spice        # All ngspice-47 analog/RF, FFE, SI polish, ESD, canary & MC/PDA JSONs
#   ./scripts/reproduce_all.sh --em           # 3D openEMS FDTD single-structure & coil-coupling extraction
#   ./scripts/reproduce_all.sh --rtl          # Verilator RTL + LibreLane OpenSTA audit + 3-corner post-PnR GLS
#   ./scripts/reproduce_all.sh --pnr          # Full LibreLane 3.0.17 PnR flows for Flagship v3.1, Opt A, Opt B & Site 3
#   ./scripts/reproduce_all.sh --layout       # Pad-rings, analog_core, TT strips/tops, MPW top + CDL/PEX/AMS & hardened corner proofs
#   ./scripts/reproduce_all.sh --si           # 12-category, 7-figure SI & JSSC characterization suite (fig_si_1..7)
#   ./scripts/reproduce_all.sh --all          # Run every stage end-to-end (regenerates 100% of excluded GDS, >100 KiB CDL & PNG binaries)
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
cd "$ROOT_DIR"

# ---------------------------------------------------------------------------
# Portable Tool & Environment Auto-Detection (override via env vars)
# ---------------------------------------------------------------------------
export PDK_ROOT="${PDK_ROOT:-$HOME/.local/eda/pdks}"
if [ -d "$PDK_ROOT/ihp-sg13g2/libs.tech" ]; then
  PDK_SG13G2="$PDK_ROOT/ihp-sg13g2"
elif [ -d "$PDK_ROOT/libs.tech" ]; then
  PDK_SG13G2="$PDK_ROOT"
else
  PDK_SG13G2="$PDK_ROOT/ihp-sg13g2"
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
export NGSPICE_BIN="$NGSPICE"

if [ -z "${EDA_SHELL+x}" ]; then
  if [ -x "$HOME/.local/eda/librelane-devshell-x86_64.AppImage" ]; then
    EDA_SHELL="$HOME/.local/eda/librelane-devshell-x86_64.AppImage"
  else
    EDA_SHELL=""
  fi
fi
export EDA_SHELL
export EDA_DEVSHELL="${EDA_DEVSHELL:-$EDA_SHELL}"
export EDA_WRAPPER="${EDA_WRAPPER:-$EDA_SHELL}"
export LIBRELANE_APPIMAGE="${LIBRELANE_APPIMAGE:-$EDA_SHELL}"
export LIBRELANE_DEVSHELL="${LIBRELANE_DEVSHELL:-$EDA_SHELL}"

if [ -z "${PYTHON_AMS:-}" ]; then
  if [ -x "$HOME/.mamba/envs/ams/bin/python" ]; then
    PYTHON_AMS="$HOME/.mamba/envs/ams/bin/python"
  else
    PYTHON_AMS="$(command -v python3)"
  fi
fi
export PYTHON_AMS

if [ -z "${PYTHON_EM:-}" ]; then
  if [ -x "$HOME/.mamba/envs/em/bin/python" ]; then
    PYTHON_EM="$HOME/.mamba/envs/em/bin/python"
  else
    PYTHON_EM="$PYTHON_AMS"
  fi
fi
export PYTHON_EM

export QT_QPA_PLATFORM="${QT_QPA_PLATFORM:-offscreen}"
export KLAYOUT_PATH="${KLAYOUT_PATH:-$PDK_SG13G2/libs.tech/klayout}"
export OMP_NUM_THREADS="${OMP_NUM_THREADS:-1}"
export OPENBLAS_NUM_THREADS="${OPENBLAS_NUM_THREADS:-1}"

run_eda() {
  if [ -n "$EDA_SHELL" ] && [ -x "$EDA_SHELL" ]; then
    "$EDA_SHELL" "$@"
  else
    "$@"
  fi
}

usage() {
  cat <<'EOF'
Usage: ./scripts/reproduce_all.sh [OPTIONS]

Options (may be combined):
  --quick        Fast sanity check: tool/PDK check, doc<->RTL<->CDL consistency,
                 132-item azonenberg/pcb-checklist (8/8 mutations), Python/Bash syntax,
                 JSON NaN/Inf check, ngspice device smoke, and Verilator RTL lint (~10 s).
  --combo        Rebuild & sign off the 4-Site 2.0x2.0 mm IHP OpenMPW Combo Die:
                 Site 3 PnR + analog + real RC-PEX, Site 4 coupons, filled 2x2 mm
                 combo top (DRC/Density/Fill/LVS/3-site AMS), KiCad 8 adapter & fig7.
  --pcb          Regenerate KiCad 8 Carrier + Combo schematics & full .kicad_pcb layouts,
                 run PCB-SIM-1/2 (23/23 ngspice), PCB-SIM-3 (12/12 3D openEMS 2-40 GHz),
                 live 3-site sigelink_bringup.py RTL co-sim (1,010 xfers), 132-item
                 azonenberg/pcb-checklist (8/8 mutations), and fig8 + fig9.
  --figures      Regenerate fig1..fig9 + 3x3 Combo Die layer audit PNGs (automatically
                 skips GDS/.kicad_pcb panels if binaries have not been built yet).
  --figures-fast Fast (<10 s) text-only-clone regeneration of JSON-backed PNGs
                 (fig1, fig2, fig6; plus fig8/fig9 when .kicad_pcb files are built).
  --spice        Regenerate all ngspice-47 analog/RF signoff JSONs (post_em, MC/PDA,
                 TX FFE, Rev 6.3 SI polish, ESD/div16, Rev 4 canary, Opt B 1.2V, Rev 3).
  --em           Regenerate 3D openEMS FDTD EM models & coil-to-coil coupling JSONs.
  --rtl          Run Verilator RTL signoff, LibreLane OpenSTA audit, and 3-corner GLS.
  --pnr          Re-run LibreLane 3.0.17 PnR for Flagship v3.1, Opt A, Opt B & Site 3.
  --layout       Rebuild & sign off GSSG/C4 pad-rings, analog_core, TT analog strips,
                 TT & MPW top assemblies, as-built CDL + real BiCMOS RC-PEX + AMS, and
                 hardened Option A/B extreme-corner proofs.
  --si           Run 12-category, 7-figure SI & JSSC characterization suite (fig_si_1..7).
  --all          Run --spice, --em, --pnr, --rtl, --layout, --combo, --pcb, --si,
                 --figures, and --quick (regenerates 100% of excluded binaries).
  -h, --help Show this help text.

Environment overrides:
  PDK_ROOT, NGSPICE, EDA_SHELL, PYTHON_AMS, PYTHON_EM
EOF
}

DO_QUICK=0
DO_COMBO=0
DO_PCB=0
DO_FIGURES=0
DO_FIGURES_FAST=0
DO_SPICE=0
DO_EM=0
DO_RTL=0
DO_PNR=0
DO_LAYOUT=0
DO_SI=0

if [ $# -eq 0 ]; then
  usage
  exit 1
fi

while [ $# -gt 0 ]; do
  case "$1" in
    --quick)        DO_QUICK=1 ;;
    --combo)        DO_COMBO=1 ;;
    --pcb)          DO_PCB=1 ;;
    --figures)      DO_FIGURES=1 ;;
    --figures-fast) DO_FIGURES_FAST=1 ;;
    --spice)        DO_SPICE=1 ;;
    --em)           DO_EM=1 ;;
    --rtl)          DO_RTL=1 ;;
    --pnr)          DO_PNR=1 ;;
    --layout)       DO_LAYOUT=1 ;;
    --si)           DO_SI=1 ;;
    --all)
      DO_SPICE=1
      DO_EM=1
      DO_PNR=1
      DO_RTL=1
      DO_LAYOUT=1
      DO_COMBO=1
      DO_PCB=1
      DO_SI=1
      DO_FIGURES=1
      DO_QUICK=1
      ;;
    -h|--help)
      usage
      exit 0
      ;;
    *)
      echo "ERROR: Unknown option: $1" >&2
      usage >&2
      exit 2
      ;;
  esac
  shift
done

check_pdk_and_tools() {
  echo "[ENV] ROOT_DIR   = $ROOT_DIR"
  echo "[ENV] PDK_SG13G2 = $PDK_SG13G2"
  echo "[ENV] NGSPICE    = $NGSPICE"
  echo "[ENV] EDA_SHELL  = ${EDA_SHELL:-<PATH>}"
  echo "[ENV] PYTHON_AMS = $PYTHON_AMS"
  echo "[ENV] PYTHON_EM  = $PYTHON_EM"
  [ -f "$PDK_SG13G2/libs.tech/ngspice/osdi/psp103.osdi" ] || {
    echo "ERROR: IHP SG13G2 OSDI models not found under PDK_ROOT=$PDK_ROOT" >&2
    exit 1
  }
  [ -x "$NGSPICE" ] || command -v "$NGSPICE" >/dev/null 2>&1 || {
    echo "ERROR: ngspice not found (set NGSPICE)" >&2
    exit 1
  }
}

run_quick() {
  echo "=== [QUICK 1/6] Environment & PDK Check ==="
  check_pdk_and_tools

  echo "=== [QUICK 2/6] Doc <-> RTL <-> CDL <-> Eval-PCB Consistency & Mutation Gate ==="
  "$PYTHON_AMS" sim/verify_doc_rtl_cdl_consistency.py --run-mutation-tests

  echo "=== [QUICK 3/6] 132-Item azonenberg/pcb-checklist Audit & 8/8 Mutation Gate ==="
  "$PYTHON_AMS" eval_pcb/verify_azonenberg_checklist.py --no-write --run-mutation-tests

  echo "=== [QUICK 4/6] Live ngspice-47 IHP SG13G2 Foundry Device Smoke ==="
  "$PYTHON_AMS" sim/char_devices.py | tail -n 18

  echo "=== [QUICK 5/6] Verilator RTL Lint (Flagship v3.1, Option A, Option B, Site 3 Unchained) ==="
  run_eda verilator --lint-only \
    -Wno-DECLFILENAME -Wno-WIDTHEXPAND -Wno-WIDTHTRUNC \
    -Wno-UNUSEDSIGNAL -Wno-UNUSEDPARAM -Wno-PINCONNECTEMPTY \
    -Wno-SYNCASYNCNET -Wno-BLKSEQ -Wno-MULTIDRIVEN \
    --top-module sg13g2_serdes_digital_v3_1 \
    rtl/sg13g2_fracn_mash_pll.v rtl/sg13g2_prbs128_gf2.v rtl/sg13g2_serdes_digital_v3_1.v
  run_eda verilator --lint-only \
    -Wno-DECLFILENAME -Wno-WIDTHEXPAND -Wno-WIDTHTRUNC \
    -Wno-UNUSEDSIGNAL -Wno-UNUSEDPARAM -Wno-PINCONNECTEMPTY \
    -Wno-SYNCASYNCNET -Wno-BLKSEQ \
    rtl/tt_um_sigelink_canary_2x2_compact.v
  run_eda verilator --lint-only \
    -Wno-DECLFILENAME -Wno-WIDTHEXPAND -Wno-WIDTHTRUNC \
    -Wno-UNUSEDSIGNAL -Wno-UNUSEDPARAM -Wno-PINCONNECTEMPTY \
    -Wno-SYNCASYNCNET -Wno-BLKSEQ \
    rtl/tt_um_sigelink_2x2_canary.v
  run_eda verilator --lint-only -Wall \
    rtl/tt_um_sigelink_unchained_dig.v

  echo "=== [QUICK 6/6] Active Script Syntax & Primary JSON Integrity Check ==="
  bash -n scripts/reproduce_all.sh
  bash -n layout/run_rev4_signoff.sh
  "$PYTHON_AMS" - "$ROOT_DIR" <<'PYEOF'
import ast, json, math, sys
from pathlib import Path

root = Path(sys.argv[1])
primary_jsons = [
    "layout/openmpw_combo/openmpw_combo_signoff.json",
    "layout/openmpw_combo/combo_site3_signoff.json",
    "layout/openmpw_combo/site4_coupons_signoff.json",
    "sim/results/site3_unchained_signoff.json",
    "eval_pcb/sigelink_eval_carrier/carrier_pcb_drc_report.json",
    "eval_pcb/sigelink_combo_adapter/combo_adapter_erc_report.json",
    "eval_pcb/sigelink_combo_adapter/combo_pcb_drc_report.json",
    "sim/results/eval_pcb_sim_power_pdn.json",
    "sim/results/eval_pcb_openems_launch.json",
    "sim/results/azonenberg_pcb_checklist_signoff.json",
    "sim/results/post_em_signoff.json",
    "sim/results/tx_ffe_dac_signoff.json",
    "sim/results/rev63_si_polish.json",
    "sim/results/rev53_esd_div16_closure.json",
    "sim/results/rev4_canary_fixes.json",
    "sim/results/optb_1v2_pvt.json",
    "sim/results/rev3_physical_realism.json",
    "sim/results/statistical_pda_mc.json",
    "sim/results/openems_3d_em_signoff.json",
    "sim/results/openems_coil_coupling.json",
    "sim/results/rtl_gls_pnr_signoff.json",
    "sim/results/si_characterization_summary.json",
    "sim/results/tt_asbuilt_cdl_pex_ams_signoff.json",
    "sim/results/optb_hardened_corners.json",
    "sim/results/opta_asbuilt_ldo_and_corners.json",
    "sim/results/eval_pcb_and_bringup_signoff.json",
    "sim/results/mpw_asbuilt_cdl_pex_ams_signoff.json",
    "sim/results/doc_rtl_cdl_consistency.json",
    "layout/tt_canary_analog/tt_canary_analog_signoff.json",
    "layout/top_assemblies/tt_top_assemblies_signoff.json",
    "layout/analog_core/analog_core_signoff.json",
    "layout/top_assemblies/mpw_top_signoff.json",
]
reference_jsons = [
    "sim/results/tt2x2_process_canaries.json",
    "eval_pcb/sigelink_eval_carrier/pcb_stackup_and_drc.json",
    "eval_pcb/sigelink_eval_carrier/kicad_erc_report.json",
    "eval_pcb/sigelink_combo_adapter/combo_adapter_stackup.json",
]

def check_finite(obj):
    if isinstance(obj, float) and (math.isnan(obj) or math.isinf(obj)):
        return False
    if isinstance(obj, dict):
        return all(check_finite(v) for v in obj.values())
    if isinstance(obj, list):
        return all(check_finite(v) for v in obj)
    return True

for rel in primary_jsons + reference_jsons:
    p = root / rel
    assert p.is_file(), f"Missing staged JSON: {rel}"
    data = json.loads(p.read_text())
    assert check_finite(data), f"NaN/Inf in {rel}"

py_mods = [
    "scripts/verify_reproducibility.py",
    "scripts/sigelink_bringup.py",
    "eval_pcb/pcb_dock_spec.py",
    "eval_pcb/eval_carrier_bom_spec.py",
    "eval_pcb/gen_eval_kicad.py",
    "eval_pcb/eval_carrier_pcb_drc.py",
    "eval_pcb/gen_eval_pcb_layout.py",
    "eval_pcb/gen_eval_bringup_signoff.py",
    "eval_pcb/gen_combo_adapter_kicad.py",
    "eval_pcb/combo_pcb_drc.py",
    "eval_pcb/gen_combo_pcb_layout.py",
    "eval_pcb/azonenberg_pcb_parser.py",
    "eval_pcb/verify_azonenberg_checklist.py",
    "eval_pcb/sim/verify_pcb_power_afe_pdn.py",
    "eval_pcb/sim/pcb_checklist_spice.py",
    "eval_pcb/sim/run_openems_pcb_launch.py",
    "eval_pcb/sim/generate_pcb_fig8.py",
    "eval_pcb/sim/generate_carrier_pcb_fig9.py",
    "sim/verify_post_em_signoff.py",
    "sim/verify_tx_ffe_dac_signoff.py",
    "sim/verify_rev63_si_polish.py",
    "sim/verify_esd_and_div16.py",
    "sim/verify_rev4_canary_fixes.py",
    "sim/verify_optb_1v2_pvt.py",
    "sim/verify_rev3_physical_realism.py",
    "sim/run_openems_3d_em.py",
    "sim/run_openems_crosstalk.py",
    "sim/run_rtl_and_gls_signoff.py",
    "sim/verify_tt_asbuilt_cdl_and_pex.py",
    "sim/verify_optb_hardened_corners.py",
    "sim/verify_opta_asbuilt_ldo_and_corners.py",
    "sim/verify_mpw_asbuilt_cdl_and_pex.py",
    "sim/verify_site3_unchained_rcpex.py",
    "sim/sg13g2_bicmos_pex.py",
    "sim/generate_rev64_figures.py",
    "sim/generate_combo_figure.py",
    "sim/render_combo_die_layers.py",
    "sim/verify_doc_rtl_cdl_consistency.py",
    "layout/build_rev4_padring_suite.py",
    "layout/analog_core/build_analog_core_gds.py",
    "layout/tt_canary_analog/build_tt_canary_analog_strips.py",
    "layout/top_assemblies/build_tt_top_assemblies.py",
    "layout/top_assemblies/build_mpw_top_assembly.py",
    "layout/openmpw_combo/site3_unchained_analog.py",
    "layout/openmpw_combo/site4_cal_coupons.py",
    "layout/openmpw_combo/combo_router_utils.py",
    "layout/openmpw_combo/build_openmpw_combo_2x2mm.py",
]
for rel in py_mods:
    ast.parse((root / rel).read_text(), filename=rel)

print(f"[QUICK] Verified {len(primary_jsons)} primary + {len(reference_jsons)} reference JSONs (0 NaN/Inf) and {len(py_mods)} active Python modules.")
PYEOF
  echo "=== [QUICK] ALL PORTABILITY SMOKE CHECKS PASSED ==="
}

run_spice() {
  check_pdk_and_tools
  echo "=== [SPICE] Running Rev 6.3 ngspice-47 Signoff Suite ==="
  "$PYTHON_AMS" sim/verify_post_em_signoff.py
  "$PYTHON_AMS" sim/verify_post_em_signoff.py --mc-pda
  "$PYTHON_AMS" sim/verify_tx_ffe_dac_signoff.py
  "$PYTHON_AMS" sim/verify_rev63_si_polish.py
  "$PYTHON_AMS" sim/verify_esd_and_div16.py
  "$PYTHON_AMS" sim/verify_rev4_canary_fixes.py
  "$PYTHON_AMS" sim/verify_optb_1v2_pvt.py
  "$PYTHON_AMS" sim/verify_rev3_physical_realism.py
}

run_em() {
  check_pdk_and_tools
  echo "=== [EM] Running 3D openEMS FDTD Extraction & Coil Coupling ==="
  "$PYTHON_EM" sim/gen_em_gds.py
  "$PYTHON_EM" sim/run_openems_3d_em.py
  "$PYTHON_EM" sim/run_openems_crosstalk.py
}

run_pnr() {
  check_pdk_and_tools
  echo "=== [PNR] Running LibreLane 3.0.17 Digital Signoff Flows ==="
  run_eda librelane --manual-pdk --pdk ihp-sg13g2 --pdk-root "$PDK_ROOT" \
    --run-tag wave1_v31_128b_signoff --overwrite pnr/dig_v3_1_signoff/config.json
  run_eda librelane --manual-pdk --pdk ihp-sg13g2 --pdk-root "$PDK_ROOT" \
    --run-tag wave1_optA_signoff --overwrite pnr/tt_2x2_compact_dig/config.json
  run_eda librelane --manual-pdk --pdk ihp-sg13g2 --pdk-root "$PDK_ROOT" \
    --run-tag wave1_optB_signoff --overwrite pnr/tt_2x2_canary_dig/config.json
  run_eda librelane --manual-pdk --pdk ihp-sg13g2 --pdk-root "$PDK_ROOT" \
    --run-tag site3_signoff --overwrite pnr/combo_site3_dig/config.json
}

run_combo() {
  check_pdk_and_tools
  echo "=== [COMBO 1/7] Site 3 Unchained (0x22C8) Strict-OCV LibreLane PnR ==="
  run_eda librelane --manual-pdk --pdk ihp-sg13g2 --pdk-root "$PDK_ROOT" \
    --run-tag site3_signoff --overwrite pnr/combo_site3_dig/config.json

  echo "=== [COMBO 2/7] Site 3 Unchained Analog Macro (0 DRC, Flat no_simplify LVS) ==="
  run_eda klayout -zz -r layout/openmpw_combo/site3_unchained_analog.py

  echo "=== [COMBO 3/7] Site 4 Calibration & ESD Coupons (7/7 DRC=0, Strict LVS) ==="
  run_eda klayout -zz -r layout/openmpw_combo/site4_cal_coupons.py

  echo "=== [COMBO 4/7] 4-Site 2.0x2.0 mm OpenMPW Combo Die Assembly & Signoff ==="
  "$PYTHON_AMS" layout/openmpw_combo/build_openmpw_combo_2x2mm.py

  echo "=== [COMBO 5/7] Site 3 Full Real BiCMOS RC-PEX, Slew, DCC & SOA Signoff ==="
  "$PYTHON_AMS" sim/verify_site3_unchained_rcpex.py

  echo "=== [COMBO 6/7] 4-Site Combo Die KiCad 8 COB/RF Adapter + 6/6 ERC Mutations ==="
  "$PYTHON_AMS" eval_pcb/gen_combo_adapter_kicad.py eval_pcb/sigelink_combo_adapter

  echo "=== [COMBO 7/7] Figure 7 (Real KLayout Combo Die GDS + Site 3 RC-PEX) ==="
  "$PYTHON_AMS" sim/generate_combo_figure.py
}

run_rtl() {
  check_pdk_and_tools
  echo "=== [RTL/GLS] Running Verilator RTL + Post-PnR OpenSTA + 3-Corner GLS ==="
  "$PYTHON_AMS" sim/run_rtl_and_gls_signoff.py
}

run_layout() {
  check_pdk_and_tools
  echo "=== [LAYOUT 1/6] Pure Passive Bridged-T 100 um GSSG Pad-Ring ==="
  bash layout/run_rev4_signoff.sh

  echo "=== [LAYOUT 2/6] Compact Active Analog Core + 130 um C4 Pad-Ring ==="
  "$PYTHON_AMS" layout/analog_core/build_analog_core_gds.py

  echo "=== [LAYOUT 3/6] Tiny Tapeout TM2-Free Analog Strips (Opt A & Opt B) ==="
  run_eda klayout -zz -r layout/tt_canary_analog/build_tt_canary_analog_strips.py

  echo "=== [LAYOUT 4/6] Official-Template TT Top Assemblies (Opt A & Opt B) ==="
  run_eda klayout -zz -r layout/top_assemblies/build_tt_top_assemblies.py

  echo "=== [LAYOUT 5/6] Compact Orthogonal MPW Top Assembly & Filled Signoff ==="
  "$PYTHON_AMS" layout/top_assemblies/build_mpw_top_assembly.py

  echo "=== [LAYOUT 6/6] Live As-Built CDL + Real BiCMOS RC-PEX + Hardened Corners + AMS ==="
  "$PYTHON_AMS" sim/verify_tt_asbuilt_cdl_and_pex.py
  "$PYTHON_AMS" sim/verify_optb_hardened_corners.py
  "$PYTHON_AMS" sim/verify_opta_asbuilt_ldo_and_corners.py
  "$PYTHON_AMS" sim/verify_mpw_asbuilt_cdl_and_pex.py
}

run_pcb() {
  check_pdk_and_tools
  echo "=== [PCB 1/9] KiCad 8 Eval Carrier Schematic & Netlist ERC (Rev 7.1, 4/4 Muts) ==="
  "$PYTHON_AMS" eval_pcb/gen_eval_kicad.py
  echo "=== [PCB 2/9] KiCad 8 35-Port Combo Die COB Mezzanine Schematic & ERC (Rev 2.1, 6/6 Muts) ==="
  "$PYTHON_AMS" eval_pcb/gen_combo_adapter_kicad.py eval_pcb/sigelink_combo_adapter
  echo "=== [PCB 3/9] Carrier KiCad 8 .kicad_pcb Layout & Geometric Copper DRC (25/25 + 4/4 Muts) ==="
  "$PYTHON_AMS" eval_pcb/gen_eval_pcb_layout.py
  echo "=== [PCB 4/9] Combo KiCad 8 .kicad_pcb Layout & Geometric Copper DRC (32/32 + 7/7 Muts) ==="
  "$PYTHON_AMS" eval_pcb/gen_combo_pcb_layout.py
  echo "=== [PCB 5/9] PCB-SIM-1/2: Live ngspice-47 Power, Protection, AFE & PDN Co-Sim (23/23) ==="
  "$PYTHON_AMS" eval_pcb/sim/verify_pcb_power_afe_pdn.py
  echo "=== [PCB 6/9] PCB-SIM-3: Live 3D openEMS PML_8 (12/12, 2-40 GHz RO4350B & COB Launches) ==="
  "$PYTHON_EM" eval_pcb/sim/run_openems_pcb_launch.py
  echo "=== [PCB 7/9] Live 3-Site Bring-Up CLI RTL Co-Sim (1,010 SPI Xfers) & Signoff JSON ==="
  "$PYTHON_AMS" eval_pcb/gen_eval_bringup_signoff.py
  echo "=== [PCB 8/9] 132-Item azonenberg/pcb-checklist Full-PCB Audit (8/8 Mutations) ==="
  "$PYTHON_AMS" eval_pcb/verify_azonenberg_checklist.py --run-mutation-tests
  echo "=== [PCB 9/9] Figures 8 & 9 (Combo EM/PDN/Layout + Carrier 4L KiCad 8 Render) ==="
  "$PYTHON_AMS" eval_pcb/sim/generate_pcb_fig8.py
  "$PYTHON_AMS" eval_pcb/sim/generate_carrier_pcb_fig9.py
}

run_figures() {
  echo "=== [FIGURES] Regenerating Overview, Combo, Layer-Audit & PCB Figures ==="
  [ -f "sim/results/reproducibility_audit.json" ] || "$PYTHON_AMS" scripts/verify_reproducibility.py
  "$PYTHON_AMS" sim/generate_rev64_figures.py
  if [ -f "layout/openmpw_combo/sigelink_openmpw_combo_2x2mm_unfilled.gds" ]; then
    "$PYTHON_AMS" sim/generate_combo_figure.py
    "$PYTHON_AMS" sim/render_combo_die_layers.py \
      layout/openmpw_combo/sigelink_openmpw_combo_2x2mm_unfilled.gds \
      docs/figures/combo_die_2x2mm_layer_by_layer.png
  else
    echo "[FIGURES] Skipping fig7 & 3x3 layer render (run --combo first to generate combo GDSII)."
  fi
  "$PYTHON_AMS" eval_pcb/sim/generate_pcb_fig8.py --skip-if-missing
  "$PYTHON_AMS" eval_pcb/sim/generate_carrier_pcb_fig9.py --skip-if-missing
}

run_figures_fast() {
  echo "=== [FIGURES-FAST] Regenerating JSON-Backed Overview & PCB Figures (Text-Only Clone) ==="
  [ -f "sim/results/reproducibility_audit.json" ] || "$PYTHON_AMS" scripts/verify_reproducibility.py
  "$PYTHON_AMS" sim/generate_rev64_figures.py --json-only
  "$PYTHON_AMS" eval_pcb/sim/generate_pcb_fig8.py --skip-if-missing
  "$PYTHON_AMS" eval_pcb/sim/generate_carrier_pcb_fig9.py --skip-if-missing
}

run_si() {
  check_pdk_and_tools
  echo "=== [SI] Running 12-Category, 7-Figure SI & JSSC Characterization Suite ==="
  "$PYTHON_AMS" sim/si_char_fig1_tdr_sparam.py
  "$PYTHON_AMS" sim/si_char_fig2_3_eyes_jitter.py
  "$PYTHON_AMS" sim/si_char_fig4_tx_ffe.py
  "$PYTHON_AMS" sim/si_char_fig5_pulse_vco_pi_jtol.py
  "$PYTHON_AMS" sim/si_char_fig6_shmoo_overload_xtalk.py
  "$PYTHON_AMS" sim/si_char_fig7_acq_psrr_mc_fec_esd.py
  "$PYTHON_AMS" sim/si_char_assemble.py
}

if [ "$DO_SPICE"        -eq 1 ]; then run_spice; fi
if [ "$DO_EM"           -eq 1 ]; then run_em; fi
if [ "$DO_PNR"          -eq 1 ]; then run_pnr; fi
if [ "$DO_RTL"          -eq 1 ]; then run_rtl; fi
if [ "$DO_LAYOUT"       -eq 1 ]; then run_layout; fi
if [ "$DO_COMBO"        -eq 1 ]; then run_combo; fi
if [ "$DO_PCB"          -eq 1 ]; then run_pcb; fi
if [ "$DO_SI"           -eq 1 ]; then run_si; fi
if [ "$DO_FIGURES"      -eq 1 ]; then run_figures; fi
if [ "$DO_FIGURES_FAST" -eq 1 ]; then run_figures_fast; fi
if [ "$DO_QUICK"        -eq 1 ]; then run_quick; fi
exit 0
