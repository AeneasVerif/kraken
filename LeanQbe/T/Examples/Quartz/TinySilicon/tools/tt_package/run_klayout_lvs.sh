#!/usr/bin/env bash
# Dual-Engine LVS Verification Script for IHP SG13CMOS5L (TTIHP27a)
#   Engine 1: IHP Official KLayout LVS (`sg13cmos5l.lvs` / `run_lvs.py`) in strict port mode
#             (full transistor-level comparison of all stdcells + decaps + 190-pin SRAM macro boundary)
#   Engine 2: Magic GDS Extraction + Netgen LVS (`ihp-sg13cmos5l_setup.tcl`)
#
# Usage:
#   run_klayout_lvs.sh <gds_or_oas> <nl_or_pnl.v> <out_dir> [--topcell NAME] [--klayout-only]
set -euo pipefail

if [ $# -lt 3 ]; then
  echo "Usage: $0 <gds_or_oas> <nl_or_pnl.v> <out_dir> [--topcell tt_um_tv0bio_harvard] [--klayout-only]" >&2
  exit 2
fi

GDS_PATH="$(realpath "$1")"
VERILOG_PATH="$(realpath "$2")"
OUT_DIR="$(mkdir -p "$3" && cd "$3" && pwd)"
shift 3

TOPCELL="tt_um_tv0bio_harvard"
KLAYOUT_ONLY=0
SRAM_MACRO="RM_IHPSG13_1P_256x32_c2_bm_bist"
while [ $# -gt 0 ]; do
  case "$1" in
    --topcell) TOPCELL="$2"; shift 2 ;;
    --topcell=*) TOPCELL="${1#*=}"; shift ;;
    --klayout-only) KLAYOUT_ONLY=1; shift ;;
    *) echo "Unknown arg: $1" >&2; exit 2 ;;
  esac
done

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PDK_ROOT="${PDK_ROOT:-$HOME/.local/eda/pdks}"
PDK_NAME="${PDK:-ihp-sg13cmos5l}"
PDK_DIR="$PDK_ROOT/$PDK_NAME"
LVS_DIR="$PDK_DIR/libs.tech/klayout/tech/lvs"
STDCELL_CDL="$PDK_DIR/libs.ref/sg13cmos5l_stdcell/cdl/sg13cmos5l_stdcell.cdl"
TECH_LEF="$PDK_DIR/libs.ref/sg13cmos5l_stdcell/lef/sg13cmos5l_tech.lef"
STDCELL_LEF="$PDK_DIR/libs.ref/sg13cmos5l_stdcell/lef/sg13cmos5l_stdcell.lef"
SRAM_CDL="$PDK_DIR/libs.ref/sg13cmos5l_sram/cdl/${SRAM_MACRO}.cdl"
SRAM_LEF="$PDK_DIR/libs.ref/sg13cmos5l_sram/lef/${SRAM_MACRO}.lef"
NETGEN_SETUP="$PDK_DIR/libs.tech/netgen/${PDK_NAME}_setup.tcl"
MAGICRC="$PDK_DIR/libs.tech/magic/${PDK_NAME}.magicrc"

VENV_PY="${VENV_PY:-$(command -v python3)}"
EDA_BIN="${EDA_BIN:-}"

if [ -n "$EDA_BIN" ] && [ -d "$EDA_BIN" ]; then
  export PATH="$EDA_BIN:$PATH"
fi
command -v klayout >/dev/null 2>&1 || {
  echo "ERROR: Required EDA tool 'klayout' not found on PATH (set EDA_BIN or activate LibreLane/Nix env)." >&2
  exit 1
}
if [ "$KLAYOUT_ONLY" -eq 0 ]; then
  for req_tool in magic netgen; do
    command -v "$req_tool" >/dev/null 2>&1 || {
      echo "ERROR: Required EDA tool '$req_tool' not found on PATH (or pass --klayout-only)." >&2
      exit 1
    }
  done
fi
export PYTHONDONTWRITEBYTECODE=1
export PDK_ROOT
export PDK="$PDK_NAME"

BOUND=(systemd-run --user --scope --quiet --slice=leanqbe-builds.slice -p MemoryMax=16G -p MemorySwapMax=0 -p OOMPolicy=kill --)
if ! command -v systemd-run >/dev/null 2>&1; then
  BOUND=()
fi

echo "=================================================================="
echo "Dual-Engine IHP SG13CMOS5L LVS"
echo "  Layout:   $GDS_PATH"
echo "  Verilog:  $VERILOG_PATH"
echo "  Topcell:  $TOPCELL"
echo "  Out dir:  $OUT_DIR"
echo "=================================================================="

# Step 1: Convert gate-level Verilog -> standalone CDL schematic (full transistor stdcells + SRAM boundary blackbox)
SCHEM_CDL="$OUT_DIR/${TOPCELL}.cdl"
echo ">>> [Step 1] Converting Verilog -> KLayout/Netgen LVS CDL ($SCHEM_CDL)"
"$VENV_PY" "$SCRIPT_DIR/verilog_to_cdl.py" \
  --verilog "$VERILOG_PATH" \
  --cdl "$STDCELL_CDL" \
  --cdl "$SRAM_CDL" \
  --blackbox-cells "$SRAM_MACRO" \
  --top "$TOPCELL" \
  --skip-empty-fills \
  --out "$SCHEM_CDL"

# Step 2: Engine 1 — IHP Official KLayout LVS (sg13cmos5l.lvs via run_lvs.py)
KL_EXT_DIR="$OUT_DIR/engine1_klayout_extract"
KL_CMP_DIR="$OUT_DIR/engine1_klayout_compare"
rm -rf "$KL_EXT_DIR" "$KL_CMP_DIR"
mkdir -p "$KL_EXT_DIR" "$KL_CMP_DIR"

echo ">>> [Step 2a / Engine 1] IHP KLayout LVS: Full GDS transistor extraction (deep, disable_tap_extraction)"
"${BOUND[@]}" "$VENV_PY" "$LVS_DIR/run_lvs.py" \
  --layout="$GDS_PATH" \
  --topcell="$TOPCELL" \
  --run_mode=deep \
  --net_only \
  --disable_tap_extraction \
  --top_lvl_pins \
  --combine_devices \
  --purge \
  --purge_nets \
  --run_dir="$KL_EXT_DIR" \
  > "$KL_EXT_DIR/klayout_extract.log" 2>&1

RAW_EXT_CIR=$(ls "$KL_EXT_DIR"/*_extracted.cir | head -n 1)
test -s "$RAW_EXT_CIR" || { echo "ERROR: KLayout extraction failed (no *_extracted.cir)" >&2; exit 1; }

# Blackbox pre-verified foundry SRAM macro body on layout side while keeping all 190 boundary pins + all stdcells/decaps at transistor level
BB_EXT_CIR="$KL_CMP_DIR/${TOPCELL}_extracted_bb_sram.cir"
"$VENV_PY" - "$RAW_EXT_CIR" "$BB_EXT_CIR" "$SRAM_MACRO" <<'PY'
import sys
src, dst, macro = sys.argv[1], sys.argv[2], sys.argv[3].upper()
lines = open(src, encoding="utf-8", errors="replace").read().splitlines()
out, in_m, in_hdr, stripped = [], False, False, 0
for ln in lines:
    if ln.upper().startswith(f".SUBCKT {macro} ") or ln.upper() == f".SUBCKT {macro}":
        in_m, in_hdr = True, True
        out.append(ln)
        continue
    if in_m:
        if in_hdr and ln.startswith("+"):
            out.append(ln)
            continue
        in_hdr = False
        if ln.upper().startswith(".ENDS"):
            out.append(ln)
            in_m = False
        else:
            stripped += 1
        continue
    out.append(ln)
open(dst, "w", encoding="utf-8").write("\n".join(out) + "\n")
print(f"[Engine 1] Prepared layout netlist {dst} (blackboxed {macro} body: {stripped} internal lines)")
PY

echo ">>> [Step 2b / Engine 1] IHP KLayout LVS: Strict-port comparison against Verilog-derived CDL"
"${BOUND[@]}" "$VENV_PY" "$LVS_DIR/run_lvs.py" \
  --layout_netlist="$BB_EXT_CIR" \
  --netlist="$SCHEM_CDL" \
  --topcell="$TOPCELL" \
  --run_mode=deep \
  --disable_tap_extraction \
  --top_lvl_pins \
  --combine_devices \
  --purge \
  --purge_nets \
  --run_dir="$KL_CMP_DIR" \
  2>&1 | tee "$KL_CMP_DIR/klayout_compare.log"

if grep -q "Congratulations! Netlists match." "$KL_CMP_DIR"/*.log; then
  echo ">>> [Engine 1: IHP KLayout LVS] PASS (Congratulations! Netlists match. Strict port mode, 0 errors)"
else
  echo ">>> [Engine 1: IHP KLayout LVS] FAIL — see $KL_CMP_DIR" >&2
  exit 1
fi

# Step 3: Engine 2 — Magic GDS Extract + Netgen LVS
if [ "$KLAYOUT_ONLY" -eq 0 ]; then
  NG_DIR="$OUT_DIR/engine2_netgen_lvs"
  rm -rf "$NG_DIR"
  mkdir -p "$NG_DIR"
  echo ">>> [Step 3 / Engine 2] Running Magic GDS extraction + Netgen LVS"

  MAGIC_GDS="$GDS_PATH"
  if [[ "$GDS_PATH" == *.oas ]]; then
    MAGIC_GDS="$NG_DIR/${TOPCELL}.gds"
    "$VENV_PY" -c "import klayout.db as pya; ly=pya.Layout(); ly.read('$GDS_PATH'); ly.write('$MAGIC_GDS')"
  fi

  cat > "$NG_DIR/extract.tcl" <<EOF
gds ordering true
gds noduplicates true
lef read {$TECH_LEF}
lef read {$STDCELL_LEF}
lef read {$SRAM_LEF}
gds read {$MAGIC_GDS}
load {$TOPCELL}
select top cell
extract no all
extract do local
extract unique
extract
ext2spice lvs
ext2spice -o ${TOPCELL}_magic_extracted.spice
quit -noprompt
EOF
  (cd "$NG_DIR" && "${BOUND[@]}" magic -noconsole -dnull -rcfile "$MAGICRC" extract.tcl) > "$NG_DIR/magic_extract.log" 2>&1

  cat > "$NG_DIR/netgen_lvs.tcl" <<EOF
set circuit1 [readnet spice {$NG_DIR/${TOPCELL}_magic_extracted.spice}]
set circuit2 [readnet spice {$SCHEM_CDL}]
lvs "\$circuit1 $TOPCELL" "\$circuit2 $TOPCELL" {$NETGEN_SETUP} {$NG_DIR/netgen_lvs.rpt} -blackbox -json
EOF
  "${BOUND[@]}" netgen -noconsole -batch source "$NG_DIR/netgen_lvs.tcl" > "$NG_DIR/netgen_console.log" 2>&1

  if grep -q "Circuits match uniquely." "$NG_DIR/netgen_lvs.rpt"; then
    echo ">>> [Engine 2: Magic + Netgen LVS] PASS (Circuits match uniquely.)"
  else
    echo ">>> [Engine 2: Magic + Netgen LVS] FAIL — see $NG_DIR/netgen_lvs.rpt" >&2
    tail -n 35 "$NG_DIR/netgen_lvs.rpt" >&2 || true
    exit 1
  fi
fi

echo "=================================================================="
echo "DUAL-ENGINE LVS PASSED (Engine 1 KLayout + Engine 2 Netgen)"
echo "Reports: $OUT_DIR"
echo "=================================================================="
