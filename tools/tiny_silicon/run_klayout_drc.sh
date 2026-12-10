#!/usr/bin/env bash
# Reproducible standalone KLayout DRC runner for `ihp-sg13g2` and `gf180mcuD`.
#
# Usage:
#   bash tools/tiny_silicon/run_klayout_drc.sh <pdk> <gds_path> <top_cell> <out_dir>
#
# Examples:
#   bash tools/tiny_silicon/run_klayout_drc.sh gf180mcuD  /path/final/gds/cnt.gds cnt /tmp/klayout_smoke_gf180
#   bash tools/tiny_silicon/run_klayout_drc.sh ihp-sg13g2 /path/final/gds/tt_um_leanqbe_tv0bio.gds tt_um_leanqbe_tv0bio /tmp/klayout_ihp
set -euo pipefail

PDK="${1:?pdk required: ihp-sg13g2 or gf180mcuD}"
GDS_PATH="${2:?path to GDS file required}"
TOP_CELL="${3:?top cell name required}"
OUT_DIR="${4:?output directory required}"

APP="${LIBRELANE_APPIMAGE:-$HOME/.local/eda/librelane-devshell-x86_64.AppImage}"
PDK_ROOT="${PDK_ROOT:-$HOME/.local/eda/pdks}"
MEM_MAX="${DRC_MEMORY_MAX:-10G}"
CPU_QUOTA="${DRC_CPU_QUOTA:-250%}"
THREADS="${KLAYOUT_DRC_THREADS:-4}"
RUN_MODE="${KLAYOUT_DRC_RUN_MODE:-deep}"

if [[ ! -x "$APP" ]]; then
  echo "ERROR: LibreLane AppImage not found or not executable: $APP" >&2
  exit 1
fi
if [[ ! -f "$GDS_PATH" ]]; then
  echo "ERROR: GDS file not found: $GDS_PATH" >&2
  exit 1
fi

GDS_ABS="$(realpath "$GDS_PATH")"
mkdir -p "$OUT_DIR"
OUT_DIR_ABS="$(realpath "$OUT_DIR")"

REPORT_LYRDB="$OUT_DIR_ABS/${TOP_CELL}_${PDK}.drc.lyrdb"
KLAYOUT_LOG="$OUT_DIR_ABS/${TOP_CELL}_${PDK}.klayout_drc.log"
SUMMARY_JSON="$OUT_DIR_ABS/${TOP_CELL}_${PDK}.drc.json"

declare -a DRC_ARGS=()

if [[ "$PDK" == "ihp-sg13g2" ]]; then
  DRC_DECK="$PDK_ROOT/ihp-sg13g2/libs.tech/klayout/tech/drc/ihp-sg13g2.drc"
  if [[ ! -f "$DRC_DECK" ]]; then
    echo "ERROR: IHP SG13G2 KLayout DRC deck not found: $DRC_DECK" >&2
    exit 1
  fi
  NO_REC="${KLAYOUT_DRC_NO_RECOMMENDED:-true}"
  # Matches LibreLane's official KLayout.DRC invocation on ihp-sg13g2.
  # FEOL, BEOL, OFFGRID, PIN, FORBIDDEN, and CONNECTIVITY_RULES are enabled by default in ihp-sg13g2.drc.
  DRC_ARGS=(
    -b -zz -r "$DRC_DECK"
    -rd "input=$GDS_ABS"
    -rd "topcell=$TOP_CELL"
    -rd "report=$REPORT_LYRDB"
    -rd "log=$KLAYOUT_LOG"
    -rd "no_recommended=$NO_REC"
    -rd "run_mode=$RUN_MODE"
    -rd "threads=$THREADS"
  )
elif [[ "$PDK" == "gf180mcuD" ]]; then
  DRC_DECK="$PDK_ROOT/gf180mcuD/libs.tech/klayout/tech/drc/gf180mcu.drc"
  if [[ ! -f "$DRC_DECK" ]]; then
    echo "ERROR: GF180MCU KLayout DRC deck not found: $DRC_DECK" >&2
    exit 1
  fi
  # Official GF180MCU variant D parameters (from gf180mcuD/libs.tech/klayout/tech/drc/README.md & run_drc.py):
  #   variant=D => metal_top=11K, mim_option=B, metal_level=5LM
  # Note: gf180mcu.drc defaults FEOL/BEOL/OFFGRID/CONN_DRC to false unless explicitly enabled via -rd!
  CONN_DRC="${KLAYOUT_DRC_CONN:-true}"
  DRC_ARGS=(
    -b -zz -r "$DRC_DECK"
    -rd "input=$GDS_ABS"
    -rd "topcell=$TOP_CELL"
    -rd "report=$REPORT_LYRDB"
    -rd "metal_top=11K"
    -rd "mim_option=B"
    -rd "metal_level=5LM"
    -rd "feol=true"
    -rd "beol=true"
    -rd "offgrid=true"
    -rd "conn_drc=$CONN_DRC"
    -rd "run_mode=$RUN_MODE"
    -rd "thr=$THREADS"
  )
else
  echo "ERROR: Unsupported PDK: $PDK (expected ihp-sg13g2 or gf180mcuD)" >&2
  exit 1
fi

echo "=== Running Official KLayout DRC [$PDK | top=$TOP_CELL | mode=$RUN_MODE | thr=$THREADS] ==="
echo "  GDS   : $GDS_ABS"
echo "  Deck  : $DRC_DECK"
echo "  Report: $REPORT_LYRDB"

rm -f "$REPORT_LYRDB" "$SUMMARY_JSON"

if [[ "$PDK" == "ihp-sg13g2" ]]; then
  # ihp-sg13g2.drc writes to both stdout and -rd log=...
  systemd-run --user --scope --quiet -p "MemoryMax=${MEM_MAX}" -p "CPUQuota=${CPU_QUOTA}" \
    "$APP" klayout "${DRC_ARGS[@]}"
else
  systemd-run --user --scope --quiet -p "MemoryMax=${MEM_MAX}" -p "CPUQuota=${CPU_QUOTA}" \
    "$APP" klayout "${DRC_ARGS[@]}" 2>&1 | tee "$KLAYOUT_LOG"
fi

if [[ ! -f "$REPORT_LYRDB" ]]; then
  echo "ERROR: KLayout did not produce expected report database: $REPORT_LYRDB" >&2
  exit 1
fi

python3 - "$REPORT_LYRDB" "$SUMMARY_JSON" "$PDK" "$TOP_CELL" "$GDS_ABS" <<'PYEOF'
import collections
import json
import sys
import xml.etree.ElementTree as ET

report_path, summary_path, pdk, top_cell, gds_path = sys.argv[1:6]

tree = ET.parse(report_path)
root = tree.getroot()

categories = []
for cat in root.findall("./categories/category"):
    name_el = cat.find("name")
    if name_el is not None and name_el.text:
        categories.append(name_el.text.strip().strip("'\""))

counts = collections.Counter()
total_errors = 0
for item in root.findall("./items/item"):
    total_errors += 1
    cat_el = item.find("category")
    cat_name = (cat_el.text or "UNKNOWN").strip().strip("'\"") if cat_el is not None else "UNKNOWN"
    counts[cat_name] += 1

summary = {
    "pdk": pdk,
    "top_cell": top_cell,
    "gds": gds_path,
    "report": report_path,
    "rules_checked": len(categories),
    "klayout__drc_error__count": total_errors,
    "violated_rule_count": len(counts),
    "violations_by_rule": dict(counts.most_common()),
}
with open(summary_path, "w", encoding="utf-8") as f:
    json.dump(summary, f, indent=2)
    f.write("\n")

print("================================================================")
print(f"KLayout DRC Summary [{pdk} | top={top_cell}]")
print(f"  Rules checked             : {len(categories)}")
print(f"  klayout__drc_error__count : {total_errors}")
print(f"  Report (.lyrdb)           : {report_path}")
print(f"  Summary (.json)           : {summary_path}")
if total_errors > 0:
    print("  Violations by rule:")
    for rule, cnt in counts.most_common(30):
        print(f"    - {rule}: {cnt}")
    print("================================================================")
    sys.exit(1)
print("  STATUS: CLEAN (0 DRC violations)")
print("================================================================")
PYEOF
