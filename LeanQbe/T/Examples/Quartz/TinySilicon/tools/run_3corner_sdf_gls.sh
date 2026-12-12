#!/usr/bin/env bash
# Parallel 3-Corner MTM Back-Annotated $sdf_annotate Post-P&R GLS + 360-Deg Async-Reset Audit
# Serializes firmware generation FIRST (zero race on .hex files!) and injects exact foundry
# corner SRAM T_ACC (Slow=5.44ns, Typ=3.25ns, Fast=1.84ns).
# Usage:
#   ./run_3corner_sdf_gls.sh <run_dir_with_final> [slow_clk_ns] [typ_clk_ns] [fast_clk_ns]
set -euo pipefail

SIM_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
RUN_DIR="$1"
SLOW_NS="${2:-22.0}"
TYP_NS="${3:-18.0}"
FAST_NS="${4:-14.0}"

NL="$RUN_DIR/final/nl/tt_um_tv0bio_harvard.nl.v"
SDF_SLOW="$RUN_DIR/final/sdf/nom_slow_1p08V_125C/tt_um_tv0bio_harvard__nom_slow_1p08V_125C.sdf"
SDF_TYP="$RUN_DIR/final/sdf/nom_typ_1p20V_25C/tt_um_tv0bio_harvard__nom_typ_1p20V_25C.sdf"
SDF_FAST="$RUN_DIR/final/sdf/nom_fast_1p32V_m40C/tt_um_tv0bio_harvard__nom_fast_1p32V_m40C.sdf"

for f in "$NL" "$SDF_SLOW" "$SDF_TYP" "$SDF_FAST"; do
  if [[ ! -f "$f" ]]; then
    echo "ERROR: missing required signoff file: $f" >&2
    exit 1
  fi
done

# Serialize firmware generation BEFORE launching parallel corner sims (Review #4 P1-3 fix!)
python3 "$SIM_DIR/gen_firmware_harvard.py" --out-dir "$SIM_DIR"

OUT_DIR="$RUN_DIR/gls_3corner"
mkdir -p "$OUT_DIR"

echo "=== Launching 3-Corner MTM SDF GLS on $RUN_DIR ==="
echo "  SLOW (-Tmax / MAXIMUM, SRAM 5.44ns): clk=${SLOW_NS}ns -> $OUT_DIR/gls_slow.log"
echo "  TYP  (-Ttyp / TYPICAL, SRAM 3.25ns): clk=${TYP_NS}ns  -> $OUT_DIR/gls_typ.log"
echo "  FAST (-Tmin / MINIMUM, SRAM 1.84ns): clk=${FAST_NS}ns -> $OUT_DIR/gls_fast.log"

"$SIM_DIR/run_harvard_sim.sh" --skip-gen --dut "$NL" --sdf "$SDF_SLOW" --sdf-mtm max \
  --sram-tacc-ns 5.44 --clk-ns "$SLOW_NS" --vvp "$OUT_DIR/tb_slow.vvp" \
  --log "$OUT_DIR/gls_slow.log" > "$OUT_DIR/slow.out" 2>&1 &
PID_S=$!

"$SIM_DIR/run_harvard_sim.sh" --skip-gen --dut "$NL" --sdf "$SDF_TYP" --sdf-mtm typ \
  --sram-tacc-ns 3.25 --clk-ns "$TYP_NS" --vvp "$OUT_DIR/tb_typ.vvp" \
  --log "$OUT_DIR/gls_typ.log" > "$OUT_DIR/typ.out" 2>&1 &
PID_T=$!

"$SIM_DIR/run_harvard_sim.sh" --skip-gen --dut "$NL" --sdf "$SDF_FAST" --sdf-mtm min \
  --sram-tacc-ns 1.84 --clk-ns "$FAST_NS" --vvp "$OUT_DIR/tb_fast.vvp" \
  --log "$OUT_DIR/gls_fast.log" > "$OUT_DIR/fast.out" 2>&1 &
PID_F=$!

RC=0
wait "$PID_S" || RC=1
wait "$PID_T" || RC=1
wait "$PID_F" || RC=1

echo "=== 3-CORNER MTM SDF GLS SUMMARY ==="
for c in slow typ fast; do
  log="$OUT_DIR/gls_${c}.log"
  if grep -q "ALL_QUARTZ_SIGNOFF_TESTS_PASSED" "$log" 2>/dev/null; then
    stats=$(grep -E "FUNC STATS|FUNC ERRORS|RST360 AUDIT|STRAP AUDIT" "$log" | tr '\n' ' ')
    echo "  [$c] PASS :: $stats"
  else
    echo "  [$c] FAIL :: tail:"
    tail -n 20 "$log" 2>/dev/null || tail -n 20 "$OUT_DIR/${c}.out"
    RC=1
  fi
done
exit "$RC"
