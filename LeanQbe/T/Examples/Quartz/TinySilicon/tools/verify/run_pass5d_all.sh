#!/usr/bin/env bash
# =============================================================================
# Portable Pass-5D 1-Command Verification & Regression Runner (`run_pass5d_all.sh`)
#
# Runs on `tt_um_tv0bio_harvard` Pass-5D RTL / post-synth netlists:
#   1. Dedicated Pass-5D 6-scenario suite (`tb_pass5d_verify.sv`: S1..S6 across
#      bootPort=00 @ 0ns, bootPort=00 @ 19ns RT + 6ns skew, bootPort=11 Safe-Boot,
#      bootPort=10 BIO/qwait/WFI)
#   2. Pass-5BC hardened BIO-PIO / EXTI 7-scenario regression (`tb_biopio_exti_hard.sv`)
#   3. Optional legacy 5/5 TT-CI regression (`unified_gls_driver.py --suite all --tt-ci-only`)
#      when `--tb-dir` & `--hex-dir` are provided
#   4. Optional Track S3a TT-mux SOA cross-check when `--s3-dir` is provided (read-only!)
#
# Usage:
#   ./run_pass5d_all.sh --pdk cmos5l|sg13g2|both --c5-rtl <v> [--g2-rtl <v>] \
#     [--out-dir <dir>] [--full-mixedsig] [--tb-dir <dir>] [--hex-dir <dir>] [--s3-dir <dir>]
# =============================================================================
set -euo pipefail

VERIFY_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
APP="${LIBRELANE_APPIMAGE:-$HOME/.local/eda/librelane-devshell-x86_64.AppImage}"
PDK_ROOT="${PDK_ROOT:-$HOME/.local/eda/pdks}"
PDK_C5="$PDK_ROOT/ihp-sg13cmos5l"
PDK_G2="$PDK_ROOT/ihp-sg13g2"

PDK_SEL="both"
GLS_MODE="fast"
C5_RTL=""
G2_RTL=""
OUT_ROOT="${PWD}/out_pass5d_verify"
TB_DIR=""
HEX_DIR=""
S3_DIR=""
SKIP_LEGACY=0

while [[ $# -gt 0 ]]; do
  case "$1" in
    --pdk) PDK_SEL="$2"; shift 2 ;;
    --full-mixedsig) GLS_MODE="signoff"; shift ;;
    --c5-rtl) C5_RTL="$2"; shift 2 ;;
    --g2-rtl) G2_RTL="$2"; shift 2 ;;
    --out-dir) OUT_ROOT="$2"; shift 2 ;;
    --tb-dir) TB_DIR="$2"; shift 2 ;;
    --hex-dir) HEX_DIR="$2"; shift 2 ;;
    --s3-dir) S3_DIR="$2"; shift 2 ;;
    --skip-legacy) SKIP_LEGACY=1; shift ;;
    -h|--help)
      echo "Usage: $0 [--pdk both|cmos5l|sg13g2] [--c5-rtl <v>] [--g2-rtl <v>] [--out-dir <dir>] [--full-mixedsig] [--tb-dir <dir>] [--hex-dir <dir>] [--s3-dir <dir>] [--skip-legacy]"
      exit 0 ;;
    *) echo "Unknown arg: $1" >&2; exit 2 ;;
  esac
done

HAS_SYSTEMD=0
if command -v systemd-run >/dev/null 2>&1 && \
   systemd-run --user --scope --quiet -p MemoryMax=4G -p MemorySwapMax=0 true >/dev/null 2>&1; then
  HAS_SYSTEMD=1
fi

run_bounded() {
  if [[ "$HAS_SYSTEMD" -eq 1 ]]; then
    systemd-run --user --scope --quiet -p MemoryMax=4G -p MemorySwapMax=0 -p CPUQuota=200% -- "$@"
  else
    "$@"
  fi
}

eda_run() {
  if [[ -n "$APP" && -x "$APP" ]]; then
    run_bounded "$APP" -- "$@"
  else
    run_bounded "$@"
  fi
}

mkdir -p "$OUT_ROOT/hex"
echo "=== [Pass-5D] Generating Pass-5D and Pass-5BC BIO-PIO verification hexes ==="
python3 "$VERIFY_DIR/gen_pass5d_fw.py" --out-dir "$OUT_ROOT/hex"
python3 "$VERIFY_DIR/gen_biopio_hard_fw.py" --out "$OUT_ROOT/hex/biopio_exti_hard.hex"

run_one_pdk() {
  local tag="$1"      # cmos5l | sg13g2
  local ug_pdk="$2"   # sg13cmos5l | sg13g2
  local rtl="$3"
  local out="$OUT_ROOT/out_${tag}"
  mkdir -p "$out"

  if [[ -z "$rtl" || ! -f "$rtl" ]]; then
    echo "[ERROR] Missing Pass-5D RTL for $ug_pdk: '${rtl}'" >&2
    exit 1
  fi

  echo ""
  echo "======================================================================"
  echo "PASS-5D SIGN-OFF VERIFICATION | PDK=$ug_pdk | GLS_MODE=$GLS_MODE"
  echo "  RTL: $rtl"
  echo "  SHA: $(sha256sum "$rtl" | awk '{print $1}')"
  echo "  OUT: $out"
  echo "======================================================================"

  local sram_files=()
  if [[ "$ug_pdk" == "sg13cmos5l" ]]; then
    sram_files=(
      "$PDK_C5/libs.ref/sg13cmos5l_stdcell/verilog/sg13cmos5l_udp.v"
      "$PDK_C5/libs.ref/sg13cmos5l_stdcell/verilog/sg13cmos5l_stdcell.v"
      "$PDK_C5/libs.ref/sg13cmos5l_sram/verilog/RM_IHPSG13_1P_core_behavioral_bm_bist.v"
      "$PDK_C5/libs.ref/sg13cmos5l_sram/verilog/RM_IHPSG13_1P_256x32_c2_bm_bist.v"
    )
  else
    sram_files=(
      "$PDK_G2/libs.ref/sg13g2_stdcell/verilog/sg13g2_stdcell.v"
      "$PDK_G2/libs.ref/sg13g2_sram/verilog/RM_IHPSG13_1P_core_behavioral_bm_bist.v"
      "$PDK_G2/libs.ref/sg13g2_sram/verilog/RM_IHPSG13_1P_256x32_c2_bm_bist.v"
    )
  fi

  echo "--- [1/4] Pass-5D 6-Scenario Verification (tb_pass5d_verify.sv) ---"
  rm -f "$out/pass5d_verify.vvp"
  eda_run iverilog -g2012 -DFUNCTIONAL -DSIM -DGL_TEST \
    -o "$out/pass5d_verify.vvp" "${sram_files[@]}" "$rtl" "$VERIFY_DIR/tb_pass5d_verify.sv"
  eda_run vvp "$out/pass5d_verify.vvp" \
    "+HEX_STOCK=$OUT_ROOT/hex/pass5d_stock.hex" \
    "+HEX_SAFE=$OUT_ROOT/hex/pass5d_safeboot.hex" \
    "+HEX_BIOPIO=$OUT_ROOT/hex/pass5d_biopio.hex" \
    +CLK_PERIOD_NS=20.0 < /dev/null | tee "$out/pass5d_verify.log"
  grep -q "ALL_PASS5D_TESTS_PASSED" "$out/pass5d_verify.log"

  echo "--- [2/4] Pass-5BC BIO-PIO / EXTI 7-Scenario Regression (tb_biopio_exti_hard.sv) ---"
  rm -f "$out/biopio_hard.vvp"
  eda_run iverilog -g2012 -DFUNCTIONAL -DSIM -DGL_TEST \
    -o "$out/biopio_hard.vvp" "${sram_files[@]}" "$rtl" "$VERIFY_DIR/tb_biopio_exti_hard.sv"
  eda_run vvp "$out/biopio_hard.vvp" \
    "+HEX_FILE=$OUT_ROOT/hex/biopio_exti_hard.hex" < /dev/null | tee "$out/biopio_hard.log"
  grep -q "PASS5C_BIOPIO_EXTI_ALL_SCENARIOS_PASSED" "$out/biopio_hard.log"

  if [[ "$SKIP_LEGACY" -eq 0 && -n "$TB_DIR" && -n "$HEX_DIR" ]]; then
    echo "--- [3/4] Legacy 5/5 TT-CI Regression (mode=$GLS_MODE) ---"
    run_bounded python3 "$VERIFY_DIR/unified_gls_driver.py" \
      --pdk "$ug_pdk" --nl "$rtl" --suite all --mode "$GLS_MODE" --tt-ci-only \
      --tb-dir "$TB_DIR" --hex-dir "$HEX_DIR" --pdk-root "$PDK_ROOT" --eda-shell "$APP" \
      --jobs 2 --out-dir "$out/legacy_5of5"
  else
    echo "--- [3/4] Legacy 5/5 TT-CI Regression skipped (pass --tb-dir and --hex-dir to enable) ---"
  fi

  if [[ -n "$S3_DIR" && -f "$S3_DIR/tb_s3a_tt_mux_soa.sv" && -f "$S3_DIR/s3a_qspi_soa.hex" ]]; then
    echo "--- [4/4] Track S3a TT-Mux SOA Cross-Check (read-only $S3_DIR) ---"
    rm -f "$out/s3a_p5d.vvp"
    eda_run iverilog -g2012 -DFUNCTIONAL -DSIM -DGL_TEST \
      -o "$out/s3a_p5d.vvp" "${sram_files[@]}" "$rtl" "$S3_DIR/tb_s3a_tt_mux_soa.sv"
    eda_run vvp "$out/s3a_p5d.vvp" \
      "+HEX_FILE=$S3_DIR/s3a_qspi_soa.hex" \
      +CLK_PERIOD_NS=20.0 +T_MUX_OUT=5.0 +T_MUX_IN=5.0 +T_PAD_OUT=6.82 +T_PAD_IN=2.66 \
      +T_FLASH_TV=6.0 +T_SHQZ=5.0 +LANE_SKEW_NS=3.0 +SKEW_POLARITY=0 \
      +TEST_SLOWDIV=1 +TEST_RXLATE=1 +MAX_CYC=22000 < /dev/null | tee "$out/s3a_fast_5ns.log"
    grep -q "S3A_RESULT status=PASS" "$out/s3a_fast_5ns.log"

    eda_run vvp "$out/s3a_p5d.vvp" \
      "+HEX_FILE=$S3_DIR/s3a_qspi_soa.hex" \
      +CLK_PERIOD_NS=40.0 +T_MUX_OUT=28.0 +T_MUX_IN=28.0 +T_PAD_OUT=6.82 +T_PAD_IN=2.66 \
      +T_FLASH_TV=6.0 +T_SHQZ=5.0 +LANE_SKEW_NS=3.0 +SKEW_POLARITY=0 \
      +TEST_SLOWDIV=1 +TEST_RXLATE=1 +MAX_CYC=22000 < /dev/null | tee "$out/s3a_slow_28ns.log"
    grep -q "S3A_RESULT status=PASS" "$out/s3a_slow_28ns.log"
  else
    echo "--- [4/4] Track S3a SOA cross-check skipped (pass --s3-dir to enable) ---"
  fi

  echo "[ALL PASS] Pass-5D PDK=$ug_pdk"
}

case "$PDK_SEL" in
  both)
    run_one_pdk cmos5l sg13cmos5l "$C5_RTL"
    run_one_pdk sg13g2 sg13g2     "$G2_RTL"
    ;;
  cmos5l) run_one_pdk cmos5l sg13cmos5l "$C5_RTL" ;;
  sg13g2) run_one_pdk sg13g2 sg13g2     "$G2_RTL" ;;
  *) echo "Invalid --pdk: $PDK_SEL (expected both|cmos5l|sg13g2)" >&2; exit 2 ;;
esac

echo ""
echo "=== PASS-5D VERIFICATION SUITE COMPLETE (ALL PASSED) ==="
