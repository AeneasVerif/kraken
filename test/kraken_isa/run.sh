#!/usr/bin/env bash
# Unified entry point for Kraken ISA validation:
#   run.sh tier1 x64 | tier1 arm64 | tier2 | diff-fuzz | all
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
cd "$ROOT"
# shellcheck source=scripts/common.sh
source "$ROOT/scripts/common.sh"

MODE="${1:-all}"
ARCH="${2:-}"

OUT="$(mktemp -d "${TMPDIR:-/tmp}/kisa.XXXXXX")"
trap 'rm -rf "$OUT"' EXIT

ensure_kisa_bins() {
  local need_core=()
  local b
  for b in leanqbe leanqbe-arm64 att2intel; do
    if [ ! -x "$ROOT/.lake/build/bin/$b" ]; then
      need_core+=("$b")
    fi
  done
  if [ "${#need_core[@]}" -gt 0 ]; then
    if [ "${SKIP_BUILD:-0}" = "1" ]; then
      echo "ERROR: missing core binaries (${need_core[*]}) and SKIP_BUILD=1" >&2
      return 1
    fi
    env -u C_INCLUDE_PATH -u LAKE_CACHE_DIR \
      bash "$ROOT/scripts/build_bounded.sh" -j 2 -m 12G -t 900 --wfail "${need_core[@]}"
  fi

  if [ -n "${KISA_BIN_ROOT:-}" ] \
      && [ -x "$KISA_BIN_ROOT/.lake/build/bin/krakenrunner_x64" ] \
      && [ -x "$KISA_BIN_ROOT/.lake/build/bin/krakenrunner_aarch64" ]; then
    export KISA_BIN_ROOT
    return 0
  fi

  if [ -x "$ROOT/.lake/build/bin/krakenrunner_x64" ] \
      && [ -x "$ROOT/.lake/build/bin/krakenrunner_aarch64" ]; then
    export KISA_BIN_ROOT="$ROOT"
    return 0
  fi

  if [ "${SKIP_BUILD:-0}" != "1" ]; then
    env -u C_INCLUDE_PATH -u LAKE_CACHE_DIR \
      bash "$ROOT/scripts/build_bounded.sh" -j 2 -m 12G -t 900 --wfail \
      LeanQbeTest.T.IsaDiffFuzzRunnerX64 LeanQbeTest.T.IsaDiffFuzzRunnerArm64
  fi

  local kbin="$OUT/kisa_bin"
  python3 -B - "$ROOT" "$kbin" <<'PY'
import json, subprocess, sys
from pathlib import Path

root = Path(sys.argv[1]).resolve()
out = Path(sys.argv[2]).resolve()
(out / ".lake/build/bin").mkdir(parents=True, exist_ok=True)
for src, dst in (
    (root / ".lake/build/lib", out / ".lake/build/lib"),
    (root / "Kraken", out / "Kraken"),
    (root / "lean-toolchain", out / "lean-toolchain"),
):
    if not dst.exists():
        dst.symlink_to(src)
for b in ("leanqbe", "leanqbe-arm64", "att2intel"):
    dst = out / ".lake/build/bin" / b
    if not dst.exists():
        dst.symlink_to(root / ".lake/build/bin" / b)

leanc = subprocess.check_output(["lake", "env", "which", "leanc"], text=True, cwd=root).strip()
for exe_name, mod_name in (
    ("krakenrunner_x64", "LeanQbeTest.T.IsaDiffFuzzRunnerX64"),
    ("krakenrunner_aarch64", "LeanQbeTest.T.IsaDiffFuzzRunnerArm64"),
):
    setup = json.loads((root / ".lake/build/ir" / (mod_name.replace(".", "/") + ".setup.json")).read_text())
    mods = list(setup["importArts"].keys()) + [setup["name"]]
    objs = [str(root / ".lake/build/ir" / (m.replace(".", "/") + ".c.o.export")) for m in mods]
    subprocess.run([leanc, "-rdynamic", "-o", str(out / ".lake/build/bin" / exe_name), *objs], check=True)
PY
  export KISA_BIN_ROOT="$kbin"
  echo "=== [kisa] Provisioned standalone KISA_BIN_ROOT=$KISA_BIN_ROOT ==="
}

run_tier1_x64() {
  echo "=== [kisa] Tier 1: x86-64 (Kraken vs native silicon) ==="
  ensure_kisa_bins
  timeout 900 python3 -B test/kraken_isa/x64/tier1.py \
    --seed 1 --out "$OUT/x64" --vectors 16 --flags 4 --kraken-chunk 200 --workers 4
  timeout 600 python3 -B test/kraken_isa/x64/branch_files.py --out "$OUT/x64_br"
}

run_tier1_arm64() {
  echo "=== [kisa] Tier 1: AArch64 (Kraken vs qemu-aarch64) ==="
  if [ ! -f test/kraken_isa/arm64/tier1.py ] || [ ! -f test/kraken_isa/arm64/branch_files.py ]; then
    echo "ERROR: test/kraken_isa/arm64/{tier1,branch_files}.py not present." >&2
    return 1
  fi
  if ! command -v qemu-aarch64 >/dev/null 2>&1 && ! command -v qemu-aarch64-static >/dev/null 2>&1; then
    echo "=== [kisa] SKIP Tier 1 Arm64: qemu-aarch64 / qemu-aarch64-static not installed on host ==="
    echo "    (AArch64 ISA parity covered via Tier 2 asm_xcheck + wave2_diff_fuzz)"
    return 0
  fi
  ensure_kisa_bins
  timeout 900 python3 -B test/kraken_isa/arm64/tier1.py --seed 1 --out "$OUT/arm64" --vectors 16 --flags 4
  timeout 600 python3 -B test/kraken_isa/arm64/branch_files.py --out "$OUT/arm64_br"
}

run_tier2() {
  echo "=== [kisa] Tier 2: Dual assembler + disassembler + Lean round-trip ==="
  if [ ! -f test/kraken_isa/tier2/asm_xcheck.py ]; then
    echo "ERROR: test/kraken_isa/tier2/asm_xcheck.py not present." >&2
    return 1
  fi
  ensure_kisa_bins
  timeout 600 python3 -B test/kraken_isa/tier2/asm_xcheck.py --out "$OUT/tier2"
  if [ "${SKIP_BUILD:-0}" != "1" ]; then
    env -u C_INCLUDE_PATH -u LAKE_CACHE_DIR \
      bash "$ROOT/scripts/build_bounded.sh" -j 2 -m 12G -t 900 --wfail \
      LeanQbeTest.T.KrakenIsaRoundTripX64Test \
      LeanQbeTest.T.KrakenIsaRoundTripArm64Test \
      LeanQbeTest.T.IsaDiffFuzzX64Test \
      LeanQbeTest.T.IsaDiffFuzzArm64Test
  else
    echo "SKIP_BUILD=1: skipping lake build KrakenIsaRoundTrip/IsaDiffFuzz tests"
  fi
}

run_diff_fuzz() {
  echo "=== [kisa] Wave-2 Differential ISA Fuzzing (x86-64 + AArch64) ==="
  ensure_kisa_bins
  if [ "${SKIP_BUILD:-0}" != "1" ]; then
    env -u C_INCLUDE_PATH -u LAKE_CACHE_DIR \
      bash "$ROOT/scripts/build_bounded.sh" -j 2 -m 12G -t 900 --wfail \
      LeanQbeTest.T.IsaDiffFuzzX64Test LeanQbeTest.T.IsaDiffFuzzArm64Test
  fi
  timeout 600 python3 -B test/kraken_isa/wave2_diff_fuzz.py --out "$OUT/wave2"
}

case "$MODE" in
  tier1)
    case "$ARCH" in
      x64)   run_tier1_x64 ;;
      arm64) run_tier1_arm64 ;;
      *)     echo "Usage: $0 tier1 {x64|arm64}" >&2; exit 2 ;;
    esac
    ;;
  tier2)
    run_tier2
    ;;
  diff-fuzz)
    run_diff_fuzz
    ;;
  all)
    run_tier1_x64
    run_tier1_arm64
    run_tier2
    run_diff_fuzz
    ;;
  *)
    echo "Usage: $0 {tier1 <x64|arm64>|tier2|diff-fuzz|all}" >&2
    exit 2
    ;;
esac
