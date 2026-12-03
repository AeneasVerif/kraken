#!/usr/bin/env bash
# Build native `cec_cli` binary around LeanQbe's verified `cec_check_bytes` object.
#
# Usage:
#   bash tools/cec/build_cec_cli.sh
#     [--arch x64|arm64] [--keep-asm] [--save-asm <path>] [--debug|-g] [-o <output_bin>]
#
# Defaults:
#   --arch inferred from `uname -m` (or x64)
#   -o /tmp/cec_cli[-arm64]
#
# Emits the exact certified `Cec.Build.<Arch>.EmitData.{fns, hints}` assembly via
# `LeanQbe.T.compileModule` (matching `Cec.Build.<Arch>.Linked.cecCert` / `CecCert`)
# and links it with `tools/cec/cec_cli.c` without writing any binaries into the repo.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
CALLER_PWD="$PWD"
ARCH=""
OUTPUT=""
DEBUG=0
KEEP_ASM=0
SAVE_ASM=""

usage() {
  echo "usage: bash tools/cec/build_cec_cli.sh" \
    "[--arch x64|arm64] [--keep-asm] [--save-asm <path>] [--debug|-g] [-o <output_bin>]"
}

while [ $# -gt 0 ]; do
  case "$1" in
    --arch|--save-asm|-o)
      [ $# -ge 2 ] || { echo "ERROR: $1 requires an argument" >&2; usage >&2; exit 2; }
      case "$1" in
        --arch) ARCH="$2" ;;
        --save-asm) SAVE_ASM="$2" ;;
        -o) OUTPUT="$2" ;;
      esac
      shift 2 ;;
    --debug|-g) DEBUG=1; shift ;;
    --keep-asm) KEEP_ASM=1; shift ;;
    -h|--help) usage; exit 0 ;;
    *) echo "ERROR: unknown argument '$1'" >&2; usage >&2; exit 2 ;;
  esac
done

if [ -z "$ARCH" ]; then
  case "$(uname -m)" in
    aarch64|arm64) ARCH=arm64 ;;
    *) ARCH=x64 ;;
  esac
fi

case "${ARCH,,}" in
  x64|amd64|x86_64) ARCH=x64; ARCH_DIR=Amd64; SUFFIX="" ;;
  arm64|aarch64) ARCH=arm64; ARCH_DIR=Arm64; SUFFIX="-arm64" ;;
  *) echo "ERROR: unknown arch '$ARCH' (expected x64 | arm64)" >&2; exit 2 ;;
esac

OUTPUT="${OUTPUT:-/tmp/cec_cli$SUFFIX}"
case "$OUTPUT" in /*) ;; *) OUTPUT="$CALLER_PWD/$OUTPUT" ;; esac

if [ "$ARCH" = x64 ]; then
  CC="${CC:-gcc}"
  CFLAGS_ARCH=(-no-pie)
  EMIT_MOD="LeanQbe.T.Examples.Cec.Build.Amd64.EmitData"
  IMPORTS="import $EMIT_MOD
import LeanQbe.T.Amd64.Targ
import LeanQbe.T.Amd64.PrintATTAlign"
  OPENS="open LeanQbe.T LeanQbe.T.Amd64"
  ISA=x64Isa
  LEGAL=x64LegalTarget
  RABYTES="x64Target.frame.raBytes"
  PRINT='fun c => toATTAligned c ++ "\n"'
  LAKE_EXTRA=(LeanQbe.T.Amd64.Targ LeanQbe.T.Amd64.PrintATTAlign)
  if [ "$DEBUG" = 1 ]; then
    IMPORTS="$IMPORTS
import LeanQbe.T.Amd64.DebugAsm"
    EMIT_ASM='emitX64DebugAsm fns dirs (comments := true)'
    LAKE_EXTRA+=(LeanQbe.T.Amd64.DebugAsm)
  else
    EMIT_ASM="Driver.emitAsm ($PRINT) fns dirs"
  fi
else
  if [ "$(uname -m)" = aarch64 ]; then CC="${CC:-gcc}"; else CC="${CC:-aarch64-linux-gnu-gcc}"; fi
  CFLAGS_ARCH=()
  EMIT_MOD="LeanQbe.T.Examples.Cec.Build.Arm64.EmitData"
  IMPORTS="import $EMIT_MOD
import LeanQbe.T.Arm64.Targ
import LeanQbe.T.Arm64.PrintAlign"
  OPENS="open LeanQbe.T LeanQbe.T.Arm64"
  ISA=armIsa
  LEGAL=armLegalTarget
  RABYTES="armTarget.frame.raBytes"
  PRINT='fun c => ".p2align 2\n" ++ toAsmAligned c ++ "\n"'
  LAKE_EXTRA=(LeanQbe.T.Arm64.Targ LeanQbe.T.Arm64.PrintAlign)
  if [ "$DEBUG" = 1 ]; then
    IMPORTS="$IMPORTS
import LeanQbe.T.Arm64.DebugAsm"
    EMIT_ASM='emitArm64DebugAsm fns dirs (comments := true)'
    LAKE_EXTRA+=(LeanQbe.T.Arm64.DebugAsm)
  else
    EMIT_ASM="Driver.emitAsm ($PRINT) fns dirs"
  fi
fi

command -v "$CC" >/dev/null || {
  echo "ERROR: C compiler '$CC' not found (set CC=...)" >&2
  exit 1
}

CFLAGS_DEBUG=()
if [ "$DEBUG" = 1 ]; then
  CFLAGS_DEBUG=(-g)
  echo "WARNING: --debug applies DebugAsm outside the certified LinkedCert." >&2
fi

TMP="$(mktemp -d "${TMPDIR:-/tmp}/cec-cli-build.XXXXXX")"
trap 'rm -rf "$TMP"' EXIT
cd "$ROOT"

if [ -z "${STAGE_LEAN_PATH:-}" ]; then
  echo "== [1/3] build_bounded $EMIT_MOD (+ emitter) =="
  bash "$ROOT/scripts/build_bounded.sh" -j 2 -m 16G \
    "$EMIT_MOD" LeanQbe.T.Main LeanQbe.T.Driver "${LAKE_EXTRA[@]}"
else
  echo "== [1/3] Using prebuilt STAGE_LEAN_PATH=$STAGE_LEAN_PATH =="
fi

echo "== [2/3] emit $ARCH assembly for certified cec_check_bytes ($ARCH_DIR) =="
cat >"$TMP/EmitCec.lean" <<LEAN
import LeanQbe.T.Main
import LeanQbe.T.Driver
$IMPORTS

$OPENS

def main (args : List String) : IO Unit := do
  let [out] := args | throw (IO.userError "usage: <out.s>")
  let fns := ${EMIT_MOD}.fns
  let hints := ${EMIT_MOD}.hints
  let (dirs, _) ← match compileModule $ISA $LEGAL $RABYTES [] [] 0 fns hints with
    | .ok res => pure res
    | .error e => throw (IO.userError e)
  IO.FS.writeFile out ($EMIT_ASM)
LEAN

if [ -n "${STAGE_LEAN_PATH:-}" ]; then
  LEAN_PATH="$STAGE_LEAN_PATH" timeout 600 lean --run "$TMP/EmitCec.lean" "$TMP/cec_core.s"
else
  timeout 600 lake env lean --run "$TMP/EmitCec.lean" "$TMP/cec_core.s"
fi

ASM_SRC="$TMP/cec_core.s"
if [ -n "$SAVE_ASM" ] || [ "$KEEP_ASM" = 1 ] || [ "$DEBUG" = 1 ]; then
  if [ -n "$SAVE_ASM" ]; then
    case "$SAVE_ASM" in /*) ASM_SRC="$SAVE_ASM" ;; *) ASM_SRC="$CALLER_PWD/$SAVE_ASM" ;; esac
  else
    ASM_SRC="${OUTPUT}.s"
  fi
  mkdir -p "$(dirname "$ASM_SRC")"
  cp "$TMP/cec_core.s" "$ASM_SRC"
  echo "== kept assembly: $ASM_SRC"
fi

echo "== [3/3] $CC: tools/cec/cec_cli.c + cec_core.s -> $OUTPUT =="
timeout 300 "$CC" -std=c99 -O2 -Wall -Wextra -Werror "${CFLAGS_ARCH[@]}" "${CFLAGS_DEBUG[@]}" \
  "$ROOT/tools/cec/cec_cli.c" "$ASM_SRC" -o "$TMP/cec_cli" 2>"$TMP/cc.log" || {
    cat "$TMP/cc.log" >&2
    exit 1
  }
grep -v -e 'SFrame' "$TMP/cc.log" >&2 || true
mkdir -p "$(dirname "$OUTPUT")"
mv "$TMP/cec_cli" "$OUTPUT"
echo "built $OUTPUT ($ARCH, certified EmitData)"
