#!/usr/bin/env bash
set -euo pipefail

# Build the verified combinational/sequential AIGER-pair CEC CLI from
# certified Cec.Build.<Arch>.FrontDoorEmitData.{fns,hints}.
#
# Usage:
#   tools/cec/build_cec_pair_cli.sh [--arch x64|arm64] [-o OUT]
#     [--save-asm PATH] [--keep-asm] [--emit-asm-only] [--debug|-g]
#     [--sanitize] [--extra-cflag FLAG]

ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
CALLER_PWD="$PWD"
ARCH="${ARCH:-x64}"
OUTPUT=""
SAVE_ASM=""
KEEP_ASM=0
EMIT_ASM_ONLY=0
DEBUG=0
SANITIZE=0
EXTRA_CFLAGS=()

while [ $# -gt 0 ]; do
  case "$1" in
    --arch)
      [ $# -ge 2 ] || { echo "ERROR: --arch requires a value" >&2; exit 2; }
      ARCH="$2"
      shift 2
      ;;
    -o|--output)
      [ $# -ge 2 ] || { echo "ERROR: $1 requires a value" >&2; exit 2; }
      OUTPUT="$2"
      shift 2
      ;;
    --save-asm)
      [ $# -ge 2 ] || { echo "ERROR: --save-asm requires a value" >&2; exit 2; }
      SAVE_ASM="$2"
      shift 2
      ;;
    --keep-asm)
      KEEP_ASM=1
      shift
      ;;
    --emit-asm-only)
      EMIT_ASM_ONLY=1
      shift
      ;;
    -g|--debug)
      DEBUG=1
      shift
      ;;
    --sanitize)
      SANITIZE=1
      shift
      ;;
    --extra-cflag)
      [ $# -ge 2 ] || { echo "ERROR: --extra-cflag requires a value" >&2; exit 2; }
      EXTRA_CFLAGS+=("$2")
      shift 2
      ;;
    -h|--help)
      sed -n '3,11p' "$0"
      exit 0
      ;;
    *)
      echo "Unknown option: $1" >&2
      exit 2
      ;;
  esac
done

case "$ARCH" in
  x64|amd64)
    ARCH="x64"
    ARCH_DIR="Amd64"
    ISA="x64Isa"
    LEGAL="x64LegalTarget"
    RABYTES="x64Target.frame.raBytes"
    PRINT='fun c => toATTAligned c ++ "\n"'
    EMIT_MOD="LeanQbe.T.Examples.Cec.Build.Amd64.FrontDoorEmitData"
    IMPORTS="import LeanQbe.T.Examples.Cec.Build.Amd64.FrontDoorEmitData
import LeanQbe.T.Amd64.Targ
import LeanQbe.T.Amd64.PrintATTAlign"
    OPENS="open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Cec.Build.Amd64"
    CC="${CC:-cc}"
    CFLAGS_ARCH=(-no-pie)
    DEFAULT_OUT="$ROOT/.lake/build/bin/cec_pair_cli"
    ;;
  arm64|aarch64)
    ARCH="arm64"
    ARCH_DIR="Arm64"
    ISA="armIsa"
    LEGAL="armLegalTarget"
    RABYTES="armTarget.frame.raBytes"
    PRINT='fun c => ".p2align 2\n" ++ toAsmAligned c ++ "\n"'
    EMIT_MOD="LeanQbe.T.Examples.Cec.Build.Arm64.FrontDoorEmitData"
    IMPORTS="import LeanQbe.T.Examples.Cec.Build.Arm64.FrontDoorEmitData
import LeanQbe.T.Arm64.Targ
import LeanQbe.T.Arm64.PrintAlign"
    OPENS="open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Cec.Build.Arm64"
    CC="${CC:-aarch64-linux-gnu-gcc}"
    CFLAGS_ARCH=()
    DEFAULT_OUT="$ROOT/.lake/build/bin/cec_pair_cli_arm64"
    ;;
  *)
    echo "ERROR: unsupported --arch '$ARCH' (expected x64 or arm64)" >&2
    exit 2
    ;;
esac

if [ -z "$OUTPUT" ]; then
  OUTPUT="$DEFAULT_OUT"
else
  case "$OUTPUT" in /*) ;; *) OUTPUT="$CALLER_PWD/$OUTPUT" ;; esac
fi

LAKE_EXTRA=()
if [ "$ARCH" = "x64" ]; then
  LAKE_EXTRA+=(LeanQbe.T.Amd64.Targ LeanQbe.T.Amd64.PrintATTAlign)
  if [ "$DEBUG" = 1 ]; then
    EMIT_ASM="Driver.emitAsm (Amd64.DebugAsm.printATTDebug fns) fns dirs"
    LAKE_EXTRA+=(LeanQbe.T.Amd64.DebugAsm)
  else
    EMIT_ASM="Driver.emitAsm ($PRINT) fns dirs"
  fi
else
  LAKE_EXTRA+=(LeanQbe.T.Arm64.Targ LeanQbe.T.Arm64.PrintAlign)
  if [ "$DEBUG" = 1 ]; then
    EMIT_ASM="Driver.emitAsm (Arm64.DebugAsm.printAsmDebug fns) fns dirs"
    LAKE_EXTRA+=(LeanQbe.T.Arm64.DebugAsm)
  else
    EMIT_ASM="Driver.emitAsm ($PRINT) fns dirs"
  fi
fi

CFLAGS_DEBUG=()
if [ "$DEBUG" = 1 ]; then
  CFLAGS_DEBUG=(-g)
  echo "WARNING: --debug applies DebugAsm outside the certified LinkedCert." >&2
fi
if [ "$SANITIZE" = 1 ]; then
  CFLAGS_DEBUG+=(-fsanitize=address,undefined -fno-omit-frame-pointer -g)
fi

TMP="$(mktemp -d "${TMPDIR:-/tmp}/cec-pair-cli-build.XXXXXX")"
trap 'rm -rf "$TMP"' EXIT
cd "$ROOT"

if [ -z "${STAGE_LEAN_PATH:-}" ]; then
  echo "== [1/3] build_bounded $EMIT_MOD (+ emitter) =="
  env -u LAKE_CACHE_DIR timeout 600 bash "$ROOT/scripts/build_bounded.sh" -j 2 -m 16G \
    "$EMIT_MOD" LeanQbe.T.Main LeanQbe.T.Driver "${LAKE_EXTRA[@]}"
else
  echo "== [1/3] Using prebuilt STAGE_LEAN_PATH=$STAGE_LEAN_PATH =="
fi

echo "== [2/3] emit $ARCH assembly for certified cec_check_aiger_pair ($ARCH_DIR) =="
cat >"$TMP/EmitCecPair.lean" <<LEAN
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
  LEAN_PATH="$STAGE_LEAN_PATH" timeout 600 lean --run "$TMP/EmitCecPair.lean" "$TMP/cec_pair.s"
else
  env -u LAKE_CACHE_DIR timeout 600 lake env lean --run "$TMP/EmitCecPair.lean" "$TMP/cec_pair.s"
fi

ASM_SRC="$TMP/cec_pair.s"
if [ -n "$SAVE_ASM" ] || [ "$KEEP_ASM" = 1 ] || [ "$DEBUG" = 1 ] || [ "$EMIT_ASM_ONLY" = 1 ]; then
  if [ -n "$SAVE_ASM" ]; then
    case "$SAVE_ASM" in /*) ASM_SRC="$SAVE_ASM" ;; *) ASM_SRC="$CALLER_PWD/$SAVE_ASM" ;; esac
  elif [ "$EMIT_ASM_ONLY" = 1 ]; then
    ASM_SRC="$OUTPUT"
  else
    ASM_SRC="${OUTPUT}.s"
  fi
  mkdir -p "$(dirname "$ASM_SRC")"
  cp "$TMP/cec_pair.s" "$ASM_SRC"
  echo "== kept assembly: $ASM_SRC"
fi

if [ "$EMIT_ASM_ONLY" = 1 ]; then
  echo "emitted $ASM_SRC ($ARCH, certified FrontDoorEmitData)"
  exit 0
fi

command -v "$CC" >/dev/null || {
  echo "ERROR: C compiler '$CC' not found (set CC=...)" >&2
  exit 1
}

echo "== [3/3] $CC: tools/cec/cec_pair_cli.c + cec_pair.s -> $OUTPUT =="
timeout 300 "$CC" -std=c99 -O2 -Wall -Wextra -Werror "${CFLAGS_ARCH[@]}" "${CFLAGS_DEBUG[@]}" \
  "${EXTRA_CFLAGS[@]}" "$ROOT/tools/cec/cec_pair_cli.c" "$ASM_SRC" \
  -o "$TMP/cec_pair_cli" 2>"$TMP/cc.log" || {
    cat "$TMP/cc.log" >&2
    exit 1
  }
grep -v -e 'SFrame' "$TMP/cc.log" >&2 || true
mkdir -p "$(dirname "$OUTPUT")"
mv "$TMP/cec_pair_cli" "$OUTPUT"
echo "built $OUTPUT ($ARCH, certified FrontDoorEmitData)"
