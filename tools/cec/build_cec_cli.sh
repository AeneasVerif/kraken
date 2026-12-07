#!/usr/bin/env bash
# Unified native CLI builder for LeanQbe's verified CEC binaries:
#   --kind cec   -> `cec_cli`      (Cec.Build.<Arch>.EmitData + tools/cec/cec_cli.c)
#   --kind pair  -> `cec_pair_cli` (Cec.Build.<Arch>.FrontDoorEmitData + tools/cec/cec_pair_cli.c)
#   --kind hyb   -> `cec_hyb_cli`  (Cec.Build.<Arch>.HybEmitData + Wasm32 guest + tools/cec/cec_hyb_cli.c)
#
# Usage:
#   bash tools/cec/build_cec_cli.sh [--kind cec|pair|hyb] [--arch x64|arm64]
#     [-o|--output <path>] [--wasm <in.wasm>] [--save-asm <path>] [--keep-asm]
#     [--emit-asm-only] [--debug|-g] [--sanitize] [--extra-cflag <flag>]
#     [--dry-run]
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
CALLER_PWD="$PWD"
KIND="cec"
ARCH="${ARCH:-}"
OUTPUT=""
WASM_PATH=""
SAVE_ASM=""
KEEP_ASM=0
EMIT_ASM_ONLY=0
DEBUG=0
SANITIZE=0
DRY_RUN=0
EXTRA_CFLAGS=()

usage() {
  cat <<'EOF'
usage: bash tools/cec/build_cec_cli.sh
  [--kind cec|pair|hyb] [--arch x64|arm64] [-o|--output <out>]
  [--wasm <in.wasm>] [--save-asm <path>] [--keep-asm] [--emit-asm-only]
  [--debug|-g] [--sanitize] [--extra-cflag <flag>] [--dry-run]
EOF
}

while [ $# -gt 0 ]; do
  case "$1" in
    --kind|--arch|--wasm|--save-asm|-o|--output|--extra-cflag)
      [ $# -ge 2 ] || { echo "ERROR: $1 requires an argument" >&2; usage >&2; exit 2; }
      case "$1" in
        --kind) KIND="$2" ;;
        --arch) ARCH="$2" ;;
        --wasm) WASM_PATH="$2" ;;
        --save-asm) SAVE_ASM="$2" ;;
        -o|--output) OUTPUT="$2" ;;
        --extra-cflag) EXTRA_CFLAGS+=("$2") ;;
      esac
      shift 2 ;;
    --debug|-g) DEBUG=1; shift ;;
    --keep-asm) KEEP_ASM=1; shift ;;
    --emit-asm-only) EMIT_ASM_ONLY=1; shift ;;
    --sanitize) SANITIZE=1; shift ;;
    --dry-run) DRY_RUN=1; shift ;;
    -h|--help) usage; exit 0 ;;
    *) echo "ERROR: unknown argument '$1'" >&2; usage >&2; exit 2 ;;
  esac
done

case "${KIND,,}" in
  cec|pair|hyb) KIND="${KIND,,}" ;;
  *) echo "ERROR: unknown --kind '$KIND' (expected cec | pair | hyb)" >&2; exit 2 ;;
esac

if [ -n "$WASM_PATH" ] && [ "$KIND" != "hyb" ]; then
  echo "ERROR: --wasm is only supported with --kind hyb" >&2
  exit 2
fi

if [ -z "$ARCH" ]; then
  case "$(uname -m)" in
    aarch64|arm64) ARCH=arm64 ;;
    *) ARCH=x64 ;;
  esac
fi

case "${ARCH,,}" in
  x64|amd64|x86_64)
    ARCH=x64; ARCH_DIR=Amd64; ARCH_TITLE=X64; SUFFIX=""; PAIR_SUFFIX=""
    CC="${CC:-gcc}"
    CFLAGS_ARCH=(-no-pie)
    ISA=x64Isa; LEGAL=x64LegalTarget; RABYTES="x64Target.frame.raBytes"
    PRINT_MOD="LeanQbe.T.Amd64.PrintATTAlign"
    PRINT_EXPR='fun c => toATTAligned c ++ "\n"'
    ;;
  arm64|aarch64)
    ARCH=arm64; ARCH_DIR=Arm64; ARCH_TITLE=Arm64; SUFFIX="-arm64"; PAIR_SUFFIX="_arm64"
    if [ "$(uname -m)" = aarch64 ] || [ "$(uname -m)" = arm64 ]; then
      CC="${CC:-gcc}"
    else
      CC="${CC:-aarch64-linux-gnu-gcc}"
    fi
    CFLAGS_ARCH=()
    ISA=armIsa; LEGAL=armLegalTarget; RABYTES="armTarget.frame.raBytes"
    PRINT_MOD="LeanQbe.T.Arm64.PrintAlign"
    PRINT_EXPR='fun c => ".p2align 2\n" ++ toAsmAligned c ++ "\n"'
    ;;
  *) echo "ERROR: unknown arch '$ARCH' (expected x64 | arm64)" >&2; exit 2 ;;
esac

case "$KIND" in
  cec)
    BIN_NAME="cec_cli"
    C_SRC="$ROOT/tools/cec/cec_cli.c"
    DEFAULT_OUT="/tmp/cec_cli$SUFFIX"
    EMIT_MOD="LeanQbe.T.Examples.Cec.Build.${ARCH_DIR}.EmitData"
    DESC="certified EmitData"
    EXTRA_HOST_MODS=()
    EXTRA_HOST_IMPORTS=""
    EXT_EXPR="[]"
    ;;
  pair)
    BIN_NAME="cec_pair_cli"
    C_SRC="$ROOT/tools/cec/cec_pair_cli.c"
    DEFAULT_OUT="$ROOT/.lake/build/bin/cec_pair_cli$PAIR_SUFFIX"
    EMIT_MOD="LeanQbe.T.Examples.Cec.Build.${ARCH_DIR}.FrontDoorEmitData"
    DESC="certified FrontDoorEmitData"
    EXTRA_HOST_MODS=()
    EXTRA_HOST_IMPORTS=""
    EXT_EXPR="[]"
    ;;
  hyb)
    BIN_NAME="cec_hyb_cli"
    C_SRC="$ROOT/tools/cec/cec_hyb_cli.c"
    DEFAULT_OUT="/tmp/cec_hyb_cli$SUFFIX"
    EMIT_MOD="LeanQbe.T.Examples.Cec.Build.${ARCH_DIR}.HybEmitData"
    DESC="certified HybEmitData + guest"
    EXTRA_HOST_MODS=(LeanQbe.T.Examples.Arisca.WasmFull.Module)
    EXTRA_HOST_IMPORTS="import LeanQbe.T.Examples.Arisca.WasmFull.Module"
    EXT_EXPR="[(LeanQbe.T.Examples.Arisca.WasmFull.wasmGuestExtern.sig, 30720)]"
    ;;
esac

OUTPUT="${OUTPUT:-$DEFAULT_OUT}"
case "$OUTPUT" in /*) ;; *) OUTPUT="$CALLER_PWD/$OUTPUT" ;; esac
if [ -n "$WASM_PATH" ]; then
  case "$WASM_PATH" in /*) ;; *) WASM_PATH="$CALLER_PWD/$WASM_PATH" ;; esac
fi

IMPORTS_ARCH="import LeanQbe.T.${ARCH_DIR}.Targ
import $PRINT_MOD"
LAKE_EXTRA=("LeanQbe.T.${ARCH_DIR}.Targ" "$PRINT_MOD")
CFLAGS_DEBUG=()
if [ "$DEBUG" = 1 ]; then
  IMPORTS_ARCH="$IMPORTS_ARCH
import LeanQbe.T.${ARCH_DIR}.DebugAsm"
  EMIT_ASM="emit${ARCH_TITLE}DebugAsm fns dirs (comments := true)"
  LAKE_EXTRA+=("LeanQbe.T.${ARCH_DIR}.DebugAsm")
  CFLAGS_DEBUG=(-g)
  echo "WARNING: --debug applies DebugAsm outside the certified LinkedCert." >&2
else
  EMIT_ASM="Driver.emitAsm ($PRINT_EXPR) fns dirs"
fi
if [ "$SANITIZE" = 1 ]; then
  CFLAGS_DEBUG+=(-fsanitize=address,undefined -fno-omit-frame-pointer -g)
fi

GUEST_MODS=()
if [ "$KIND" = "hyb" ]; then
  if [ -n "$WASM_PATH" ]; then
    GUEST_MODS=(LeanQbe.T.Wasm.Pipeline LeanQbe.T.TopoSort)
  else
    GUEST_MODS=(
      LeanQbe.T.Examples.Arisca.Build.GuestEmit
      "LeanQbe.T.Examples.Arisca.Build.Oracle.${ARCH_DIR}.WasmGuestHints"
    )
  fi
fi

BUILD_MODS=(
  "$EMIT_MOD" "${EXTRA_HOST_MODS[@]}" "${GUEST_MODS[@]}"
  LeanQbe.T.Main LeanQbe.T.Driver "${LAKE_EXTRA[@]}"
)

TMP="$(mktemp -d "${TMPDIR:-/tmp}/cec-cli-build.XXXXXX")"
trap 'rm -rf "$TMP"' EXIT
cd "$ROOT"

cat >"$TMP/EmitHost.lean" <<LEAN
import LeanQbe.T.Main
import LeanQbe.T.Driver
import $EMIT_MOD
$EXTRA_HOST_IMPORTS
$IMPORTS_ARCH

open LeanQbe.T LeanQbe.T.${ARCH_DIR}

def main (args : List String) : IO Unit := do
  let [out] := args | throw (IO.userError "usage: <out.s>")
  let fns := ${EMIT_MOD}.fns
  let hints := ${EMIT_MOD}.hints
  let ext : List (SigEntry × Nat) := $EXT_EXPR
  let (dirs, _) ← match compileModule $ISA $LEGAL $RABYTES ext [] 0 fns hints with
    | .ok res => pure res
    | .error e => throw (IO.userError e)
  IO.FS.writeFile out (($EMIT_ASM) ++ "\n.section .note.GNU-stack,\"\",@progbits\n")
LEAN

if [ "$KIND" = "hyb" ]; then
  if [ -n "$WASM_PATH" ]; then
    cat >"$TMP/EmitGuest.lean" <<LEAN
import LeanQbe.T.Main
import LeanQbe.T.Driver
import LeanQbe.T.TopoSort
import LeanQbe.T.Wasm.Pipeline
$IMPORTS_ARCH

open LeanQbe.T LeanQbe.T.${ARCH_DIR} LeanQbe.T.Wasm

private def withTopoGuest (wasmPath : String) (k : List Fn → IO Unit) : IO Unit := do
  let bs ← IO.FS.readBinFile wasmPath
  let cfg : WNormConfig := { maxParams := 4, resetSpOnExportedEntry := true }
  match decodeNormalizeAndLowerWasm cfg bs with
  | .error e => throw (IO.userError s!"decodeNormalizeAndLowerWasm failed: {e}")
  | .ok (wm, mod) =>
    if wm.funcs.isEmpty || wm.funcs.length != mod.fns.length ||
        !wm.funcs.any (·.name == "arisca_wasm_solve_aig") then
      throw (IO.userError "unexpected Wasm guest shape")
    match topoSortFns mod.fns with
    | .error e => throw (IO.userError e)
    | .ok topoFns =>
      let topoMod : Module := { mod with fns := topoFns }
      if !topoMod.checkAcyclic then
        throw (IO.userError "guest failed Module.checkAcyclic")
      k topoFns

def main (args : List String) : IO Unit := do
  let [wasmPath, guestOut] := args | throw (IO.userError "usage: <in.wasm> <guest.s>")
  withTopoGuest wasmPath fun fns => do
    let tasks := fns.map fun f => Task.spawn fun () => Driver.compileFnFlat $ISA $LEGAL f
    let mut gDirs : Array $ISA.Directive := #[]
    for t in tasks do
      match t.get with
      | .ok ds => gDirs := gDirs ++ ds.toArray
      | .error e => throw (IO.userError s!"guest compileFnFlat failed: {e}")
    let dirs := gDirs.toList
    IO.FS.writeFile guestOut (($EMIT_ASM) ++ "\n.section .note.GNU-stack,\"\",@progbits\n")
LEAN
    GUEST_ARGS=("$WASM_PATH" "$TMP/guest.s")
  else
    cat >"$TMP/EmitGuest.lean" <<LEAN
import LeanQbe.T.Main
import LeanQbe.T.Driver
import LeanQbe.T.Examples.Arisca.Build.GuestEmit
import LeanQbe.T.Examples.Arisca.Build.Oracle.${ARCH_DIR}.WasmGuestHints
$IMPORTS_ARCH

open LeanQbe.T LeanQbe.T.${ARCH_DIR} LeanQbe.T.Examples.Arisca.Build

def main (args : List String) : IO Unit := do
  let [guestOut] := args | throw (IO.userError "usage: <guest.s>")
  let fns := GuestEmit.fns
  let hints := Oracle.${ARCH_DIR}.WasmGuestHints.hints
  let (dirs, _) ← match compileModule $ISA $LEGAL $RABYTES [] [] 0 fns hints with
    | .ok res => pure res
    | .error e => throw (IO.userError s!"verified guest compileModule failed: {e}")
  IO.FS.writeFile guestOut (($EMIT_ASM) ++ "\n.section .note.GNU-stack,\"\",@progbits\n")
LEAN
    GUEST_ARGS=("$TMP/guest.s")
  fi
fi

if [ "$DRY_RUN" = 1 ]; then
  echo "DRY_RUN kind=$KIND arch=$ARCH output=$OUTPUT cc=$CC"
  echo "BUILD_MODS=${BUILD_MODS[*]}"
  echo "--- EmitHost.lean ---"
  cat "$TMP/EmitHost.lean"
  if [ "$KIND" = "hyb" ]; then
    echo "--- EmitGuest.lean ---"
    cat "$TMP/EmitGuest.lean"
  fi
  exit 0
fi

# Guard against an inherited empty LAKE_CACHE_DIR="" disabling Lake's toolchain cache.
if [ -z "${LAKE_CACHE_DIR:-}" ]; then
  unset LAKE_CACHE_DIR
fi

if [ -z "${STAGE_LEAN_PATH:-}" ]; then
  echo "== [1/3] build_bounded ${BUILD_MODS[0]} (+ deps) =="
  bash "$ROOT/scripts/build_bounded.sh" -j 2 -m 16G "${BUILD_MODS[@]}"
else
  echo "== [1/3] Using prebuilt STAGE_LEAN_PATH=$STAGE_LEAN_PATH =="
fi

run_lean_script() {
  local script="$1"
  shift
  if [ -n "${STAGE_LEAN_PATH:-}" ]; then
    LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-8}" LEAN_PATH="$STAGE_LEAN_PATH" timeout 900 \
      lean --run "$script" "$@"
  else
    LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-8}" timeout 900 \
      lake env lean --run "$script" "$@"
  fi
}

echo "== [2/3] emit $ARCH assembly ($KIND, $ARCH_DIR) =="
run_lean_script "$TMP/EmitHost.lean" "$TMP/core.s"
ASM_SRCS=("$TMP/core.s")
if [ "$KIND" = "hyb" ]; then
  run_lean_script "$TMP/EmitGuest.lean" "${GUEST_ARGS[@]}"
  ASM_SRCS+=("$TMP/guest.s")
fi

if [ -n "$SAVE_ASM" ] || [ "$KEEP_ASM" = 1 ] || [ "$DEBUG" = 1 ] || [ "$EMIT_ASM_ONLY" = 1 ]; then
  if [ -n "$SAVE_ASM" ]; then
    case "$SAVE_ASM" in /*) ASM_BASE="$SAVE_ASM" ;; *) ASM_BASE="$CALLER_PWD/$SAVE_ASM" ;; esac
  else
    ASM_BASE="$OUTPUT"
  fi
  if [ "$KIND" = "hyb" ]; then
    mkdir -p "$(dirname "$ASM_BASE")"
    cp "$TMP/core.s" "${ASM_BASE}.core.s"
    cp "$TMP/guest.s" "${ASM_BASE}.guest.s"
    ASM_SRCS=("${ASM_BASE}.core.s" "${ASM_BASE}.guest.s")
    echo "== kept assembly: ${ASM_BASE}.core.s + ${ASM_BASE}.guest.s"
  else
    if [ -n "$SAVE_ASM" ] || [ "$EMIT_ASM_ONLY" = 1 ]; then
      ASM_DEST="$ASM_BASE"
    else
      ASM_DEST="${OUTPUT}.s"
    fi
    mkdir -p "$(dirname "$ASM_DEST")"
    cp "$TMP/core.s" "$ASM_DEST"
    ASM_SRCS=("$ASM_DEST")
    echo "== kept assembly: $ASM_DEST"
  fi
fi

if [ "$EMIT_ASM_ONLY" = 1 ]; then
  echo "emitted assembly ($KIND, $ARCH, $DESC)"
  exit 0
fi

command -v "$CC" >/dev/null || {
  echo "ERROR: C compiler '$CC' not found (set CC=...)" >&2
  exit 1
}

ASM_BASES=("${ASM_SRCS[@]##*/}")
echo "== [3/3] $CC: ${C_SRC#"$ROOT"/} + ${ASM_BASES[*]} -> $OUTPUT =="
timeout 300 "$CC" -std=c99 -O2 -Wall -Wextra -Werror "${CFLAGS_ARCH[@]}" "${CFLAGS_DEBUG[@]}" \
  "${EXTRA_CFLAGS[@]}" "$C_SRC" "${ASM_SRCS[@]}" -o "$TMP/$BIN_NAME" 2>"$TMP/cc.log" || {
    cat "$TMP/cc.log" >&2
    exit 1
  }
grep -v -e 'SFrame' "$TMP/cc.log" >&2 || true
mkdir -p "$(dirname "$OUTPUT")"
mv "$TMP/$BIN_NAME" "$OUTPUT"
echo "built $OUTPUT ($KIND, $ARCH, $DESC)"
