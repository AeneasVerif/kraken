#!/usr/bin/env bash
# Build native `cec_hyb_cli` binary around LeanQbe's verified `cec_check_bytes_hybrid`
# host module and 0-WASI lowered `arisca_certgen_cpp.wasm` guest.
#
# Usage:
#   bash tools/cec/build_cec_hyb_cli.sh
#     [--arch x64|arm64] [--wasm <in.wasm>] [--keep-asm] [--save-asm <path>]
#     [--debug|-g] [-o <output_bin>]
#
# Defaults:
#   --arch inferred from `uname -m` (or x64)
#   -o /tmp/cec_hyb_cli[-arm64]
#
# Uses `LeanQbe.T.Examples.Cec.Build.<Arch>.HybEmitData` when available, and falls
# back cleanly to `EmitData` + `hostAriscaFullMod` (deduped) + `cec_art_fns` on
# pre-Batch-2 trees without modifying any repository files.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
CALLER_PWD="$PWD"
ARCH=""
OUTPUT=""
WASM_PATH=""
DEBUG=0
KEEP_ASM=0
SAVE_ASM=""

usage() {
  echo "usage: bash tools/cec/build_cec_hyb_cli.sh" \
    "[--arch x64|arm64] [--wasm <in.wasm>] [--keep-asm] [--save-asm <path>] [--debug|-g] [-o <output_bin>]"
}

while [ $# -gt 0 ]; do
  case "$1" in
    --arch|--wasm|--save-asm|-o)
      [ $# -ge 2 ] || { echo "ERROR: $1 requires an argument" >&2; usage >&2; exit 2; }
      case "$1" in
        --arch) ARCH="$2" ;;
        --wasm) WASM_PATH="$2" ;;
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

OUTPUT="${OUTPUT:-/tmp/cec_hyb_cli$SUFFIX}"
case "$OUTPUT" in /*) ;; *) OUTPUT="$CALLER_PWD/$OUTPUT" ;; esac
if [ -n "$WASM_PATH" ]; then
  case "$WASM_PATH" in /*) ;; *) WASM_PATH="$CALLER_PWD/$WASM_PATH" ;; esac
fi

if [ "$ARCH" = x64 ]; then
  CC="${CC:-gcc}"
  CFLAGS_ARCH=(-no-pie)
  HYB_EMIT_MOD="LeanQbe.T.Examples.Cec.Build.Amd64.HybEmitData"
  BASE_EMIT_MOD="LeanQbe.T.Examples.Cec.Build.Amd64.EmitData"
  IMPORTS_ARCH="import LeanQbe.T.Amd64.Targ
import LeanQbe.T.Amd64.PrintATTAlign"
  OPENS="open LeanQbe.T LeanQbe.T.Amd64"
  ISA=x64Isa
  LEGAL=x64LegalTarget
  RABYTES="x64Target.frame.raBytes"
  PRINT='fun c => toATTAligned c ++ "\n"'
  LAKE_EXTRA=(LeanQbe.T.Amd64.Targ LeanQbe.T.Amd64.PrintATTAlign)
  if [ "$DEBUG" = 1 ]; then
    IMPORTS_ARCH="$IMPORTS_ARCH
import LeanQbe.T.Amd64.DebugAsm"
    EMIT_HOST_ASM='emitX64DebugAsm fns dirs (comments := true)'
    LAKE_EXTRA+=(LeanQbe.T.Amd64.DebugAsm)
  else
    EMIT_HOST_ASM="Driver.emitAsm ($PRINT) fns dirs"
  fi
else
  if [ "$(uname -m)" = aarch64 ]; then CC="${CC:-gcc}"; else CC="${CC:-aarch64-linux-gnu-gcc}"; fi
  CFLAGS_ARCH=()
  HYB_EMIT_MOD="LeanQbe.T.Examples.Cec.Build.Arm64.HybEmitData"
  BASE_EMIT_MOD="LeanQbe.T.Examples.Cec.Build.Arm64.EmitData"
  IMPORTS_ARCH="import LeanQbe.T.Arm64.Targ
import LeanQbe.T.Arm64.PrintAlign"
  OPENS="open LeanQbe.T LeanQbe.T.Arm64"
  ISA=armIsa
  LEGAL=armLegalTarget
  RABYTES="armTarget.frame.raBytes"
  PRINT='fun c => ".p2align 2\n" ++ toAsmAligned c ++ "\n"'
  LAKE_EXTRA=(LeanQbe.T.Arm64.Targ LeanQbe.T.Arm64.PrintAlign)
  if [ "$DEBUG" = 1 ]; then
    IMPORTS_ARCH="$IMPORTS_ARCH
import LeanQbe.T.Arm64.DebugAsm"
    EMIT_HOST_ASM='emitArm64DebugAsm fns dirs (comments := true)'
    LAKE_EXTRA+=(LeanQbe.T.Arm64.DebugAsm)
  else
    EMIT_HOST_ASM="Driver.emitAsm ($PRINT) fns dirs"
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

TMP="$(mktemp -d "${TMPDIR:-/tmp}/cec-hyb-cli-build.XXXXXX")"
trap 'rm -rf "$TMP"' EXIT
cd "$ROOT"

if [ -z "$WASM_PATH" ]; then
  echo "== [1/4] use verified 310-fn GuestEmit + Oracle.${ARCH_DIR}.WasmGuestHints (no .wasm build) =="
else
  echo "== [1/4] use $WASM_PATH =="
fi

HYB_EMIT_FILE="$ROOT/LeanQbe/T/Examples/Cec/Build/${ARCH_DIR}/HybEmitData.lean"
USE_HYB_EMIT=0
if [ -f "$HYB_EMIT_FILE" ]; then
  USE_HYB_EMIT=1
fi

GUEST_WASM_MODS=()
if [ -n "$WASM_PATH" ]; then
  GUEST_WASM_MODS=(LeanQbe.T.Wasm.Pipeline LeanQbe.T.TopoSort)
else
  GUEST_WASM_MODS=(
    LeanQbe.T.Examples.Arisca.Build.GuestEmit
    "LeanQbe.T.Examples.Arisca.Build.Oracle.${ARCH_DIR}.WasmGuestHints"
  )
fi

if [ -z "${STAGE_LEAN_PATH:-}" ]; then
  if [ "$USE_HYB_EMIT" = 1 ]; then
    echo "== [2/4] build_bounded $HYB_EMIT_MOD (+ guest + emitter) =="
    bash "$ROOT/scripts/build_bounded.sh" -j 2 -m 16G \
      "$HYB_EMIT_MOD" LeanQbe.T.Examples.Arisca.WasmFull.Module \
      "${GUEST_WASM_MODS[@]}" \
      LeanQbe.T.Main LeanQbe.T.Driver "${LAKE_EXTRA[@]}"
  else
    echo "== [2/4] build_bounded $BASE_EMIT_MOD + Cec.Src.HybModule + Arisca.Oracle (+ guest) =="
    bash "$ROOT/scripts/build_bounded.sh" -j 2 -m 16G \
      "$BASE_EMIT_MOD" LeanQbe.T.Examples.Cec.Src.HybModule \
      LeanQbe.T.Examples.Arisca.WasmFull.Module \
      "LeanQbe.T.Examples.Arisca.Build.Oracle.${ARCH_DIR}.Hints" \
      "LeanQbe.T.Examples.Arisca.Build.Oracle.${ARCH_DIR}.WasmFull" \
      "${GUEST_WASM_MODS[@]}" \
      LeanQbe.T.Main LeanQbe.T.Driver "${LAKE_EXTRA[@]}"
  fi
else
  echo "== [2/4] Using prebuilt STAGE_LEAN_PATH=$STAGE_LEAN_PATH =="
fi

echo "== [3/4] emit $ARCH host + Wasm32 guest assembly for cec_check_bytes_hybrid =="
if [ "$USE_HYB_EMIT" = 1 ]; then
  cat >"$TMP/EmitCecHybHost.lean" <<LEAN
import LeanQbe.T.Main
import LeanQbe.T.Driver
import LeanQbe.T.Examples.Arisca.WasmFull.Module
import $HYB_EMIT_MOD
$IMPORTS_ARCH

$OPENS
open LeanQbe.T.Examples.Arisca.WasmFull

def main (args : List String) : IO Unit := do
  let [hostOut] := args | throw (IO.userError "usage: <host.s>")
  let fns := ${HYB_EMIT_MOD}.fns
  let hints := ${HYB_EMIT_MOD}.hints
  let ext := [(wasmGuestExtern.sig, 30720)]
  let (dirs, _) ← match compileModule $ISA $LEGAL $RABYTES ext [] 0 fns hints with
    | .ok res => pure res
    | .error e => throw (IO.userError e)
  IO.FS.writeFile hostOut (($EMIT_HOST_ASM) ++ "\n.section .note.GNU-stack,\"\",@progbits\n")
LEAN
else
  cat >"$TMP/EmitCecHybHost.lean" <<LEAN
import LeanQbe.T.Main
import LeanQbe.T.Driver
import LeanQbe.T.Examples.Arisca.WasmFull.Module
import LeanQbe.T.Examples.Arisca.Build.Oracle.${ARCH_DIR}.Hints
import LeanQbe.T.Examples.Arisca.Build.Oracle.${ARCH_DIR}.WasmFull
import LeanQbe.T.Examples.Cec.Src.HybModule
import $BASE_EMIT_MOD
$IMPORTS_ARCH

$OPENS
open LeanQbe.T.Examples.Arisca.WasmFull
open LeanQbe.T.Examples.Cec.Src.ArtBridge

def main (args : List String) : IO Unit := do
  let [hostOut] := args | throw (IO.userError "usage: <host.s>")
  let baseFns := ${BASE_EMIT_MOD}.fns
  let baseHints := ${BASE_EMIT_MOD}.hints
  let (baseDirs, _) ← match compileModule $ISA $LEGAL $RABYTES [] [] 0 baseFns baseHints with
    | .ok res => pure res
    | .error e => throw (IO.userError e)
  let arAllFns := hostAriscaFullMod.fns
  let arAllHints :=
    LeanQbe.T.Examples.Arisca.Build.Oracle.${ARCH_DIR}.Hints.hints ++
    LeanQbe.T.Examples.Arisca.Build.Oracle.${ARCH_DIR}.WasmFull.hints
  let keepIdx := (arAllFns.zipIdx).filterMap fun p =>
    if p.1.name != "u64_mul128" then some p.2 else none
  let arFns := arAllFns.filter fun f => f.name != "u64_mul128"
  let arHints := keepIdx.filterMap fun idx => arAllHints[idx]?
  let arExt : List (SigEntry × Nat) :=
    [(("u64_mul128", [i64, i64], [i64, i64]), 0), (wasmGuestExtern.sig, 30720)]
  let (arDirs, _) ← match compileModule $ISA $LEGAL $RABYTES arExt [] 0 arFns arHints with
    | .ok res => pure res
    | .error e => throw (IO.userError s!"arisca compileModule: {e}")
  let tasksH := cec_art_fns.map fun f => Task.spawn fun () =>
    Driver.compileFnFlat $ISA $LEGAL f
  let mut artDirs : Array $ISA.Directive := #[]
  for t in tasksH do
    match t.get with
    | .ok ds => artDirs := artDirs ++ ds.toArray
    | .error e => throw (IO.userError s!"cec_art compileFnFlat failed: {e}")
  let fns := baseFns ++ arFns ++ cec_art_fns
  let dirs := baseDirs ++ arDirs ++ artDirs.toList
  IO.FS.writeFile hostOut (($EMIT_HOST_ASM) ++ "\n.section .note.GNU-stack,\"\",@progbits\n")
LEAN
fi

if [ -n "$WASM_PATH" ]; then
  cat >"$TMP/EmitCecHybGuest.lean" <<LEAN
import LeanQbe.T.Main
import LeanQbe.T.Driver
import LeanQbe.T.TopoSort
import LeanQbe.T.Wasm.Pipeline
$IMPORTS_ARCH

$OPENS
open LeanQbe.T.Wasm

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
    | .ok topoFns => k topoFns

def main (args : List String) : IO Unit := do
  let [wasmPath, guestOut] := args
    | throw (IO.userError "usage: <in.wasm> <guest.s>")
  withTopoGuest wasmPath fun fns => do
    let tasks := fns.map fun f => Task.spawn fun () =>
      Driver.compileFnFlat $ISA $LEGAL f
    let mut gDirs : Array $ISA.Directive := #[]
    for t in tasks do
      match t.get with
      | .ok ds => gDirs := gDirs ++ ds.toArray
      | .error e => throw (IO.userError s!"guest compileFnFlat failed: {e}")
    let dirs := gDirs.toList
    IO.FS.writeFile guestOut (($EMIT_HOST_ASM) ++ "\n.section .note.GNU-stack,\"\",@progbits\n")
LEAN
  GUEST_ARGS=("$WASM_PATH" "$TMP/cec_hyb_guest.s")
else
  cat >"$TMP/EmitCecHybGuest.lean" <<LEAN
import LeanQbe.T.Main
import LeanQbe.T.Driver
import LeanQbe.T.Examples.Arisca.Build.GuestEmit
import LeanQbe.T.Examples.Arisca.Build.Oracle.${ARCH_DIR}.WasmGuestHints
$IMPORTS_ARCH

$OPENS
open LeanQbe.T.Examples.Arisca.Build

def main (args : List String) : IO Unit := do
  let [guestOut] := args
    | throw (IO.userError "usage: <guest.s>")
  let fns := GuestEmit.fns
  let hints := Oracle.${ARCH_DIR}.WasmGuestHints.hints
  let (dirs, _) ← match compileModule $ISA $LEGAL $RABYTES [] [] 0 fns hints with
    | .ok res => pure res
    | .error e => throw (IO.userError s!"verified guest compileModule failed: {e}")
  IO.FS.writeFile guestOut (($EMIT_HOST_ASM) ++ "\n.section .note.GNU-stack,\"\",@progbits\n")
LEAN
  GUEST_ARGS=("$TMP/cec_hyb_guest.s")
fi

if [ -n "${STAGE_LEAN_PATH:-}" ]; then
  LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-8}" LEAN_PATH="$STAGE_LEAN_PATH" timeout 900 \
    lean --run "$TMP/EmitCecHybHost.lean" "$TMP/cec_hyb_core.s"
  LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-8}" LEAN_PATH="$STAGE_LEAN_PATH" timeout 900 \
    lean --run "$TMP/EmitCecHybGuest.lean" "${GUEST_ARGS[@]}"
else
  LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-8}" timeout 900 \
    lake env lean --run "$TMP/EmitCecHybHost.lean" "$TMP/cec_hyb_core.s"
  LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-8}" timeout 900 \
    lake env lean --run "$TMP/EmitCecHybGuest.lean" "${GUEST_ARGS[@]}"
fi

if [ -n "$SAVE_ASM" ] || [ "$KEEP_ASM" = 1 ] || [ "$DEBUG" = 1 ]; then
  if [ -n "$SAVE_ASM" ]; then
    case "$SAVE_ASM" in /*) ASM_BASE="$SAVE_ASM" ;; *) ASM_BASE="$CALLER_PWD/$SAVE_ASM" ;; esac
  else
    ASM_BASE="${OUTPUT}"
  fi
  mkdir -p "$(dirname "$ASM_BASE")"
  cp "$TMP/cec_hyb_core.s" "${ASM_BASE}.core.s"
  cp "$TMP/cec_hyb_guest.s" "${ASM_BASE}.guest.s"
  echo "== kept assembly: ${ASM_BASE}.core.s + ${ASM_BASE}.guest.s"
fi

echo "== [4/4] $CC: tools/cec/cec_hyb_cli.c + core.s + guest.s -> $OUTPUT =="
timeout 300 "$CC" -std=c99 -O2 -Wall -Wextra -Werror "${CFLAGS_ARCH[@]}" "${CFLAGS_DEBUG[@]}" \
  "$ROOT/tools/cec/cec_hyb_cli.c" "$TMP/cec_hyb_core.s" "$TMP/cec_hyb_guest.s" \
  -o "$TMP/cec_hyb_cli" 2>"$TMP/cc.log" || {
    cat "$TMP/cc.log" >&2
    exit 1
  }
grep -v -e 'SFrame' "$TMP/cc.log" >&2 || true
mkdir -p "$(dirname "$OUTPUT")"
mv "$TMP/cec_hyb_cli" "$OUTPUT"
echo "built $OUTPUT ($ARCH)"
