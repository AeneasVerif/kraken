#!/usr/bin/env bash
# Build native `vibebv_bvp1_cli` binary (and optional `libvibebv_qbe.so`)
# around LeanQbe's verified `Bitblast + Kissat` (`bv_solve_bytes`) and
# verified `Bitblast + WasmFull ARiSCA` (`bv_solve_bytes_arisca`) objects.
#
# Usage:
#   bash tools/vibebv/build_vibebv_cli.sh
#     [--arch x64|arm64] [--no-arisca] [--rebuild-objs]
#     [-o <output_bin>] [--shared <output_so>]
#
# Defaults:
#   --arch inferred from `uname -m` (or x64)
#   -o /tmp/vibebv_bvp1_cli[-arm64]
#
# Lowers the verified IR modules via scalar `Driver.compileFnFlatWith`
# (`Rega.lowerFlatFn`) and emits ELF64 relocatable objects via LeanQbe's
# verified assembler (`AsmV2.lowerDirectives` + `AsmV2.emitElf64`), localizing
# internal symbols with `objcopy --keep-global-symbol` and linking with
# `tools/vibebv/vibebv_bvp1_cli.c` without writing binaries into the repo.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
CALLER_PWD="$PWD"
ARCH=""
OUTPUT=""
SHARED_OUT=""
NO_ARISCA=0
REBUILD_OBJS=0

usage() {
  echo "usage: bash tools/vibebv/build_vibebv_cli.sh" \
    "[--arch x64|arm64] [--no-arisca] [--rebuild-objs]" \
    "[-o <output_bin>] [--shared <output_so>]"
}

while [ $# -gt 0 ]; do
  case "$1" in
    --arch|-o|--shared)
      [ $# -ge 2 ] || { echo "ERROR: $1 requires an argument" >&2; usage >&2; exit 2; }
      case "$1" in
        --arch) ARCH="$2" ;;
        -o) OUTPUT="$2" ;;
        --shared) SHARED_OUT="$2" ;;
      esac
      shift 2 ;;
    --no-arisca) NO_ARISCA=1; shift ;;
    --rebuild-objs) REBUILD_OBJS=1; shift ;;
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

OUTPUT="${OUTPUT:-/tmp/vibebv_bvp1_cli$SUFFIX}"
case "$OUTPUT" in /*) ;; *) OUTPUT="$CALLER_PWD/$OUTPUT" ;; esac

if [ -n "$SHARED_OUT" ]; then
  case "$SHARED_OUT" in /*) ;; *) SHARED_OUT="$CALLER_PWD/$SHARED_OUT" ;; esac
fi

if [ "$ARCH" = x64 ]; then
  CC="${CC:-gcc}"
  OBJCOPY="${OBJCOPY:-objcopy}"
  ISA_MOD="LeanQbe.T.Amd64.ScalarTarg"
  ELF_MOD="LeanQbe.T.Amd64.AsmV2.ElfLower"
  ISA_EXPR="LeanQbe.T.Amd64.x64ScalarIsa"
  LEGAL_EXPR="LeanQbe.T.Amd64.x64ScalarLegalTarget"
  LOWER_NS="LeanQbe.T.Amd64.AsmV2"
else
  if [ "$(uname -m)" = aarch64 ]; then
    CC="${CC:-gcc}"
    OBJCOPY="${OBJCOPY:-objcopy}"
  else
    CC="${CC:-aarch64-linux-gnu-gcc}"
    OBJCOPY="${OBJCOPY:-aarch64-linux-gnu-objcopy}"
  fi
  ISA_MOD="LeanQbe.T.Arm64.Isa"
  ELF_MOD="LeanQbe.T.Arm64.AsmV2.ElfLower"
  ISA_EXPR="LeanQbe.T.Arm64.armIsa"
  LEGAL_EXPR="LeanQbe.T.Arm64.armLegalTarget"
  LOWER_NS="LeanQbe.T.Arm64.AsmV2"
fi

command -v "$CC" >/dev/null || {
  echo "ERROR: C compiler '$CC' not found (set CC=...)" >&2
  exit 1
}
command -v "$OBJCOPY" >/dev/null || {
  echo "ERROR: objcopy '$OBJCOPY' not found (set OBJCOPY=...)" >&2
  exit 1
}

BUILD_MODS=(
  LeanQbe.T.Driver
  LeanQbe.T.Asm.Elf64
  "$ISA_MOD"
  "$ELF_MOD"
  LeanQbe.T.Examples.Kissat.Src.Full
  LeanQbe.T.Examples.Kissat.Build.Inl.Full
  LeanQbe.T.Examples.Bitblast.Src.Split
)
if [ "$NO_ARISCA" -eq 0 ]; then
  BUILD_MODS+=(
    LeanQbe.T.Examples.Bitblast.Src.ArtSolver
    LeanQbe.T.Examples.Arisca.Build.GuestEmit
  )
fi

TMP="$(mktemp -d "${TMPDIR:-/tmp}/vibebv-cli-build.XXXXXX")"
trap 'rm -rf "$TMP"' EXIT
cd "$ROOT"

IR_FP="$(
  {
    echo "arch=$ARCH no_arisca=$NO_ARISCA v=1"
    git rev-parse \
      HEAD:LeanQbe/T/Examples/Bitblast \
      HEAD:LeanQbe/T/Examples/Kissat \
      HEAD:LeanQbe/T/Examples/Arisca 2>/dev/null || echo "nogit"
  } | sha256sum | cut -c1-12
)"
OBJ_CACHE="${TMPDIR:-/tmp}/vibebv-objs-$(id -u)-${ARCH}-${IR_FP}"

HAVE_CACHED_OBJS=0
if [ "$REBUILD_OBJS" -eq 0 ] && [ -f "$OBJ_CACHE/kissat_solver.o" ]; then
  if [ "$NO_ARISCA" -eq 1 ] || \
     { [ -f "$OBJ_CACHE/arisca_host.o" ] && [ -f "$OBJ_CACHE/arisca_guest.o" ]; }; then
    HAVE_CACHED_OBJS=1
  fi
fi

if [ "$HAVE_CACHED_OBJS" -eq 1 ]; then
  echo "== [1-2/3] Reusing cached verified .o files ($OBJ_CACHE) =="
else
  if [ -z "${STAGE_LEAN_PATH:-}" ]; then
    echo "== [1/3] build_bounded Bitblast+Kissat$([ "$NO_ARISCA" -eq 0 ] && echo "+ARiSCA" || true) ($ARCH_DIR) =="
    "$ROOT/scripts/build_bounded.sh" -j 2 -m 12G -t 900 --wfail "${BUILD_MODS[@]}"
  else
    echo "== [1/3] Using prebuilt STAGE_LEAN_PATH=$STAGE_LEAN_PATH =="
  fi

  echo "== [2/3] emit verified ELF64 object(s) ($ARCH) =="
  if [ "$NO_ARISCA" -eq 0 ]; then
    cat >"$TMP/EmitVibeBv.lean" <<LEAN
import LeanQbe.T.Driver
import LeanQbe.T.Asm.Elf64
import $ISA_MOD
import $ELF_MOD
import LeanQbe.T.Examples.Kissat.Src.Full
import LeanQbe.T.Examples.Kissat.Build.Inl.Full
import LeanQbe.T.Examples.Bitblast.Src.Split
import LeanQbe.T.Examples.Bitblast.Src.ArtSolver
import LeanQbe.T.Examples.Arisca.Build.GuestEmit

set_option autoImplicit false

open LeanQbe.T

private def emitObj (tag outPath : String) (fns : List Fn)
    (exports : List String) (onlyReloc? : Option String) : IO Unit := do
  let cfg : OptConfig := { copyWiden := false }
  let tasks := fns.map fun f =>
    Task.spawn fun () => Driver.compileFnFlatWith cfg ($ISA_EXPR) ($LEGAL_EXPR) f
  let mut dirArr : Array ($ISA_EXPR).Directive := #[]
  for t in tasks do
    match t.get with
    | .ok ds => dirArr := dirArr ++ ds.toArray
    | .error e => throw (IO.userError s!"{tag} compileFnFlat: {e}")
  let lm ← match ${LOWER_NS}.lowerDirectives (fns.map (·.name)) dirArr.toList false true with
    | .ok m => pure m
    | .error e => throw (IO.userError s!"{tag} lowerDirectives: {e}")
  match onlyReloc? with
  | none =>
    if !lm.relocs.isEmpty then
      throw (IO.userError s!"{tag}: expected 0 relocs, got {lm.relocs.length}")
  | some sym =>
    let bad := lm.relocs.filter (·.sym != sym)
    if lm.relocs.isEmpty || !bad.isEmpty then
      throw (IO.userError s!"{tag}: unexpected relocs {lm.relocs.map (·.sym)}")
  let elf ← match ${LOWER_NS}.emitElf64 lm (some exports) with
    | .ok bs => pure bs
    | .error e => throw (IO.userError s!"{tag} emitElf64: {e}")
  IO.FS.writeBinFile outPath elf

def main (args : List String) : IO Unit := do
  let [kOut, aOut, gOut] := args | throw (IO.userError "usage: <kissat.o> <arisca.o> <guest.o>")
  let kFns :=
    (LeanQbe.T.Examples.Kissat.Src.Full.kissatModule.inlinePlan
      LeanQbe.T.Examples.Kissat.Build.Inl.Full.fullPlan).fns ++
    LeanQbe.T.Examples.Bitblast.Src.Split.bbCoreFns ++
    [LeanQbe.T.Examples.Bitblast.Src.Split.bvSolveBytesFn]
  emitObj "kissat" kOut kFns ["bv_solve_bytes"] none
  emitObj "arisca_host" aOut
    LeanQbe.T.Examples.Bitblast.Src.ArtSolver.baHostFns
    ["bv_solve_bytes_arisca", "arisca_check_bytes"] (some "arisca_wasm_solve_aig")
  emitObj "arisca_guest" gOut
    LeanQbe.T.Examples.Arisca.Build.GuestEmit.fns
    ["arisca_wasm_solve_aig"] none
LEAN
    EMIT_ARGS=("$TMP/kissat_solver.o" "$TMP/arisca_host.o" "$TMP/arisca_guest.o")
  else
    cat >"$TMP/EmitVibeBv.lean" <<LEAN
import LeanQbe.T.Driver
import LeanQbe.T.Asm.Elf64
import $ISA_MOD
import $ELF_MOD
import LeanQbe.T.Examples.Kissat.Src.Full
import LeanQbe.T.Examples.Kissat.Build.Inl.Full
import LeanQbe.T.Examples.Bitblast.Src.Split

set_option autoImplicit false

open LeanQbe.T

def main (args : List String) : IO Unit := do
  let [kOut] := args | throw (IO.userError "usage: <kissat.o>")
  let cfg : OptConfig := { copyWiden := false }
  let fns :=
    (LeanQbe.T.Examples.Kissat.Src.Full.kissatModule.inlinePlan
      LeanQbe.T.Examples.Kissat.Build.Inl.Full.fullPlan).fns ++
    LeanQbe.T.Examples.Bitblast.Src.Split.bbCoreFns ++
    [LeanQbe.T.Examples.Bitblast.Src.Split.bvSolveBytesFn]
  let tasks := fns.map fun f =>
    Task.spawn fun () => Driver.compileFnFlatWith cfg ($ISA_EXPR) ($LEGAL_EXPR) f
  let mut dirArr : Array ($ISA_EXPR).Directive := #[]
  for t in tasks do
    match t.get with
    | .ok ds => dirArr := dirArr ++ ds.toArray
    | .error e => throw (IO.userError s!"kissat compileFnFlat: {e}")
  let lm ← match ${LOWER_NS}.lowerDirectives (fns.map (·.name)) dirArr.toList false true with
    | .ok m => pure m
    | .error e => throw (IO.userError s!"kissat lowerDirectives: {e}")
  if !lm.relocs.isEmpty then
    throw (IO.userError s!"kissat: expected 0 relocs, got {lm.relocs.length}")
  let elf ← match ${LOWER_NS}.emitElf64 lm (some ["bv_solve_bytes"]) with
    | .ok bs => pure bs
    | .error e => throw (IO.userError s!"kissat emitElf64: {e}")
  IO.FS.writeBinFile kOut elf
LEAN
    EMIT_ARGS=("$TMP/kissat_solver.o")
  fi

  if [ -n "${STAGE_LEAN_PATH:-}" ]; then
    LEAN_PATH="$STAGE_LEAN_PATH" timeout 600 lean --run "$TMP/EmitVibeBv.lean" "${EMIT_ARGS[@]}"
  else
    LEAN_NUM_THREADS=4 timeout 600 lake env lean --run "$TMP/EmitVibeBv.lean" "${EMIT_ARGS[@]}"
  fi

  "$OBJCOPY" --keep-global-symbol=bv_solve_bytes "$TMP/kissat_solver.o"
  if [ "$NO_ARISCA" -eq 0 ]; then
    "$OBJCOPY" \
      --keep-global-symbol=bv_solve_bytes_arisca \
      --keep-global-symbol=arisca_check_bytes \
      "$TMP/arisca_host.o"
    "$OBJCOPY" --keep-global-symbol=arisca_wasm_solve_aig "$TMP/arisca_guest.o"
  fi

  mkdir -p "$OBJ_CACHE"
  cp -f "$TMP/kissat_solver.o" "$OBJ_CACHE/kissat_solver.o.tmp.$$"
  mv -f "$OBJ_CACHE/kissat_solver.o.tmp.$$" "$OBJ_CACHE/kissat_solver.o"
  if [ "$NO_ARISCA" -eq 0 ]; then
    cp -f "$TMP/arisca_host.o" "$OBJ_CACHE/arisca_host.o.tmp.$$"
    mv -f "$OBJ_CACHE/arisca_host.o.tmp.$$" "$OBJ_CACHE/arisca_host.o"
    cp -f "$TMP/arisca_guest.o" "$OBJ_CACHE/arisca_guest.o.tmp.$$"
    mv -f "$OBJ_CACHE/arisca_guest.o.tmp.$$" "$OBJ_CACHE/arisca_guest.o"
  fi
fi

if [ "$NO_ARISCA" -eq 0 ]; then
  OBJS=("$OBJ_CACHE/kissat_solver.o" "$OBJ_CACHE/arisca_host.o" "$OBJ_CACHE/arisca_guest.o")
  C_DEFS=()
else
  OBJS=("$OBJ_CACHE/kissat_solver.o")
  C_DEFS=(-DVIBEBV_NO_ARISCA)
fi

echo "== [3/3] $CC: vibebv_bvp1_cli.c + verified .o -> $OUTPUT =="
timeout 300 "$CC" -std=c99 -O2 -Wall -Wextra -Werror "${C_DEFS[@]}" \
  "$ROOT/tools/vibebv/vibebv_bvp1_cli.c" "${OBJS[@]}" -o "$TMP/vibebv_bvp1_cli"
mkdir -p "$(dirname "$OUTPUT")"
mv "$TMP/vibebv_bvp1_cli" "$OUTPUT"
echo "built $OUTPUT ($ARCH)"

if [ -n "$SHARED_OUT" ]; then
  echo "== [3b/3] $CC -shared: libvibebv_qbe -> $SHARED_OUT =="
  timeout 300 "$CC" -std=c99 -O2 -fPIC -shared -Wl,-Bsymbolic \
    -Wall -Wextra -Werror -DVIBEBV_SHARED_LIB "${C_DEFS[@]}" \
    "$ROOT/tools/vibebv/vibebv_bvp1_cli.c" "${OBJS[@]}" -o "$TMP/libvibebv_qbe.so"
  mkdir -p "$(dirname "$SHARED_OUT")"
  mv "$TMP/libvibebv_qbe.so" "$SHARED_OUT"
  echo "built $SHARED_OUT ($ARCH)"
fi
