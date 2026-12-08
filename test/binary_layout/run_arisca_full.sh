#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
cd "$ROOT"
# shellcheck source=scripts/common.sh
source "$ROOT/scripts/common.sh"

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/leanqbe-arisca-full-layout.XXXXXX")"
BG_PIDS=()
cleanup_arisca_full() {
  local p
  for p in "${BG_PIDS[@]:-}"; do
    if [ -n "$p" ] && kill -0 "$p" 2>/dev/null; then
      kill "$p" 2>/dev/null || true
    fi
  done
  rm -rf "$TMP_DIR"
}
trap cleanup_arisca_full EXIT

WASM_PATH="${ARISCA_WASM_PATH:-}"
WASM_DIR="${ARISCA_WASM_DIR:-$TMP_DIR/wasm}"
USE_WASM=0
if [ -n "$WASM_PATH" ] || [ "${ARISCA_USE_WASM:-0}" = "1" ]; then
  USE_WASM=1
  WASM_PATH="${WASM_PATH:-$WASM_DIR/arisca_certgen_cpp.wasm}"
fi

RUN_SCOPE=()
build_cgroup_cmd RUN_SCOPE 24G "" leanqbe-builds.slice -- \
  env LAKE_JOBS=4 LEAN_NUM_THREADS=4 \
  LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true

GUEST_BUILD_MODS=(
  LeanQbe.T.Main
  LeanQbe.T.Examples.Arisca.Build.GuestEmit
  LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64.WasmGuestHints
  LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmGuestHints
)
if [ "$USE_WASM" -eq 1 ]; then
  GUEST_BUILD_MODS+=(LeanQbe.T.TopoSort LeanQbe.T.Wasm.Pipeline)
fi

echo "[1/5] Building BinaryLayout, MainCertBinaryHost, GuestEmit, and AriscaCertWasmFull..."
if [ "${SKIP_BUILD:-0}" != "1" ]; then
  timeout 600 "${RUN_SCOPE[@]}" lake build --wfail \
    LeanQbe.T.BinaryLayout \
    LeanQbe.T.BinaryLayoutElab \
    LeanQbe.T.Amd64.BinaryLayout \
    LeanQbe.T.Arm64.BinaryLayout \
    LeanQbe.T.MainCertBinaryHost \
    LeanQbe.T.Driver \
    LeanQbe.T.Amd64.PrintATTAlign \
    LeanQbe.T.Amd64.Isa \
    LeanQbe.T.Amd64.Targ \
    LeanQbe.T.Arm64.Isa \
    LeanQbe.T.Arm64.Targ \
    LeanQbe.T.Amd64.AriscaCertWasmFull \
    LeanQbe.T.Amd64.AriscaCertWasmGuest \
    LeanQbe.T.Arm64.AriscaCertWasmFull \
    LeanQbe.T.Arm64.AriscaCertWasmGuest \
    LeanQbe.T.Examples.Arisca.WasmFull.Module \
    "${GUEST_BUILD_MODS[@]}" \
    Kraken.X64.PrintATT \
    Kraken.AArch64.Print
else
  echo "SKIP_BUILD=1: skipping lake build AriscaCertWasmFull targets"
fi

if [ "$USE_WASM" -eq 1 ]; then
  echo "[2/5] Dynamic Wasm override enabled: locating/building $WASM_PATH..."
  if [ ! -f "$WASM_PATH" ]; then
    timeout 120 python3 -B LeanQbe/T/Examples/Arisca/WasmGuestFull/build_wasm.py \
      --out-dir "$(dirname "$WASM_PATH")"
  fi
else
  echo "[2/5] Using verified 310-fn GuestEmit + Oracle.{Amd64,Arm64}.WasmGuestHints..."
fi

gnu_stack_helper() {
  cat <<'EOF'
private def gnuStackNote : String :=
  "\n.section .note.GNU-stack,\"\",@progbits\n"
EOF
}

write_topo_helpers() {
  cat <<'EOF'
private def withTopoGuest (wasmPath : String) (k : List Fn → IO Unit) : IO Unit := do
  let bs ← IO.FS.readBinFile wasmPath
  let cfg : WNormConfig := { maxParams := 4, resetSpOnExportedEntry := true }
  match decodeNormalizeAndLowerWasm cfg bs with
  | .error e => throw (IO.userError s!"decodeNormalizeAndLowerWasm failed: {e}")
  | .ok (wm, mod) =>
    if wm.funcs.length == 0 || wm.funcs.length != mod.fns.length ||
        wm.funcs.length > 770 || !wm.funcs.any (·.name == "arisca_wasm_solve_aig") then
      throw (IO.userError s!"unexpected guest shape: wm={wm.funcs.length}, mod={mod.fns.length}")
    match topoSortFns mod.fns with
    | .error e => throw (IO.userError e)
    | .ok topoFns =>
      let topoMod : Module := { mod with fns := topoFns }
      if !topoMod.checkAcyclic then
        throw (IO.userError "topological guest failed Module.checkAcyclic")
      k topoFns
EOF
  gnu_stack_helper
}

echo "[3/5] Emitting host (47 fns) + verified 310-fn guest assembly for x86-64..."
if [ "$USE_WASM" -eq 1 ]; then
  {
    cat <<'EOF'
import LeanQbe.T.Driver
import LeanQbe.T.TopoSort
import LeanQbe.T.Wasm.Pipeline
import LeanQbe.T.Amd64.Isa
import LeanQbe.T.Amd64.PrintATTAlign
import LeanQbe.T.Examples.Arisca.WasmFull.Module

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Amd64
open LeanQbe.T.Examples.Arisca.WasmFull
EOF
    write_topo_helpers
    cat <<EOF

def main : IO Unit := do
  match Driver.compileFns x64Isa x64LegalTarget hostAriscaFullMod.fns with
  | .error e => throw (IO.userError s!"x64 host compileFns failed: {e}")
  | .ok dirs =>
    let asm := Driver.emitAsm (I := x64Isa) toATTAligned hostAriscaFullMod.fns dirs
    IO.FS.writeFile "$TMP_DIR/host_x64.s" (asm ++ gnuStackNote)
  withTopoGuest "$WASM_PATH" fun topoFns => do
    let tasks := topoFns.map fun f => Task.spawn fun () =>
      Driver.compileFns x64Isa x64LegalTarget [f]
    let mut gDirs : List x64Isa.Directive := []
    for t in tasks do
      match t.get with
      | .ok ds => gDirs := gDirs ++ ds
      | .error e => throw (IO.userError s!"x64 guest compileFns failed: {e}")
    let gAsm := Driver.emitAsm (I := x64Isa) toATTAligned topoFns gDirs
    IO.FS.writeFile "$TMP_DIR/guest_x64.s" (gAsm ++ gnuStackNote)
    IO.println s!"x64 dynamic wasm guest compiled: {topoFns.length} fns ({gDirs.length} dirs)"
EOF
  } > "$TMP_DIR/emit_x64.lean"
else
  {
    cat <<'EOF'
import LeanQbe.T.Main
import LeanQbe.T.Driver
import LeanQbe.T.Amd64.Isa
import LeanQbe.T.Amd64.Targ
import LeanQbe.T.Amd64.PrintATTAlign
import LeanQbe.T.Examples.Arisca.WasmFull.Module
import LeanQbe.T.Examples.Arisca.Build.GuestEmit
import LeanQbe.T.Examples.Arisca.Build.Oracle.Amd64.WasmGuestHints

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.Arisca.WasmFull
open LeanQbe.T.Examples.Arisca.Build
EOF
    gnu_stack_helper
    cat <<EOF

def main : IO Unit := do
  match Driver.compileFns x64Isa x64LegalTarget hostAriscaFullMod.fns with
  | .error e => throw (IO.userError s!"x64 host compileFns failed: {e}")
  | .ok dirs =>
    let asm := Driver.emitAsm (I := x64Isa) toATTAligned hostAriscaFullMod.fns dirs
    IO.FS.writeFile "$TMP_DIR/host_x64.s" (asm ++ gnuStackNote)
  match compileModule x64Isa x64LegalTarget x64Target.frame.raBytes [] [] 0
      GuestEmit.fns Oracle.Amd64.WasmGuestHints.hints with
  | .error e => throw (IO.userError s!"x64 verified guest compileModule failed: {e}")
  | .ok (gDirs, _) =>
    let gAsm := Driver.emitAsm (I := x64Isa) toATTAligned GuestEmit.fns gDirs
    IO.FS.writeFile "$TMP_DIR/guest_x64.s" (gAsm ++ gnuStackNote)
    IO.println s!"x64 verified guest compiled: {GuestEmit.fns.length}/310 fns ({gDirs.length} dirs)"
EOF
  } > "$TMP_DIR/emit_x64.lean"
fi
timeout 300 "${RUN_SCOPE[@]}" lake env lean --run "$TMP_DIR/emit_x64.lean" >"$TMP_DIR/emit_x64.log" 2>&1 &
pid_emit_x64=$!
BG_PIDS+=("$pid_emit_x64")

HAS_AARCH64_GCC=0
pid_emit_arm64=""
if command -v aarch64-linux-gnu-gcc >/dev/null 2>&1; then
  HAS_AARCH64_GCC=1
  if [ "$USE_WASM" -eq 1 ]; then
    {
      cat <<'EOF'
import LeanQbe.T.Driver
import LeanQbe.T.TopoSort
import LeanQbe.T.Wasm.Pipeline
import LeanQbe.T.Arm64.Isa
import LeanQbe.T.Examples.Arisca.WasmFull.Module
import Kraken.AArch64.Print

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Arm64
open LeanQbe.T.Examples.Arisca.WasmFull
EOF
      write_topo_helpers
      cat <<EOF

def main : IO Unit := do
  match Driver.compileFns armIsa armLegalTarget hostAriscaFullMod.fns with
  | .error e => throw (IO.userError s!"arm64 host compileFns failed: {e}")
  | .ok dirs =>
    let asm := Driver.emitAsm (I := armIsa) Kraken.AArch64.print hostAriscaFullMod.fns dirs
    IO.FS.writeFile "$TMP_DIR/host_arm64.s" (asm ++ gnuStackNote)
  withTopoGuest "$WASM_PATH" fun topoFns => do
    let tasks := topoFns.map fun f => Task.spawn fun () =>
      Driver.compileFns armIsa armLegalTarget [f]
    let mut gDirs : List armIsa.Directive := []
    for t in tasks do
      match t.get with
      | .ok ds => gDirs := gDirs ++ ds
      | .error e => throw (IO.userError s!"arm64 guest compileFns failed: {e}")
    let gAsm := Driver.emitAsm (I := armIsa) Kraken.AArch64.print topoFns gDirs
    IO.FS.writeFile "$TMP_DIR/guest_arm64.s" (gAsm ++ gnuStackNote)
    IO.println s!"arm64 dynamic wasm guest compiled: {topoFns.length} fns ({gDirs.length} dirs)"
EOF
    } > "$TMP_DIR/emit_arm64.lean"
  else
    {
      cat <<'EOF'
import LeanQbe.T.Main
import LeanQbe.T.Driver
import LeanQbe.T.Arm64.Isa
import LeanQbe.T.Arm64.Targ
import LeanQbe.T.Examples.Arisca.WasmFull.Module
import LeanQbe.T.Examples.Arisca.Build.GuestEmit
import LeanQbe.T.Examples.Arisca.Build.Oracle.Arm64.WasmGuestHints
import Kraken.AArch64.Print

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.Arisca.WasmFull
open LeanQbe.T.Examples.Arisca.Build
EOF
      gnu_stack_helper
      cat <<EOF

def main : IO Unit := do
  match Driver.compileFns armIsa armLegalTarget hostAriscaFullMod.fns with
  | .error e => throw (IO.userError s!"arm64 host compileFns failed: {e}")
  | .ok dirs =>
    let asm := Driver.emitAsm (I := armIsa) Kraken.AArch64.print hostAriscaFullMod.fns dirs
    IO.FS.writeFile "$TMP_DIR/host_arm64.s" (asm ++ gnuStackNote)
  match compileModule armIsa armLegalTarget armTarget.frame.raBytes [] [] 0
      GuestEmit.fns Oracle.Arm64.WasmGuestHints.hints with
  | .error e => throw (IO.userError s!"arm64 verified guest compileModule failed: {e}")
  | .ok (gDirs, _) =>
    let gAsm := Driver.emitAsm (I := armIsa) Kraken.AArch64.print GuestEmit.fns gDirs
    IO.FS.writeFile "$TMP_DIR/guest_arm64.s" (gAsm ++ gnuStackNote)
    IO.println s!"arm64 verified guest compiled: {GuestEmit.fns.length}/310 fns ({gDirs.length} dirs)"
EOF
    } > "$TMP_DIR/emit_arm64.lean"
  fi
  timeout 300 "${RUN_SCOPE[@]}" lake env lean --run "$TMP_DIR/emit_arm64.lean" >"$TMP_DIR/emit_arm64.log" 2>&1 &
  pid_emit_arm64=$!
  BG_PIDS+=("$pid_emit_arm64")
fi

rc_emit_x64=0; wait "$pid_emit_x64" || rc_emit_x64=$?
[ -s "$TMP_DIR/emit_x64.log" ] && cat "$TMP_DIR/emit_x64.log"
[ "$rc_emit_x64" -eq 0 ] || exit "$rc_emit_x64"

echo "[4/5] Linking live x86-64 .so (TEXTREL=0, noexecstack) and auditing via binary_layout_x64!..."
SO_X64="$TMP_DIR/libarisca_wasm_full_x64.so"
cc -shared -fPIC -Wl,-z,noexecstack -Wl,-Bsymbolic -o "$SO_X64" "$TMP_DIR/host_x64.s" "$TMP_DIR/guest_x64.s"

if readelf -d "$SO_X64" | grep -q TEXTREL; then
  echo "FAIL: TEXTREL found in $SO_X64" >&2
  exit 1
fi
if objdump -d "$SO_X64" | grep -qE '<(wasm_fn_|arisca_wasm_|arisca_full_|arisca_check_).*@plt>'; then
  echo "FAIL: PLT calls found for internal symbols in $SO_X64" >&2
  exit 1
fi
NM_X64="$(nm -D "$SO_X64")"
for sym in arisca_full_solve_and_check_aig arisca_full_solve_and_check_bytes arisca_check_aig arisca_wasm_solve_aig; do
  if ! grep -qE " T ${sym}$" <<<"$NM_X64"; then
    echo "FAIL: missing exported symbol ${sym} in $SO_X64" >&2
    exit 1
  fi
done

cat > "$TMP_DIR/verify_x64.lean" <<EOF
import LeanQbe.T.BinaryLayout
import LeanQbe.T.BinaryLayoutElab
import LeanQbe.T.Amd64.BinaryLayout
import LeanQbe.T.MainCertBinaryHost
import LeanQbe.T.Amd64.AriscaCertWasmFull
import LeanQbe.T.Amd64.AriscaCertWasmGuest

set_option autoImplicit false

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Amd64 LeanQbe.T.Amd64.AriscaCertWasmFull
open LeanQbe.T.Amd64.AriscaCertWasmGuest
open LeanQbe.T.Examples.Arisca.WasmFull
open Kraken

private noncomputable abbrev ariscaFullX64Prog : _root_.Program :=
  ariscaX64WasmFullCert.code

binary_layout_x64! ariscaFullX64So "$SO_X64" for ariscaFullX64Prog
  (absorbPadding := true) (interiorPadding := true)
  (labels := false) (compileDefs := false)

theorem ariscaFullX64So_vma_nonzero : ariscaFullX64SoStart ≠ 0 := by decide

theorem ariscaFullX64So_labelsUnique : @Host.LabelsUnique ariscaFullX64SoHost :=
  ariscaX64WasmFullCert.labelsUnique_of_prog ariscaFullX64SoHost ariscaFullX64SoHost_prog

theorem ariscaFullX64So_infix :
    ariscaFullX64Prog.IsInfixAt (@Host.prog ariscaFullX64SoHost) 0 :=
  ariscaX64WasmFullCert.code_infix_of_prog ariscaFullX64SoHost ariscaFullX64SoHost_prog

section
attribute [local instance] ariscaFullX64SoLayout ariscaFullX64SoHost

theorem ariscaFullX64So_linked_fnSpec
    {maxBG : Nat} {cfg : WNormConfig} {bs : ByteArray} {wm : WModule} {qm topoMod : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = .ok (wm, qm))
    (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hname : wf.name = "arisca_wasm_solve_aig")
    (hmem : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (hmemTopo : lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCertScc x64Target x64Layout x64LegalTarget x64LabelClean
      topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = .acyc cc)
    (hbound : guestCert.bound "arisca_wasm_solve_aig" ≤ wasmGuestStackBoundX64)
    (k_g : Nat) (hc_g : guestCert.code.IsInfixAt Host.prog k_g) :
    (x64Target.Defined ariscaFullX64SoHost "arisca_full_solve_and_check_aig" ∧
      x64Target.FnSpec ariscaFullX64SoHost "arisca_full_solve_and_check_aig"
        ariscaFullSolveAndCheckAigSpec
        (ariscaX64WasmFullCert.bound "arisca_full_solve_and_check_aig") 0) ∧
    (x64Target.Defined ariscaFullX64SoHost "arisca_full_solve_and_check_bytes" ∧
      x64Target.FnSpec ariscaFullX64SoHost "arisca_full_solve_and_check_bytes"
        ariscaFullSolveAndCheckBytesSpec
        (ariscaX64WasmFullCert.bound "arisca_full_solve_and_check_bytes") 0) :=
  ariscaX64WasmFull_linked_certScc_fnSpec hdec haux hsub hwf hname hmem hft hmemTopo guestCert hacyc
    hbound k_g 0 hc_g ariscaFullX64So_infix ariscaFullX64So_labelsUnique

theorem ariscaFullX64So_guest_linked_fnSpec (k_g : Nat)
    (hc_g : guestX64CertScc.code.IsInfixAt Host.prog k_g) :
    (x64Target.Defined ariscaFullX64SoHost "arisca_full_solve_and_check_aig" ∧
      x64Target.FnSpec ariscaFullX64SoHost "arisca_full_solve_and_check_aig"
        ariscaFullSolveAndCheckAigSpec
        (ariscaX64WasmFullCert.bound "arisca_full_solve_and_check_aig") 0) ∧
    (x64Target.Defined ariscaFullX64SoHost "arisca_full_solve_and_check_bytes" ∧
      x64Target.FnSpec ariscaFullX64SoHost "arisca_full_solve_and_check_bytes"
        ariscaFullSolveAndCheckBytesSpec
        (ariscaX64WasmFullCert.bound "arisca_full_solve_and_check_bytes") 0) :=
  ariscaX64WasmGuest_linked_fnSpec k_g 0 hc_g ariscaFullX64So_infix ariscaFullX64So_labelsUnique

end

/--
info: 'ariscaFullX64So_labelsUnique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ariscaFullX64So_labelsUnique

/--
info: 'ariscaFullX64So_linked_fnSpec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ariscaFullX64So_linked_fnSpec

/--
info: 'ariscaFullX64So_guest_linked_fnSpec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ariscaFullX64So_guest_linked_fnSpec
EOF
timeout 180 "${RUN_SCOPE[@]}" lake env lean "$TMP_DIR/verify_x64.lean" >"$TMP_DIR/verify_x64.log" 2>&1 &
pid_vx64=$!
BG_PIDS+=("$pid_vx64")

pid_varm64=""
if [ "$HAS_AARCH64_GCC" -eq 1 ]; then
  rc_emit_arm64=0; wait "$pid_emit_arm64" || rc_emit_arm64=$?
  [ -s "$TMP_DIR/emit_arm64.log" ] && cat "$TMP_DIR/emit_arm64.log"
  [ "$rc_emit_arm64" -eq 0 ] || exit "$rc_emit_arm64"

  SO_ARM64="$TMP_DIR/libarisca_wasm_full_arm64.so"
  aarch64-linux-gnu-gcc -shared -fPIC -Wl,-z,noexecstack -Wl,-Bsymbolic -o "$SO_ARM64" \
    "$TMP_DIR/host_arm64.s" "$TMP_DIR/guest_arm64.s" 2>&1 | { grep -v -e 'SFrame' || true; } >"$TMP_DIR/arm64_link.log"
  if readelf -d "$SO_ARM64" | grep -q TEXTREL; then
    echo "FAIL: TEXTREL found in $SO_ARM64" >&2
    exit 1
  fi
  if command -v aarch64-linux-gnu-objdump >/dev/null 2>&1; then
    if aarch64-linux-gnu-objdump -d "$SO_ARM64" | grep -qE '<(wasm_fn_|arisca_wasm_|arisca_full_|arisca_check_).*@plt>'; then
      echo "FAIL: PLT calls found for internal symbols in $SO_ARM64" >&2
      exit 1
    fi
  fi
  cat > "$TMP_DIR/verify_arm64.lean" <<EOF
import LeanQbe.T.BinaryLayout
import LeanQbe.T.BinaryLayoutElab
import LeanQbe.T.Arm64.BinaryLayout
import LeanQbe.T.MainCertBinaryHost
import LeanQbe.T.Arm64.AriscaCertWasmFull
import LeanQbe.T.Arm64.AriscaCertWasmGuest

set_option autoImplicit false

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Arm64 LeanQbe.T.Arm64.AriscaCertWasmFull
open LeanQbe.T.Arm64.AriscaCertWasmGuest
open LeanQbe.T.Examples.Arisca.WasmFull
open Kraken

private noncomputable abbrev ariscaFullArm64Prog : _root_.Program :=
  ariscaArm64WasmFullCert.code

binary_layout_arm64! ariscaFullArm64So "$SO_ARM64" for ariscaFullArm64Prog
  (absorbPadding := true) (interiorPadding := true)
  (labels := false) (compileDefs := false)

theorem ariscaFullArm64So_vma_nonzero : ariscaFullArm64SoStart ≠ 0 := by decide

theorem ariscaFullArm64So_labelsUnique : @Host.LabelsUnique ariscaFullArm64SoHost :=
  ariscaArm64WasmFullCert.labelsUnique_of_prog ariscaFullArm64SoHost ariscaFullArm64SoHost_prog

theorem ariscaFullArm64So_infix :
    ariscaFullArm64Prog.IsInfixAt (@Host.prog ariscaFullArm64SoHost) 0 :=
  ariscaArm64WasmFullCert.code_infix_of_prog ariscaFullArm64SoHost ariscaFullArm64SoHost_prog

section
attribute [local instance] ariscaFullArm64SoLayout ariscaFullArm64SoHost

theorem ariscaFullArm64So_linked_fnSpec
    {maxBG : Nat} {cfg : WNormConfig} {bs : ByteArray} {wm : WModule} {qm topoMod : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = .ok (wm, qm))
    (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hname : wf.name = "arisca_wasm_solve_aig")
    (hmem : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (hmemTopo : lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCertScc armTarget armLayout armLegalTarget armLabelClean
      topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = .acyc cc)
    (hbound : guestCert.bound "arisca_wasm_solve_aig" ≤ wasmGuestStackBoundArm64)
    (k_g : Nat) (hc_g : guestCert.code.IsInfixAt Host.prog k_g) :
    (armTarget.Defined ariscaFullArm64SoHost "arisca_full_solve_and_check_aig" ∧
      armTarget.FnSpec ariscaFullArm64SoHost "arisca_full_solve_and_check_aig"
        ariscaFullSolveAndCheckAigSpec
        (ariscaArm64WasmFullCert.bound "arisca_full_solve_and_check_aig") 0) ∧
    (armTarget.Defined ariscaFullArm64SoHost "arisca_full_solve_and_check_bytes" ∧
      armTarget.FnSpec ariscaFullArm64SoHost "arisca_full_solve_and_check_bytes"
        ariscaFullSolveAndCheckBytesSpec
        (ariscaArm64WasmFullCert.bound "arisca_full_solve_and_check_bytes") 0) :=
  ariscaArm64WasmFull_linked_certScc_fnSpec hdec haux hsub hwf hname hmem hft hmemTopo guestCert
    hacyc hbound k_g 0 hc_g ariscaFullArm64So_infix ariscaFullArm64So_labelsUnique

theorem ariscaFullArm64So_guest_linked_fnSpec (k_g : Nat)
    (hc_g : guestArm64CertScc.code.IsInfixAt Host.prog k_g) :
    (armTarget.Defined ariscaFullArm64SoHost "arisca_full_solve_and_check_aig" ∧
      armTarget.FnSpec ariscaFullArm64SoHost "arisca_full_solve_and_check_aig"
        ariscaFullSolveAndCheckAigSpec
        (ariscaArm64WasmFullCert.bound "arisca_full_solve_and_check_aig") 0) ∧
    (armTarget.Defined ariscaFullArm64SoHost "arisca_full_solve_and_check_bytes" ∧
      armTarget.FnSpec ariscaFullArm64SoHost "arisca_full_solve_and_check_bytes"
        ariscaFullSolveAndCheckBytesSpec
        (ariscaArm64WasmFullCert.bound "arisca_full_solve_and_check_bytes") 0) :=
  ariscaArm64WasmGuest_linked_fnSpec k_g 0 hc_g ariscaFullArm64So_infix ariscaFullArm64So_labelsUnique

end

/--
info: 'ariscaFullArm64So_labelsUnique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ariscaFullArm64So_labelsUnique

/--
info: 'ariscaFullArm64So_linked_fnSpec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ariscaFullArm64So_linked_fnSpec

/--
info: 'ariscaFullArm64So_guest_linked_fnSpec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ariscaFullArm64So_guest_linked_fnSpec
EOF
  timeout 180 "${RUN_SCOPE[@]}" lake env lean "$TMP_DIR/verify_arm64.lean" >"$TMP_DIR/verify_arm64.log" 2>&1 &
  pid_varm64=$!
  BG_PIDS+=("$pid_varm64")
fi

rc_vx64=0; wait "$pid_vx64" || rc_vx64=$?
[ -s "$TMP_DIR/verify_x64.log" ] && cat "$TMP_DIR/verify_x64.log"
[ "$rc_vx64" -eq 0 ] || exit "$rc_vx64"

if [ "$HAS_AARCH64_GCC" -eq 1 ]; then
  echo "[5/5] Emitting, linking live AArch64 .so (TEXTREL=0) and auditing via binary_layout_arm64!..."
  [ -s "$TMP_DIR/arm64_link.log" ] && cat "$TMP_DIR/arm64_link.log"
  rc_varm64=0; wait "$pid_varm64" || rc_varm64=$?
  [ -s "$TMP_DIR/verify_arm64.log" ] && cat "$TMP_DIR/verify_arm64.log"
  [ "$rc_varm64" -eq 0 ] || exit "$rc_varm64"
else
  echo "[5/5] Skipping AArch64 cross-link check (aarch64-linux-gnu-gcc not present)."
fi

echo "PASS: test/binary_layout/run_arisca_full.sh"
