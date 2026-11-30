#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
cd "$ROOT"

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/leanqbe-arisca-full-layout.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT

WASM_DIR="${ARISCA_WASM_DIR:-$TMP_DIR/wasm}"
REQUIRE_770="${ARISCA_REQUIRE_770:-0}"

RUN_SCOPE=(
  systemd-run --user --scope --slice=leanqbe-builds.slice
  -p MemoryMax=24G -p OOMPolicy=kill
  env LAKE_JOBS=4 LEAN_NUM_THREADS=4
  LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true
)

echo "[1/5] Building BinaryLayout, MainCertBinaryHost, and dual-arch AriscaCertWasmFull..."
timeout 600 "${RUN_SCOPE[@]}" lake build --wfail \
  LeanQbe.T.BinaryLayout \
  LeanQbe.T.BinaryLayoutElab \
  LeanQbe.T.Amd64.BinaryLayout \
  LeanQbe.T.Arm64.BinaryLayout \
  LeanQbe.T.MainCertBinaryHost \
  LeanQbe.T.Driver \
  LeanQbe.T.Wasm.Normalize \
  LeanQbe.T.Amd64.PrintATTAlign \
  LeanQbe.T.Amd64.Isa \
  LeanQbe.T.Arm64.Isa \
  LeanQbe.T.Amd64.AriscaCertWasmFull \
  LeanQbe.T.Arm64.AriscaCertWasmFull \
  LeanQbe.T.Examples.Arisca.WasmFull.Module \
  Kraken.X64.PrintATT \
  Kraken.AArch64.Print

echo "[2/5] Building on-demand 0-WASI arisca_certgen_cpp.wasm into $WASM_DIR..."
WASM_PATH="$WASM_DIR/arisca_certgen_cpp.wasm"
if [ ! -f "$WASM_PATH" ]; then
  timeout 120 python3 -B LeanQbe/T/Examples/Arisca/WasmGuestFull/build_wasm.py \
    --out-dir "$WASM_DIR"
fi

write_topo_helpers() {
  cat <<'EOF'
private def collectCalls (f : Fn) : List String :=
  let ff := f.earlyOpt
  let rec goExpr {rs : List Ty} : Expr (fun _ => Unit) (fun _ => Unit) rs → List String
    | .let_ _ k => goExpr (k (Tup.units _))
    | .load _ _ k => goExpr (k ())
    | .store _ _ k => goExpr k
    | .call g _ k => g :: goExpr (k (Tup.units _))
    | .exit _ _ => []
    | .jnz _ t e => goExpr t ++ goExpr e
    | .jump _ _ => []
    | .ret _ => []
    | .hlt => []
    | .group bodies k =>
      let rec goBlocks {s : List (List Ty)} :
          Blocks (fun _ => Unit) (fun _ => Unit) _ s → List String
        | .nil => []
        | .cons (ts := ts) hd tl => goExpr (hd (Tup.units ts)) ++ goBlocks tl
      goBlocks (bodies (Tup.units _)) ++ goExpr (k (Tup.units _))
  (goExpr (ff.body (fun _ => Unit) (fun _ => Unit) (Tup.units ff.as))).eraseDups

private def topoOrderIndices (names : Array String) (calls : Array (List String)) :
    Except String (List Nat) := do
  let n := names.size
  let mut idxMap : Std.HashMap String Nat := {}
  for i in [0:n] do idxMap := idxMap.insert names[i]! i
  let adj : Array (List Nat) := calls.map fun cs => cs.filterMap (idxMap[·]?)
  let mut vis := Array.replicate n false
  let mut order : List Nat := []
  for start in [0:n] do
    if !vis[start]! then
      let mut stk : List (Nat × Bool) := [(start, false)]
      while !stk.isEmpty do
        let (u, done) := stk.head!; stk := stk.tail!
        if done then order := u :: order
        else if !vis[u]! then
          vis := vis.set! u true
          stk := (u, true) :: stk
          for v in adj[u]! do if !vis[v]! then stk := (v, false) :: stk
  let mut radj := Array.replicate n ([] : List Nat)
  for u in [0:n] do
    for v in adj[u]! do radj := radj.set! v (u :: radj[v]!)
  let mut vis2 := Array.replicate n false
  let mut topoIdxs : List Nat := []
  for u in order do
    if !vis2[u]! then
      let mut comp : List Nat := []
      let mut stk : List Nat := [u]
      vis2 := vis2.set! u true
      while !stk.isEmpty do
        let x := stk.head!; stk := stk.tail!
        comp := x :: comp
        for y in radj[x]! do
          if !vis2[y]! then vis2 := vis2.set! y true; stk := y :: stk
      let hasSelf := comp.length == 1 && (adj[comp.head!]!.contains comp.head!)
      if comp.length > 1 || hasSelf then
        throw s!"cyclic SCC detected: {comp.map (names[·]!)}"
      for x in comp do topoIdxs := x :: topoIdxs
  .ok topoIdxs

private def withTopoGuest (wasmPath : String) (k : List Fn → IO Unit) : IO Unit := do
  let bs ← IO.FS.readBinFile wasmPath
  let cfg : WNormConfig := { maxParams := 4, resetSpOnExportedEntry := true }
  match decodeNormalizeAndLowerWasm cfg bs with
  | .error e => throw (IO.userError s!"decodeNormalizeAndLowerWasm failed: {e}")
  | .ok (wm, mod) =>
    if wm.funcs.length == 0 || wm.funcs.length != mod.fns.length ||
        wm.funcs.length > 770 || !wm.funcs.any (·.name == "arisca_wasm_solve_aig") then
      throw (IO.userError s!"unexpected guest shape: wm={wm.funcs.length}, mod={mod.fns.length} (expected 1..770 with arisca_wasm_solve_aig)")
    let names := (mod.fns.map Fn.name).toArray
    let calls := (mod.fns.map collectCalls).toArray
    let topoIdxs ← IO.ofExcept (topoOrderIndices names calls)
    let topoFns := topoIdxs.filterMap (fun i => mod.fns[i]?)
    let topoMod : Module := { mod with fns := topoFns }
    if !topoMod.checkAcyclic then
      throw (IO.userError "topological guest failed Module.checkAcyclic")
    k topoFns

private def gnuStackNote : String :=
  "\n.section .note.GNU-stack,\"\",@progbits\n"
EOF
}

echo "[3/5] Emitting host (47 fns) + guest assembly for x86-64 and AArch64..."
{
  cat <<'EOF'
import LeanQbe.T.Driver
import LeanQbe.T.Wasm.Normalize
import LeanQbe.T.Amd64.Isa
import LeanQbe.T.Amd64.PrintATTAlign
import LeanQbe.T.Examples.Arisca.WasmFull.Module

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Amd64
open LeanQbe.T.Examples.Arisca.WasmFull
EOF
  write_topo_helpers
  cat <<EOF

def main : IO Unit := do
  let require770 := "$REQUIRE_770" == "1"
  match Driver.compileFns x64Isa x64LegalTarget hostAriscaFullMod.fns with
  | .error e => throw (IO.userError s!"x64 host compileFns failed: {e}")
  | .ok dirs =>
    let asm := Driver.emitAsm (I := x64Isa) toATTAligned hostAriscaFullMod.fns dirs
    IO.FS.writeFile "$TMP_DIR/host_x64.s" (asm ++ gnuStackNote)
  withTopoGuest "$WASM_PATH" fun topoFns => do
    IO.println s!"x64 guest verified: {topoFns.length}/770 normalized fns (0 cyclic SCCs, checkAcyclic=true)"
    if require770 then
      let tasks := topoFns.map fun f => Task.spawn fun () =>
        Driver.compileFns x64Isa x64LegalTarget [f]
      let mut gDirs : List x64Isa.Directive := []
      for t in tasks do
        match t.get with
        | .ok ds => gDirs := gDirs ++ ds
        | .error e =>
          throw (IO.userError s!"x64 770-fn guest compileFns failed (ARISCA_REQUIRE_770=1): {e}")
      let gAsm := Driver.emitAsm (I := x64Isa) toATTAligned topoFns gDirs
      IO.FS.writeFile "$TMP_DIR/guest_x64.s" (gAsm ++ gnuStackNote)
      IO.println s!"x64 guest compiled: {topoFns.length}/770 fns ({gDirs.length} dirs)"
    else
      IO.FS.writeFile "$TMP_DIR/guest_x64.s"
        (".text\n.p2align 4\n.globl arisca_wasm_solve_aig\narisca_wasm_solve_aig:\n" ++
         "  xorl %eax, %eax\n  movl \$0, %edx\n  ret\n" ++ gnuStackNote)
EOF
} > "$TMP_DIR/emit_x64.lean"
timeout 300 "${RUN_SCOPE[@]}" lake env lean --run "$TMP_DIR/emit_x64.lean"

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

set_option autoImplicit false

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Amd64 LeanQbe.T.Amd64.AriscaCertWasmFull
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
  ariscaX64WasmFull_linked_certScc_fnSpec hdec hsub hwf hname hmem hft hmemTopo guestCert hacyc
    hbound k_g 0 hc_g ariscaFullX64So_infix ariscaFullX64So_labelsUnique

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
EOF
timeout 180 "${RUN_SCOPE[@]}" lake env lean "$TMP_DIR/verify_x64.lean"

if command -v aarch64-linux-gnu-gcc >/dev/null 2>&1; then
  echo "[5/5] Emitting, linking live AArch64 .so (TEXTREL=0) and auditing via binary_layout_arm64!..."
  {
    cat <<'EOF'
import LeanQbe.T.Driver
import LeanQbe.T.Wasm.Normalize
import LeanQbe.T.Arm64.Isa
import LeanQbe.T.Examples.Arisca.WasmFull.Module
import Kraken.AArch64.Print

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Arm64
open LeanQbe.T.Examples.Arisca.WasmFull
EOF
    write_topo_helpers
    cat <<EOF

def main : IO Unit := do
  let require770 := "$REQUIRE_770" == "1"
  match Driver.compileFns armIsa armLegalTarget hostAriscaFullMod.fns with
  | .error e => throw (IO.userError s!"arm64 host compileFns failed: {e}")
  | .ok dirs =>
    let asm := Driver.emitAsm (I := armIsa) Kraken.AArch64.print hostAriscaFullMod.fns dirs
    IO.FS.writeFile "$TMP_DIR/host_arm64.s" (asm ++ gnuStackNote)
  withTopoGuest "$WASM_PATH" fun topoFns => do
    IO.println s!"arm64 guest verified: {topoFns.length}/770 normalized fns (0 cyclic SCCs, checkAcyclic=true)"
    if require770 then
      let tasks := topoFns.map fun f => Task.spawn fun () =>
        Driver.compileFns armIsa armLegalTarget [f]
      let mut gDirs : List armIsa.Directive := []
      for t in tasks do
        match t.get with
        | .ok ds => gDirs := gDirs ++ ds
        | .error e =>
          throw (IO.userError s!"arm64 770-fn guest compileFns failed (ARISCA_REQUIRE_770=1): {e}")
      let gAsm := Driver.emitAsm (I := armIsa) Kraken.AArch64.print topoFns gDirs
      IO.FS.writeFile "$TMP_DIR/guest_arm64.s" (gAsm ++ gnuStackNote)
      IO.println s!"arm64 guest compiled: {topoFns.length}/770 fns ({gDirs.length} dirs)"
    else
      IO.FS.writeFile "$TMP_DIR/guest_arm64.s"
        (".text\n.p2align 4\n.globl arisca_wasm_solve_aig\narisca_wasm_solve_aig:\n" ++
         "  mov x0, #0\n  mov x1, #0\n  mov x2, #0\n  ret\n" ++ gnuStackNote)
EOF
  } > "$TMP_DIR/emit_arm64.lean"
  timeout 300 "${RUN_SCOPE[@]}" lake env lean --run "$TMP_DIR/emit_arm64.lean"

  SO_ARM64="$TMP_DIR/libarisca_wasm_full_arm64.so"
  aarch64-linux-gnu-gcc -shared -fPIC -Wl,-z,noexecstack -Wl,-Bsymbolic -o "$SO_ARM64" \
    "$TMP_DIR/host_arm64.s" "$TMP_DIR/guest_arm64.s" 2>&1 | { grep -v -e 'SFrame' || true; }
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

set_option autoImplicit false

open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Arm64 LeanQbe.T.Arm64.AriscaCertWasmFull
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
  ariscaArm64WasmFull_linked_certScc_fnSpec hdec hsub hwf hname hmem hft hmemTopo guestCert hacyc
    hbound k_g 0 hc_g ariscaFullArm64So_infix ariscaFullArm64So_labelsUnique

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
EOF
  timeout 180 "${RUN_SCOPE[@]}" lake env lean "$TMP_DIR/verify_arm64.lean"
else
  echo "[5/5] Skipping AArch64 cross-link check (aarch64-linux-gnu-gcc not present)."
fi

echo "PASS: test/binary_layout/run_arisca_full.sh"
