#!/usr/bin/env bash
# Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# End-to-end Meta + Kernel single-core pinned benchmark for `LFK1-Direct` (`GrindWasmHost` +
# self-certifying acyclic Wasm-SFI Dual-Simplex wrapping verified `G1a` `lfk_check_bytes`):
#   1. Lean 4 `grind` (Meta tactic + C++ kernel `Environment.addDeclCore`)
#   2. `G1a` Certcheck-only (`encode` + `lfk_check_bytes` FI/JIT + kernel `denoteK`, and `+ Meta`)
#   3. `LFK1-Direct` `FastInterp` (`SlotAlloc` + `Fuse` + `Pack64` + `LimbKernel`, 0 Meta solver)
#   4. `LFK1-Direct` `LeanQbeNative` W^X JIT (`lfkDirectImg`, 0 Meta solver) + kernel `denoteK`
#
# Bounded to <= 2 threads inside `leanqbe-builds.slice`, pinned to 1 CPU core.
set -euo pipefail

BENCH_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$BENCH_DIR/../.." && pwd)"
# shellcheck source=../../scripts/common.sh
source "$ROOT/scripts/common.sh"

PIN_CORE="${LINARITH_BENCH_CORE:-0}"
BENCH_MEM="${LINARITH_BENCH_MEM:-14G}"
BENCH_TIMEOUT="${LINARITH_BENCH_TIMEOUT:-900}"
GRIND_CASE_TIMEOUT="${GRIND_CASE_TIMEOUT:-45}"

run_bounded() {
  local -a cgroup_cmd=()
  build_cgroup_cmd cgroup_cmd "$BENCH_MEM" "" leanqbe-builds.slice -- \
    env -u LAKE_CACHE_DIR LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true LEAN_NUM_THREADS=2 \
    "$@"
  timeout "$BENCH_TIMEOUT" "${cgroup_cmd[@]}"
}

PIN=()
if command -v taskset >/dev/null 2>&1; then
  PIN=(taskset -c "$PIN_CORE")
fi

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/leanqbe-lfk-direct-bench.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT

echo "== 1. Ensuring LeanQbeTest.T.GrindDirectLinarithTest & NativeGrindLinarith are built ==" >&2
(cd "$ROOT" && ./scripts/build_bounded.sh -j 2 -m "$BENCH_MEM" -t 1200 --wfail \
  LeanQbe.T.Examples.GrindCheckers.LinarithDirect.DirectProc \
  LeanQbe.T.Amd64.Examples.NativeGrindLinarith \
  LeanQbeTest.T.GrindDirectLinarithTest >&2)

echo "== 2. Building compiled native Lean bench runner & kernel harness in $TMP_DIR ==" >&2
PKG="$TMP_DIR/pkg"
mkdir -p "$PKG"
cp "$ROOT/lean-toolchain" "$PKG/lean-toolchain"

cat >"$PKG/lakefile.toml" <<EOF
name = "lfk_direct_bench_pkg"
version = "0.1.0"
defaultTargets = ["direct_bench_exec", "DirectBenchKernel"]
requiresModuleSystem = true
enableArtifactCache = true
restoreAllArtifacts = true

[leanOptions]
autoImplicit = false
relaxedAutoImplicit = false

[[require]]
name = "LeanQbe"
path = "$ROOT"

[[require]]
name = "leanqbe_native"
path = "$ROOT/native"

[[lean_lib]]
name = "DirectBenchKernel"
roots = ["DirectBenchKernel"]

[[lean_exe]]
name = "direct_bench_exec"
root = "DirectBenchExec"
EOF

cat >"$PKG/DirectBenchExec.lean" <<'EOF'
module

import LeanQbeNative
import LeanQbe.T.Examples.GrindCheckers.Linarith.Norm
import LeanQbe.T.Examples.GrindCheckers.LinarithDirect.DirectProc
import LeanQbe.T.Amd64.Examples.NativeGrindLinarith
import LeanQbeTest.T.GrindDirectLinarithTest
import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.FastInterp.LimbKernel
import LeanQbe.T.FastInterp.SlotAllocLemmas

set_option autoImplicit false

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.FastInterp
open LeanQbe.T.Examples.GrindCheckers.Linarith
open LeanQbe.T.Examples.GrindCheckers.WasmHost
open LeanQbe.T.Examples.GrindCheckers.LinarithDirect
open LeanQbe.T.Amd64.Examples.NativeGrindLinarith
open LeanQbeTest.T.GrindDirectLinarithTest

private def mkWeightedCycle (n : Nat) : List LinHyp × List Int := Id.run do
  let mut hs : List LinHyp := []
  let mut ws : List Int := []
  for i in [0:n] do
    let kind : HypKind := if i + 1 == n then .lt else .le
    hs := hs ++ [⟨kind, [⟨i, 3⟩, ⟨(i + 1) % n, -2⟩, ⟨(i + 2) % n, -1⟩]⟩]
    ws := ws ++ [1]
  return (hs, ws)

private def mkWeightedCycleSat (n : Nat) : List LinHyp := Id.run do
  let mut hs : List LinHyp := []
  for i in [0:n] do
    hs := hs ++ [⟨.le, [⟨i, 3⟩, ⟨(i + 1) % n, -2⟩, ⟨(i + 2) % n, -1⟩]⟩]
  return hs

private def mkPow3Chain (k : Nat) : Nat × List LinHyp × List Int := Id.run do
  let nVars := 2 * k + 2
  let mut hs : List LinHyp := []
  let mut ws : List Int := []
  for i in [0:k] do
    hs := hs ++ [⟨.le, [⟨i, 1⟩, ⟨i + 1, -3⟩]⟩]
    ws := ws ++ [(3 : Int) ^ i]
  for j in [0:k] do
    hs := hs ++ [⟨.le, [⟨k + 1 + j, 3⟩, ⟨k + 1 + j + 1, -1⟩]⟩]
    ws := ws ++ [(3 : Int) ^ (k - 1 - j)]
  hs := hs ++ [⟨.le, [⟨k, 1⟩, ⟨k + 1, -1⟩]⟩]
  ws := ws ++ [(3 : Int) ^ k]
  hs := hs ++ [⟨.lt, [⟨2 * k + 1, 1⟩, ⟨0, -1⟩]⟩]
  ws := ws ++ [1]
  return (nVars, hs, ws)

@[noinline] private def runG1aFiOnce (workLen : Nat) (V : Verified6) (pp : PackedProg)
    (hPreEq : V.Pre = fun bs1 bs2 n' => n' = workLen ∧ lfkCanon3Dom workLen #[bs1, bs2] = true)
    (probRef certRef : IO.Ref ByteArray) : IO UInt64 := do
  let probBA ← probRef.get
  let certBA ← certRef.get
  if hlen : probBA.size + certBA.size + workLen ≤ maxNativeArenaBytes then
    if hFit : probBA.size + certBA.size + workLen < USize.size then
      let hPre : V.Pre probBA.data.toList certBA.data.toList workLen := by
        rw [hPreEq]; exact ⟨rfl, lfkCanon3Dom_of_le (by simpa using hlen)⟩
      pure (runFastInterpPackedRc V pp probBA certBA workLen hPre hFit)
    else throw (IO.userError "G1a hFit failed")
  else throw (IO.userError "G1a hdom failed")

@[noinline] private def runDirectFiOnce (V : Verified6) (pp : PackedProg)
    (hPreEq : V.Pre = GrindWasmFiPre) (workLen : Nat)
    (probRef : IO.Ref ByteArray) : IO UInt64 := do
  let probBA ← probRef.get
  let auxBA := ByteArray.empty
  if h1 : probBA.data.toList.length < 2 ^ 60 then
    if h2 : auxBA.data.toList.length < 2 ^ 60 then
      if h3 : workLen < 2 ^ 60 then
        if hFit : probBA.size + auxBA.size + workLen < USize.size then
          let hPre : V.Pre probBA.data.toList auxBA.data.toList workLen := by
            rw [hPreEq]; exact ⟨h1, h2, h3⟩
          pure (runFastInterpPackedRc V pp probBA auxBA workLen hPre hFit)
        else throw (IO.userError "Direct hFit failed")
      else throw (IO.userError "Direct workLen >= 2^60")
    else throw (IO.userError "Direct aux >= 2^60")
  else throw (IO.userError "Direct prob >= 2^60")

@[noinline] private def benchEncodeG1aOnce (mkProbCert : Unit → ByteArray × ByteArray) :
    IO (ByteArray × ByteArray × Nat) := do
  let (p, c) := mkProbCert ()
  pure (p, c, encodeByteArray p ^^^ encodeByteArray c)

@[noinline] private def benchEncodeDirectOnce (mkProb : Unit → ByteArray) :
    IO (ByteArray × Nat) := do
  let p := mkProb ()
  pure (p, encodeByteArray p)

public def main : IO Unit := do
  -- 1. One-time FastInterp compile setup for LFK1-Direct
  let tDirFi0 ← IO.monoNanosNow
  match hcDir : FastInterp.compile lfkDirectMod with
  | .error e => throw (IO.userError s!"lfkDirect compile failed: {reprStr e}")
  | .ok P =>
  let dirKernels := (recognizeProgLimbKernels P).size
  let dirV := lfkDirectVerified6 hcDir
  let dirPP := dirV.pack64
  let tDirFi1 ← IO.monoNanosNow

  -- 2. One-time LeanQbeNative W^X JIT Code.load for G1a and LFK1-Direct
  let tG1aJit0 ← IO.monoNanosNow
  let g1aCode ← LeanQbe.Native.Code.load .x86_64 lfkImg.text
  let g1aEntry ← match lfkImg.entry? "lfk_check_bytes" with
    | some off => pure off
    | none => throw (IO.userError "missing lfk_check_bytes export")
  let tG1aJit1 ← IO.monoNanosNow

  let tDirJit0 ← IO.monoNanosNow
  let dirCode ← LeanQbe.Native.Code.load .x86_64 lfkDirectX64Text
  let dirEntry ← match lfkDirectX64Entry? with
    | some off => pure off
    | none => throw (IO.userError "missing lfk_direct_check_bytes export")
  let tDirJit1 ← IO.monoNanosNow

  let dirFiSetupMs := Float.ofNat (tDirFi1 - tDirFi0) / 1e6
  let g1aJitLoadMs := Float.ofNat (tG1aJit1 - tG1aJit0) / 1e6
  let dirJitLoadMs := Float.ofNat (tDirJit1 - tDirJit0) / 1e6
  IO.println <|
    s!"SETUP\tdir_fi_setup_ms={dirFiSetupMs}\tdir_fi_kernels={dirKernels}" ++
    s!"\tg1a_jit_load_ms={g1aJitLoadMs}\tg1a_jit_bytes={lfkImg.text.size}" ++
    s!"\tdir_jit_load_ms={dirJitLoadMs}\tdir_jit_bytes={lfkDirectX64Text.size}"

  -- 3. Negative SAT soundness check on BOTH FastInterp and LeanQbeNative W^X JIT
  let hPreEq : dirV.Pre = GrindWasmFiPre := rfl
  for n in [20, 35, 50] do
    let satProb := encodeLfkProb n (mkWeightedCycleSat n)
    let wl := lfkDirectWorkBytes n 1
    let pRef ← IO.mkRef satProb
    let rcFi ← runDirectFiOnce dirV dirPP hPreEq wl pRef
    unless rcFi == 0 do
      throw (IO.userError s!"SAT soundness bug (FI) on Linarith_{n}_SAT: rc={rcFi}")
    let bufs : Array LeanQbe.Native.Buf := #[⟨satProb, 0⟩, ⟨.empty, 0⟩, ⟨.empty, wl⟩]
    let cargs : Array LeanQbe.Native.Arg := #[.ptr 0, .len 0, .ptr 1, .len 1, .ptr 2, .len 2]
    let rJit ← dirCode.run dirEntry bufs cargs #[]
    unless rJit.rc == 0 do
      throw (IO.userError s!"SAT soundness bug (JIT) on Linarith_{n}_SAT: rc={rJit.rc}")
  IO.println "SAT_CHECK\tLinarith_20_SAT,Linarith_35_SAT,Linarith_50_SAT\tOK(rc=0 on FI+JIT)"

  -- 4. Benchmark helper comparing G1a vs LFK1-Direct (FI Pack64 & LeanQbeNative W^X JIT)
  let runCase (label : String) (g1aWl dirWl : Nat)
      (mkProbCert : Unit → ByteArray × ByteArray)
      (mkProbOnly : Unit → ByteArray)
      (g1aFiIters g1aJitIters dirFiIters dirJitIters : Nat) : IO Unit := do
    -- G1a encode (prob + cert)
    let mut bestG1aEnc : Nat := 1000000000000
    let mut probBA := ByteArray.empty
    let mut certBA := ByteArray.empty
    let mut sink : Nat := 0
    for _ in [0:5] do
      let t0 ← IO.monoNanosNow
      let (p, c, s) ← benchEncodeG1aOnce mkProbCert
      let t1 ← IO.monoNanosNow
      if t1 - t0 < bestG1aEnc then bestG1aEnc := t1 - t0
      probBA := p; certBA := c; sink := sink ^^^ s
    let g1aEncMs := Float.ofNat bestG1aEnc / 1e6

    -- Direct encode (prob ONLY, zero cert!)
    let mut bestDirEnc : Nat := 1000000000000
    let mut dirProbBA := ByteArray.empty
    for _ in [0:5] do
      let t0 ← IO.monoNanosNow
      let (p, s) ← benchEncodeDirectOnce mkProbOnly
      let t1 ← IO.monoNanosNow
      if t1 - t0 < bestDirEnc then bestDirEnc := t1 - t0
      dirProbBA := p; sink := sink ^^^ s
    let dirEncMs := Float.ofNat bestDirEnc / 1e6

    -- G1a FastInterp Pack64
    let pRef ← IO.mkRef probBA
    let cRef ← IO.mkRef certBA
    let g1aFiMs ← match hc : FastInterp.compile lfkUnit.mod with
      | .error e => throw (IO.userError s!"g1a compile err: {reprStr e}")
      | .ok _ =>
        let V := (Verified6.ofSpec lfkUnit.modOk rfl lfk_check_bytes_mem
          (lfkSpec6At g1aWl) hc).slotAlloc.fuse
        let pp := V.pack64
        let rc0 ← runG1aFiOnce g1aWl V pp rfl pRef cRef
        unless rc0 == 1 do throw (IO.userError s!"G1a FI {label} rc={rc0}")
        let mut best : Nat := 1000000000000
        for _ in [0:5] do
          let t0 ← IO.monoNanosNow
          for _ in [0:g1aFiIters] do
            let rc ← runG1aFiOnce g1aWl V pp rfl pRef cRef
            if rc != 1 then throw (IO.userError "G1a FI mismatch")
          let t1 ← IO.monoNanosNow
          if t1 - t0 < best then best := t1 - t0
        pure (Float.ofNat best / 1e6 / Float.ofNat g1aFiIters)

    -- G1a LeanQbeNative W^X JIT
    let g1aBufs : Array LeanQbe.Native.Buf := #[⟨probBA, 0⟩, ⟨certBA, 0⟩, ⟨.empty, g1aWl⟩]
    let cargs : Array LeanQbe.Native.Arg := #[.ptr 0, .len 0, .ptr 1, .len 1, .ptr 2, .len 2]
    let r0 ← g1aCode.run g1aEntry g1aBufs cargs #[]
    unless r0.rc == 1 do throw (IO.userError s!"G1a JIT {label} rc={r0.rc}")
    let mut bestG1aJit : Nat := 1000000000000
    for _ in [0:5] do
      let t0 ← IO.monoNanosNow
      for _ in [0:g1aJitIters] do
        let r ← g1aCode.run g1aEntry g1aBufs cargs #[]
        if r.rc != 1 then throw (IO.userError "G1a JIT mismatch")
      let t1 ← IO.monoNanosNow
      if t1 - t0 < bestG1aJit then bestG1aJit := t1 - t0
    let g1aJitMs := Float.ofNat bestG1aJit / 1e6 / Float.ofNat g1aJitIters

    -- LFK1-Direct FastInterp Pack64 (0 cert!)
    let dpRef ← IO.mkRef dirProbBA
    let rcD0 ← runDirectFiOnce dirV dirPP hPreEq dirWl dpRef
    unless rcD0 == 1 do throw (IO.userError s!"Direct FI {label} rc={rcD0}")
    let mut bestDirFi : Nat := 1000000000000
    for _ in [0:5] do
      let t0 ← IO.monoNanosNow
      for _ in [0:dirFiIters] do
        let rc ← runDirectFiOnce dirV dirPP hPreEq dirWl dpRef
        if rc != 1 then throw (IO.userError "Direct FI mismatch")
      let t1 ← IO.monoNanosNow
      if t1 - t0 < bestDirFi then bestDirFi := t1 - t0
    let dirFiMs := Float.ofNat bestDirFi / 1e6 / Float.ofNat dirFiIters

    -- LFK1-Direct LeanQbeNative W^X JIT (0 cert!)
    let dirBufs : Array LeanQbe.Native.Buf := #[⟨dirProbBA, 0⟩, ⟨.empty, 0⟩, ⟨.empty, dirWl⟩]
    let rD0 ← dirCode.run dirEntry dirBufs cargs #[]
    unless rD0.rc == 1 do throw (IO.userError s!"Direct JIT {label} rc={rD0.rc}")
    let mut bestDirJit : Nat := 1000000000000
    for _ in [0:5] do
      let t0 ← IO.monoNanosNow
      for _ in [0:dirJitIters] do
        let r ← dirCode.run dirEntry dirBufs cargs #[]
        if r.rc != 1 then throw (IO.userError "Direct JIT mismatch")
      let t1 ← IO.monoNanosNow
      if t1 - t0 < bestDirJit then bestDirJit := t1 - t0
    let dirJitMs := Float.ofNat bestDirJit / 1e6 / Float.ofNat dirJitIters

    IO.println <|
      s!"ROW\t{label}\t{g1aEncMs}\t{g1aFiMs}\t{g1aJitMs}\t{dirEncMs}\t{dirFiMs}\t{dirJitMs}"

  -- Suite A: Linarith weighted cycles n ∈ {20, 35, 50}
  for n in [20, 35, 50] do
    runCase s!"Linarith_{n}" (lfkWorkBytes n 1) (lfkDirectWorkBytes n 1)
      (fun () =>
        let (hs, ws) := mkWeightedCycle n
        (encodeLfkProb n hs, encodeLfkCertI64 ws))
      (fun () =>
        let (hs, _) := mkWeightedCycle n
        encodeLfkProb n hs)
      50 100 3 20

  -- Suite B: 3-limb BigNum chains (w_max = 3^k: k=10 1-limb, k=40 2-limb, k=85 3-limb!)
  for k in [10, 40, 85] do
    let nVars := 2 * k + 2
    let maxLimbs := (2 * k) / 64 + 1
    let dirFiIters := if k ≤ 40 then 3 else 1
    let dirJitIters := if k ≤ 40 then 10 else 3
    runCase s!"lin_bigchain3_{k}" (lfkWorkBytes nVars maxLimbs) (lfkDirectWorkBytes nVars maxLimbs)
      (fun () =>
        let (nv, hs, ws) := mkPow3Chain k
        (encodeLfkProb nv hs, encodeLfkCertBig ws maxLimbs))
      (fun () =>
        let (nv, hs, _) := mkPow3Chain k
        encodeLfkProb nv hs)
      10 50 dirFiIters dirJitIters
EOF

cat >"$PKG/DirectBenchKernel.lean" <<'EOF'
module

public import Lean
public import LeanQbe.T.Examples.GrindCheckers.Linarith.Norm
public import LeanQbe.T.Examples.GrindCheckers.LinarithDirect.DirectProc

set_option autoImplicit false

open Lean Meta Elab
open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.GrindCheckers.Linarith
open LeanQbe.T.Examples.GrindCheckers.LinarithDirect

private def mkWeightedCycle (n : Nat) : List LinHyp × List Int := Id.run do
  let mut hs : List LinHyp := []
  let mut ws : List Int := []
  for i in [0:n] do
    let kind : HypKind := if i + 1 == n then .lt else .le
    hs := hs ++ [⟨kind, [⟨i, 3⟩, ⟨(i + 1) % n, -2⟩, ⟨(i + 2) % n, -1⟩]⟩]
    ws := ws ++ [1]
  return (hs, ws)

private def mkPow3Chain (k : Nat) : Nat × List LinHyp × List Int := Id.run do
  let nVars := 2 * k + 2
  let mut hs : List LinHyp := []
  let mut ws : List Int := []
  for i in [0:k] do
    hs := hs ++ [⟨.le, [⟨i, 1⟩, ⟨i + 1, -3⟩]⟩]
    ws := ws ++ [(3 : Int) ^ i]
  for j in [0:k] do
    hs := hs ++ [⟨.le, [⟨k + 1 + j, 3⟩, ⟨k + 1 + j + 1, -1⟩]⟩]
    ws := ws ++ [(3 : Int) ^ (k - 1 - j)]
  hs := hs ++ [⟨.le, [⟨k, 1⟩, ⟨k + 1, -1⟩]⟩]
  ws := ws ++ [(3 : Int) ^ k]
  hs := hs ++ [⟨.lt, [⟨2 * k + 1, 1⟩, ⟨0, -1⟩]⟩]
  ws := ws ++ [1]
  return (nVars, hs, ws)

private def genLinarithCycleGoalStr (n : Nat) : String := Id.run do
  let mut binders := "(α : Type) [Lean.Grind.IntModule α] [LE α] [LT α] " ++
    "[Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedAdd α] "
  for i in [0:n] do binders := binders ++ s!"(x{i} : α) "
  let mut hyps := ""
  for i in [0:n - 1] do
    let j := (i + 1) % n
    let k := (i + 2) % n
    hyps := hyps ++ s!"((3 : Int) • x{i} ≤ (2 : Int) • x{j} + x{k}) → "
  hyps := hyps ++ s!"((3 : Int) • x{n - 1} < (2 : Int) • x0 + x1) → False"
  return s!"∀ {binders}, {hyps}"

private def genPow3ChainGoalStr (k : Nat) : String := Id.run do
  let mut binders := "(α : Type) [Lean.Grind.IntModule α] [LE α] [LT α] " ++
    "[Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedAdd α] "
  for i in [0:k + 1] do binders := binders ++ s!"(x{i} : α) "
  for j in [0:k + 1] do binders := binders ++ s!"(y{j} : α) "
  let mut hyps := ""
  for i in [0:k] do
    hyps := hyps ++ s!"((1 : Int) • x{i} ≤ (3 : Int) • x{i + 1}) → "
  for j in [0:k] do
    hyps := hyps ++ s!"((3 : Int) • y{j} ≤ (1 : Int) • y{j + 1}) → "
  hyps := hyps ++ s!"((1 : Int) • x{k} ≤ (1 : Int) • y0) → "
  hyps := hyps ++ s!"((1 : Int) • y{k} < (1 : Int) • x0) → False"
  return s!"∀ {binders}, {hyps}"

private def elabGoalStr (code : String) : MetaM Expr := do
  let env ← getEnv
  match Parser.runParserCategory env `term code with
  | .error e => throwError "parse error: {e}"
  | .ok stx =>
    let (e, _) ← (do
      let e ← Elab.Term.elabTerm stx (some (mkSort Level.zero))
      Elab.Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e).run {} {}
    return e

private partial def collectNewConsts (envBefore envAfter : Environment) (e : Expr) :
    Array Name := Id.run do
  let rec visitConst (n : Name) (st : Std.HashSet Name × Array Name) :
      Std.HashSet Name × Array Name :=
    if envBefore.contains n || st.1.contains n then st
    else
      let st := (st.1.insert n, st.2)
      match envAfter.find? n with
      | some cinfo =>
        let st := cinfo.type.getUsedConstants.foldl (fun s c => visitConst c s) st
        let st := match cinfo.value? (allowOpaque := true) with
          | some v => v.getUsedConstants.foldl (fun s c => visitConst c s) st
          | none => st
        (st.1, st.2.push n)
      | none => st
  (e.getUsedConstants.foldl (fun s c => visitConst c s) ({}, #[])).2

private def mkRArrayExpr (αExpr : Expr) (xs : Array Expr) (lo hi : Nat) : Expr :=
  if lo + 1 ≥ hi then
    mkApp2 (.const ``Lean.RArray.leaf [Level.zero]) αExpr xs[lo]!
  else
    let mid := (lo + hi) / 2
    let l := mkRArrayExpr αExpr xs lo mid
    let r := mkRArrayExpr αExpr xs mid hi
    mkApp4 (.const ``Lean.RArray.branch [Level.zero]) αExpr (mkNatLit mid) l r

private def mkSizedBytesExpr (ba : ByteArray) : Expr :=
  mkApp2 (.const ``SizedBytes.mk []) (mkNatLit ba.size) (mkNatLit (encodeByteArray ba))

private def mkSizedBytesValidDecl (nm : Name) (sbExpr : Expr) : Declaration :=
  let lhs := mkApp (.const ``SizedBytes.valid []) sbExpr
  let rhs := .const ``Bool.true []
  let ty := mkApp3 (.const ``Eq [Level.succ Level.zero]) (.const ``Bool []) lhs rhs
  let pf := mkApp2 (.const ``Eq.refl [Level.succ Level.zero]) (.const ``Bool []) rhs
  .thmDecl { name := nm, levelParams := [], type := ty, value := pf }

private def mkAndChain (pfs : Array Expr) : MetaM Expr := do
  let mut acc : Expr := .const ``True.intro []
  for pf in pfs.reverse do
    acc ← mkAppM ``And.intro #[pf, acc]
  return acc

private def buildCycleDecls (isDirect : Bool) (tag : String) (n : Nat) (goalTy : Expr)
    (probBA certBA : ByteArray) : MetaM (Array Declaration) := do
  let probExpr := mkSizedBytesExpr probBA
  let sndExpr := mkSizedBytesExpr (if isDirect then ByteArray.empty else certBA)
  let insExpr ← mkAppM ``sizedInputs #[← mkArrayLit (.const ``SizedBytes []) [probExpr, sndExpr]]
  let obsVal ← mkAppM ``NativeObs.mk #[mkApp2 (.const ``BitVec.ofNat []) (mkNatLit 64) (mkNatLit 1),
    ← mkArrayLit (mkApp (.const ``List [Level.zero]) (.const ``UInt8 [])) []]
  let postConst := if isDirect then ``lfkDirectPost else ``lfkPost
  let obsTy := mkApp2 (.const postConst []) insExpr obsVal
  let vProb := mkSizedBytesValidDecl (Name.mkSimple s!"_vprob_{tag}") probExpr
  let fullTy := Expr.forallE `hObs obsTy goalTy .default
  let pf ← forallTelescope fullTy fun fvars _ => do
    let hObs := fvars[0]!
    let α := fvars[1]!
    let xs := fvars[8 : 8 + n].toArray
    let hs := fvars[8 + n : 8 + 2 * n].toArray
    let ctx := mkRArrayExpr α xs 0 n
    let mut normPfs : Array Expr := Array.mkEmpty n
    for i in [0:n] do
      let h := hs[i]!
      let np ← if i + 1 < n then mkAppM ``lfk_norm_le_3_2_1 #[h]
               else mkAppM ``lfk_norm_lt_3_2_1 #[h]
      normPfs := normPfs.push np
    let hhyps ← mkAndChain normPfs
    let hrc := mkApp2 (.const ``Eq.refl [Level.succ Level.zero])
      (mkApp (.const ``BitVec []) (mkNatLit 64))
      (mkApp2 (.const ``BitVec.ofNat []) (mkNatLit 64) (mkNatLit 1))
    let soundConst := if isDirect then ``lfk_direct_unsat_sound else ``lfk_unsat_sound
    let body ← mkAppM soundConst #[hObs, hrc, ctx, hhyps]
    mkLambdaFVars fvars body
  let mainDecl : Declaration := .thmDecl {
    name := Name.mkSimple s!"_thm_{tag}", levelParams := [], type := fullTy, value := pf
  }
  if isDirect then
    return #[vProb, mainDecl]
  else
    let vCert := mkSizedBytesValidDecl (Name.mkSimple s!"_vcert_{tag}") sndExpr
    return #[vProb, vCert, mainDecl]

private def buildChainDecls (isDirect : Bool) (tag : String) (k : Nat) (goalTy : Expr)
    (probBA certBA : ByteArray) : MetaM (Array Declaration) := do
  let probExpr := mkSizedBytesExpr probBA
  let sndExpr := mkSizedBytesExpr (if isDirect then ByteArray.empty else certBA)
  let insExpr ← mkAppM ``sizedInputs #[← mkArrayLit (.const ``SizedBytes []) [probExpr, sndExpr]]
  let obsVal ← mkAppM ``NativeObs.mk #[mkApp2 (.const ``BitVec.ofNat []) (mkNatLit 64) (mkNatLit 1),
    ← mkArrayLit (mkApp (.const ``List [Level.zero]) (.const ``UInt8 [])) []]
  let postConst := if isDirect then ``lfkDirectPost else ``lfkPost
  let obsTy := mkApp2 (.const postConst []) insExpr obsVal
  let vProb := mkSizedBytesValidDecl (Name.mkSimple s!"_vprob_{tag}") probExpr
  let nVars := 2 * k + 2
  let nHyps := 2 * k + 2
  let fullTy := Expr.forallE `hObs obsTy goalTy .default
  let pf ← forallTelescope fullTy fun fvars _ => do
    let hObs := fvars[0]!
    let α := fvars[1]!
    let xs := fvars[8 : 8 + nVars].toArray
    let hs := fvars[8 + nVars : 8 + nVars + nHyps].toArray
    let ctx := mkRArrayExpr α xs 0 nVars
    let mut normPfs : Array Expr := Array.mkEmpty nHyps
    for i in [0:nHyps] do
      let h := hs[i]!
      let np ← if i + 1 < nHyps then mkAppM ``lfk_norm_le_pq #[h]
               else mkAppM ``lfk_norm_lt_pq #[h]
      normPfs := normPfs.push np
    let hhyps ← mkAndChain normPfs
    let hrc := mkApp2 (.const ``Eq.refl [Level.succ Level.zero])
      (mkApp (.const ``BitVec []) (mkNatLit 64))
      (mkApp2 (.const ``BitVec.ofNat []) (mkNatLit 64) (mkNatLit 1))
    let soundConst := if isDirect then ``lfk_direct_unsat_sound else ``lfk_unsat_sound
    let body ← mkAppM soundConst #[hObs, hrc, ctx, hhyps]
    mkLambdaFVars fvars body
  let mainDecl : Declaration := .thmDecl {
    name := Name.mkSimple s!"_thm_{tag}", levelParams := [], type := fullTy, value := pf
  }
  if isDirect then
    return #[vProb, mainDecl]
  else
    let vCert := mkSizedBytesValidDecl (Name.mkSimple s!"_vcert_{tag}") sndExpr
    return #[vProb, vCert, mainDecl]

private def checkDeclsBest5 (env0 : Environment) (decls : Array Declaration) : IO Float := do
  let mut bestNs : Nat := 1000000000000
  for _ in [0:5] do
    let t0 ← IO.monoNanosNow
    let mut cur := env0
    for d in decls do
      match cur.addDeclCore 0 0 d none with
      | .ok e' => cur := e'
      | .error err =>
        throw (IO.userError s!"KERNEL ERROR: {← (err.toMessageData {}).toString}")
    let t1 ← IO.monoNanosNow
    let dt := t1 - t0
    if dt < bestNs then bestNs := dt
  return Float.ofNat bestNs / 1e6

private def benchDenk (tag : String) (label : String) (goalStr : String)
    (mkDenDecls : Expr → MetaM (Array Declaration)) : MetaM Unit := do
  let env0 ← getEnv
  let goalTy ← elabGoalStr goalStr
  let denDecls ← mkDenDecls goalTy
  setEnv env0
  let denMs ← checkDeclsBest5 env0 denDecls
  IO.println s!"{tag}\t{label}\t{denMs}"

private def benchGrind (label : String) (goalStr : String) : MetaM Unit := do
  let env0 ← getEnv
  let goalTy ← elabGoalStr goalStr
  let mut gTacStr := "FAIL"
  let mut gKerStr := "FAIL"
  let mut bestTac : Float := 1e18
  let mut savedDecls : Option (Array Declaration) := none
  let mut ok := true
  for r in [0:5] do
    setEnv env0
    let t0 ← IO.monoNanosNow
    let mvar ← mkFreshExprMVar goalTy
    let tacOk ←
      try
        Core.withCurrHeartbeats do
          let stx ← `(tactic| grind)
          let (goals, _) ← Elab.runTactic mvar.mvarId! stx
          pure goals.isEmpty
      catch _ =>
        pure false
    let t1 ← IO.monoNanosNow
    if !tacOk then
      ok := false; break
    let tacMs := Float.ofNat (t1 - t0) / 1e6
    if tacMs < bestTac then bestTac := tacMs
    if r == 0 then
      let envAfter ← getEnv
      let pf ← instantiateMVars mvar
      let newConsts := collectNewConsts env0 envAfter pf
      let mut decls : Array Declaration := #[]
      for n in newConsts do
        if let some ci := envAfter.find? n then
          if let some v := ci.value? (allowOpaque := true) then
            decls := decls.push (.thmDecl {
              name := n, levelParams := ci.levelParams, type := ci.type, value := v
            })
      decls := decls.push (.thmDecl {
        name := Name.mkSimple s!"_grind_{label}_{t1}"
        levelParams := [], type := goalTy, value := pf
      })
      savedDecls := some decls
    if tacMs > 500.0 && r ≥ 1 then break
  setEnv env0
  if ok then
    if let some gDecls := savedDecls then
      let kerMs ← checkDeclsBest5 env0 gDecls
      gTacStr := s!"{bestTac}"
      gKerStr := s!"{kerMs}"
  IO.println s!"GRIND\t{label}\t{gTacStr}\t{gKerStr}"

public def runCycleDenk (n : Nat) : MetaM Unit := do
  let (hs, ws) := mkWeightedCycle n
  let p := encodeLfkProb n hs
  let c := encodeLfkCertI64 ws
  let g := genLinarithCycleGoalStr n
  benchDenk "DENK_G1A" s!"Linarith_{n}" g (fun ty => buildCycleDecls false s!"g1a_c{n}" n ty p c)
  benchDenk "DENK_DIR" s!"Linarith_{n}" g (fun ty => buildCycleDecls true s!"dir_c{n}" n ty p c)

public def runCycleGrind (n : Nat) : MetaM Unit :=
  benchGrind s!"Linarith_{n}" (genLinarithCycleGoalStr n)

public def runChainDenk (k : Nat) : MetaM Unit := do
  let (nv, hs, ws) := mkPow3Chain k
  let maxLimbs := (2 * k) / 64 + 1
  let p := encodeLfkProb nv hs
  let c := encodeLfkCertBig ws maxLimbs
  let g := genPow3ChainGoalStr k
  benchDenk "DENK_G1A" s!"lin_bigchain3_{k}" g
    (fun ty => buildChainDecls false s!"g1a_b{k}" k ty p c)
  benchDenk "DENK_DIR" s!"lin_bigchain3_{k}" g
    (fun ty => buildChainDecls true s!"dir_b{k}" k ty p c)

public def runChainGrind (k : Nat) : MetaM Unit :=
  benchGrind s!"lin_bigchain3_{k}" (genPow3ChainGoalStr k)
EOF

(cd "$PKG" && run_bounded lake build --wfail direct_bench_exec DirectBenchKernel >&2)

EXEC_OUT="$TMP_DIR/exec.tsv"
KERN_OUT="$TMP_DIR/kern.tsv"
: >"$KERN_OUT"

echo "== 3. Running compiled native DirectBenchExec (G1a + LFK1-Direct FI/JIT, pinned core $PIN_CORE) ==" >&2
(cd "$PKG" && run_bounded "${PIN[@]}" ./.lake/build/bin/direct_bench_exec) | tee "$EXEC_OUT" >&2

echo "== 4. Running pure C++ kernel DirectBenchKernel (grind + denoteK, ${GRIND_CASE_TIMEOUT}s cap/case) ==" >&2
run_kcase() {
  local denk_expr="$1"
  local grind_expr="$2"
  local label="$3"
  echo "  -> $label" >&2
  (cd "$PKG" && timeout "$GRIND_CASE_TIMEOUT" env -u LAKE_CACHE_DIR LEAN_NUM_THREADS=2 \
    lake env "${PIN[@]}" lean --stdin >>"$KERN_OUT" 2>&1) <<EOF
import DirectBenchKernel
#eval $denk_expr
EOF
  (cd "$PKG" && timeout "$GRIND_CASE_TIMEOUT" env -u LAKE_CACHE_DIR LEAN_NUM_THREADS=2 \
    lake env "${PIN[@]}" lean --stdin >>"$KERN_OUT" 2>&1) <<EOF || \
    echo -e "GRIND\t${label}\tTIMEOUT\tTIMEOUT" >>"$KERN_OUT"
import DirectBenchKernel
#eval $grind_expr
EOF
}

for n in 20 35 50; do
  run_kcase "runCycleDenk $n" "runCycleGrind $n" "Linarith_${n}"
done
for k in 10 40 85; do
  run_kcase "runChainDenk $k" "runChainGrind $k" "lin_bigchain3_${k}"
done

echo ""
echo "=== 5. End-to-End Meta + Kernel Comparison Table (best-of-5, pinned CPU $PIN_CORE) ==="
python3 - "$EXEC_OUT" "$KERN_OUT" <<'PY'
import sys

exec_rows = {}
order = []
setup_line = ""
sat_line = ""
for line in open(sys.argv[1]):
    parts = line.strip().split("\t")
    if not parts:
        continue
    if parts[0] == "SETUP":
        setup_line = "  ".join(parts[1:])
    elif parts[0] == "SAT_CHECK":
        sat_line = " ".join(parts[1:])
    elif parts[0] == "ROW":
        _, lbl, g_enc, g_fi, g_jit, d_enc, d_fi, d_jit = parts
        exec_rows[lbl] = (
            float(g_enc), float(g_fi), float(g_jit),
            float(d_enc), float(d_fi), float(d_jit),
        )
        order.append(lbl)

den_g1a = {}
den_dir = {}
grind_rows = {}
for line in open(sys.argv[2]):
    parts = line.strip().split("\t")
    if not parts:
        continue
    if parts[0] == "DENK_G1A" and len(parts) >= 3:
        den_g1a[parts[1]] = float(parts[2])
    elif parts[0] == "DENK_DIR" and len(parts) >= 3:
        den_dir[parts[1]] = float(parts[2])
    elif parts[0] == "GRIND" and len(parts) >= 4:
        lbl, gt, gk = parts[1], parts[2], parts[3]
        if lbl not in grind_rows:
            grind_rows[lbl] = (gt, gk)

def parse_opt(s):
    if s in ("FAIL", "TIMEOUT", None):
        return s
    return float(s)

def fmt_ms(x):
    if isinstance(x, str):
        return x
    if x is None:
        return "FAIL"
    if x < 0.01:
        return f"{x*1000:.2f}us"
    return f"{x:.2f}"

def fmt_sp(a, b):
    if isinstance(a, str) or a is None:
        return f"inf ({a})"
    return f"{a/b:.1f}x"

print(f"One-time setup: {setup_line}")
print(f"SAT soundness check: {sat_line}\n")
hdr = (
    "| Benchmark | grind Meta (ms) | grind Kern (ms) | grind Total (ms) "
    "| G1a Check FI (ms) | G1a Check JIT (ms) | G1a+Meta Total (ms) "
    "| Direct FI Run (ms) | Direct JIT Run (ms) | Direct Kern (ms) "
    "| Direct FI E2E (ms) | Direct JIT E2E (ms) "
    "| FI E2E vs grind | JIT E2E vs grind |"
)
sep = "|---|" + "---:|" * 13
print(hdr)
print(sep)
for lbl in order:
    g_enc, g_fi, g_jit, d_enc, d_fi, d_jit = exec_rows[lbl]
    dk_g1a = den_g1a.get(lbl, 0.0)
    dk_dir = den_dir.get(lbl, 0.0)
    gt_raw, gk_raw = grind_rows.get(lbl, ("FAIL", "FAIL"))
    gt = parse_opt(gt_raw)
    gk = parse_opt(gk_raw)
    gtot = (gt + gk) if (isinstance(gt, float) and isinstance(gk, float)) else gt_raw
    g1a_fi_chk = g_enc + g_fi + dk_g1a
    g1a_jit_chk = g_enc + g_jit + dk_g1a
    g1a_meta_tot = (gt + g1a_jit_chk) if isinstance(gt, float) else gt_raw
    dir_fi_e2e = d_enc + d_fi + dk_dir
    dir_jit_e2e = d_enc + d_jit + dk_dir
    print(
        f"| `{lbl}` | {fmt_ms(gt)} | {fmt_ms(gk)} | {fmt_ms(gtot)} "
        f"| {fmt_ms(g1a_fi_chk)} | {fmt_ms(g1a_jit_chk)} | {fmt_ms(g1a_meta_tot)} "
        f"| {fmt_ms(d_fi)} | {fmt_ms(d_jit)} | {fmt_ms(dk_dir)} "
        f"| **{fmt_ms(dir_fi_e2e)}** | **{fmt_ms(dir_jit_e2e)}** "
        f"| **{fmt_sp(gtot, dir_fi_e2e)}** | **{fmt_sp(gtot, dir_jit_e2e)}** |"
    )
PY
