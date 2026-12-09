/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Common.MetaBench
import Common.ExecJit
import Common.BenchCases
import LeanQbe.T.FastInterp.LimbKernel
import LeanQbe.T.Examples.GrindCheckers.Linarith.Norm
import LeanQbe.T.Examples.GrindCheckers.LinarithDirect.DirectProc
import LeanQbe.T.Amd64.Examples.NativeGrindLinarith

/-!
# `BenchExec`: Unified Compiled Native Benchmark for `Linarith` (`LFK1` / `ORD1` / `LFK1-Direct`)

Modes:
- `bench_exec [./lfk_order_ref]`: G1 (`LFK1` + `ORD1`) `FastInterp` vs W^X JIT vs `clang -O3`.
- `bench_exec --direct`: `G1a` vs `LFK1-Direct` (`GrindWasmHost` + Wasm-SFI Dual-Simplex)
  `FastInterp` & W^X JIT (replaces the 265-LOC inline `DirectBenchExec.lean` heredoc!).
-/

set_option autoImplicit false

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Exec LeanQbe.T.FastInterp
open LeanQbe.T.Examples.GrindCheckers.Linarith
open LeanQbe.T.Examples.GrindCheckers.WasmHost
open LeanQbe.T.Examples.GrindCheckers.LinarithDirect
open LeanQbe.T.Amd64.Examples.NativeGrindLinarith
open Common.MetaBench Common.ExecJit Common.BenchCases

private def benchClangRef (refBin : String) (mode : String) (probBA certBA : ByteArray)
    (workLen iters : Nat) : IO Float := do
  let dir : System.FilePath := "/tmp/grind_bench_ref"
  IO.FS.createDirAll dir
  let pPath := dir / "prob.bin"
  let cPath := dir / "cert.bin"
  IO.FS.writeBinFile pPath probBA
  if mode == "lfk" then IO.FS.writeBinFile cPath certBA
  let args := if mode == "lfk" then
      #[mode, pPath.toString, cPath.toString, toString workLen, toString iters]
    else
      #[mode, pPath.toString, toString workLen, toString iters]
  let out ← IO.Process.output { cmd := refBin, args := args }
  if out.exitCode != 0 then
    throw (IO.userError s!"clang ref failed: {out.stderr}")
  let mut rcStr := ""
  let mut msStr := ""
  for tok in out.stdout.trimAscii.toString.splitOn " " do
    if tok.startsWith "rc=" then rcStr := (tok.drop 3).toString
    if tok.startsWith "best_ms=" then msStr := (tok.drop 8).toString
  unless rcStr == "1" do
    throw (IO.userError s!"clang ref returned rc={rcStr} (expected 1): {out.stdout}")
  parseFloatStr msStr

@[noinline] private def benchEncodePair (mkProbCert : Unit → ByteArray × ByteArray) :
    IO (ByteArray × ByteArray × Nat × Float) := do
  let mut bestNs : Nat := 10 ^ 18
  let mut p := ByteArray.empty
  let mut c := ByteArray.empty
  let mut sink : Nat := 0
  for _ in [0:5] do
    let t0 ← IO.monoNanosNow
    let ⟨(p0, c0), _⟩ ← ioApplyBarrierEq mkProbCert ()
    let s := encodeByteArray p0 ^^^ encodeByteArray c0
    let t1 ← IO.monoNanosNow
    if t1 - t0 < bestNs then bestNs := t1 - t0
    p := p0; c := c0; sink := sink ^^^ s
  return (p, c, sink, Float.ofNat bestNs / 1e6)

@[noinline] private def benchEncodeSingle (mkProb : Unit → ByteArray) :
    IO (ByteArray × Nat × Float) := do
  let mut bestNs : Nat := 10 ^ 18
  let mut p := ByteArray.empty
  let mut sink : Nat := 0
  for _ in [0:5] do
    let t0 ← IO.monoNanosNow
    let ⟨p0, _⟩ ← ioApplyBarrierEq mkProb ()
    let s := encodeByteArray p0
    let t1 ← IO.monoNanosNow
    if t1 - t0 < bestNs then bestNs := t1 - t0
    p := p0; sink := sink ^^^ s
  return (p, sink, Float.ofNat bestNs / 1e6)

private def mustLoadFi (tag : String) (act : IO (Except ExecError CompiledProgram)) :
    IO CompiledProgram := do
  match ← act with
  | .ok p => return p
  | .error e => throw (IO.userError s!"loadFastInterpPolyProgram({tag}) failed: {reprStr e}")

private def runDirectMode : IO Unit := do
  let dirFi ← mustLoadFi "lfkDirect"
    (loadFastInterpPolyProgram lfkDirectUnit "lfk_direct_check_bytes" lfkDirectProc)
  let g1aFi ← mustLoadFi "lfk"
    (loadFastInterpPolyProgram lfkUnit "lfk_check_bytes" lfkProc)
  let dirKernels ← match FastInterp.compile lfkDirectMod with
    | .ok P => pure (recognizeProgLimbKernels P).size
    | .error e => throw (IO.userError s!"lfkDirect compile failed: {reprStr e}")
  let (_, _, g1aJit) ← loadX64CodeImage lfkImg "lfk_check_bytes"
  let (dirImg, _, _, dirJit) ← loadX64ModuleProgram lfkDirectMod "lfk_direct_check_bytes"
  IO.println <|
    s!"SETUP\tdir_fi_setup_ms={dirFi.initNs.toFloat / 1e6}\tdir_fi_kernels={dirKernels}" ++
    s!"\tg1a_jit_load_ms={g1aJit.initNs.toFloat / 1e6}\tg1a_jit_bytes={lfkImg.text.size}" ++
    s!"\tdir_jit_load_ms={dirJit.initNs.toFloat / 1e6}\tdir_jit_bytes={dirImg.text.size}"

  for n in [20, 35, 50] do
    let satProb := encodeLfkProb n (mkWeightedCycleSat n)
    let wl := lfkDirectWorkBytes n 1
    let _ ← measureProgBestMs dirFi "lfk_direct_check_bytes" (grindWasmAbi wl)
      #[satProb, .empty] 1 1 0
    let _ ← measureProgBestMs dirJit "lfk_direct_check_bytes" (grindWasmAbi wl)
      #[satProb, .empty] 1 1 0
  IO.println "SAT_CHECK\tLinarith_20_SAT,Linarith_35_SAT,Linarith_50_SAT\tOK(rc=0 on FI+JIT)"

  let runCase (label : String) (g1aWl dirWl : Nat)
      (mkProbCert : Unit → ByteArray × ByteArray) (mkProbOnly : Unit → ByteArray)
      (g1aFiIters g1aJitIters dirFiIters dirJitIters : Nat) : IO Unit := do
    let (probBA, certBA, _, g1aEncMs) ← benchEncodePair mkProbCert
    let (dirProbBA, _, dirEncMs) ← benchEncodeSingle mkProbOnly
    let g1aFiMs ← measureProgBestMs g1aFi "lfk_check_bytes" (lfkAbi g1aWl)
      #[probBA, certBA] 5 g1aFiIters 1
    let g1aJitMs ← measureProgBestMs g1aJit "lfk_check_bytes" (lfkAbi g1aWl)
      #[probBA, certBA] 5 g1aJitIters 1
    let dirFiMs ← measureProgBestMs dirFi "lfk_direct_check_bytes" (grindWasmAbi dirWl)
      #[dirProbBA, .empty] 5 dirFiIters 1
    let dirJitMs ← measureProgBestMs dirJit "lfk_direct_check_bytes" (grindWasmAbi dirWl)
      #[dirProbBA, .empty] 5 dirJitIters 1
    IO.println <|
      s!"ROW\t{label}\t{g1aEncMs}\t{g1aFiMs}\t{g1aJitMs}\t{dirEncMs}\t{dirFiMs}\t{dirJitMs}"

  for n in [20, 35, 50] do
    runCase s!"Linarith_{n}" (lfkWorkBytes n 1) (lfkDirectWorkBytes n 1)
      (fun () => let (hs, ws) := mkWeightedCycle n; (encodeLfkProb n hs, encodeLfkCertI64 ws))
      (fun () => let (hs, _) := mkWeightedCycle n; encodeLfkProb n hs)
      50 100 3 20

  for k in [10, 40, 85] do
    let nVars := 2 * k + 2
    let maxLimbs := (2 * k) / 64 + 1
    let dirFiIters := if k ≤ 40 then 3 else 1
    let dirJitIters := if k ≤ 40 then 10 else 3
    runCase s!"lin_bigchain3_{k}" (lfkWorkBytes nVars maxLimbs) (lfkDirectWorkBytes nVars maxLimbs)
      (fun () =>
        let (nv, hs, ws) := mkPow3Chain k
        (encodeLfkProb nv hs, encodeLfkCertBig ws maxLimbs))
      (fun () => let (nv, hs, _) := mkPow3Chain k; encodeLfkProb nv hs)
      10 50 dirFiIters dirJitIters

private def runG1Mode (refBin : String) : IO Unit := do
  let lfkFi ← mustLoadFi "lfk"
    (loadFastInterpPolyProgram lfkUnit "lfk_check_bytes" lfkProc)
  let ordFi ← mustLoadFi "order"
    (loadFastInterpPolyProgram orderUnit "order_check_unsat_bytes" orderProc)
  let lfkKernels ← match FastInterp.compile lfkUnit.mod with
    | .ok P => pure (recognizeProgLimbKernels P).size
    | .error e => throw (IO.userError s!"lfk compile failed: {reprStr e}")
  let (_, _, lfkJit) ← loadX64CodeImage lfkImg "lfk_check_bytes"
  let (_, _, ordJit) ← loadX64CodeImage orderImg "order_check_unsat_bytes"
  IO.println <|
    s!"SETUP\tfi_lfk_ms={lfkFi.initNs.toFloat / 1e6}\tfi_lfk_kernels={lfkKernels}" ++
    s!"\tfi_ord_ms={ordFi.initNs.toFloat / 1e6}" ++
    s!"\tjit_lfk_ms={lfkJit.initNs.toFloat / 1e6}\tjit_lfk_bytes={lfkImg.text.size}" ++
    s!"\tjit_ord_ms={ordJit.initNs.toFloat / 1e6}\tjit_ord_bytes={orderImg.text.size}"

  let runLfkCase (label : String) (workLen : Nat)
      (mkProbCert : Unit → ByteArray × ByteArray) (fiIters jitIters cIters : Nat) : IO Unit := do
    let (probBA, certBA, _, encMs) ← benchEncodePair mkProbCert
    let fiMs ← measureProgBestMs lfkFi "lfk_check_bytes" (lfkAbi workLen)
      #[probBA, certBA] 5 fiIters 1
    let jitMs ← measureProgBestMs lfkJit "lfk_check_bytes" (lfkAbi workLen)
      #[probBA, certBA] 5 jitIters 1
    let cMs ← benchClangRef refBin "lfk" probBA certBA workLen cIters
    IO.println s!"ROW\t{label}\t{encMs}\t{fiMs}\t{jitMs}\t{cMs}"

  for n in [6, 12, 20, 30, 35, 50] do
    runLfkCase s!"lin_cycle_{n}" (lfkWorkBytes n 1)
      (fun () => let (hs, ws) := mkWeightedCycle n; (encodeLfkProb n hs, encodeLfkCertI64 ws))
      50 100 2000

  for k in [10, 40, 85] do
    let nVars := 2 * k + 2
    let maxLimbs := (2 * k) / 64 + 1
    runLfkCase s!"lin_bigchain3_{k}" (lfkWorkBytes nVars maxLimbs)
      (fun () =>
        let (nv, hs, ws) := mkPow3Chain k
        (encodeLfkProb nv hs, encodeLfkCertBig ws maxLimbs))
      10 50 1000

  for n in [20, 50, 100] do
    let label := s!"ord_cycle_{n}"
    let wl := orderWorkBytes n
    let (probBA, _, encMs) ← benchEncodeSingle (fun () => encodeOrderProb n (mkOrderNegCycle n))
    let fiMs ← measureProgBestMs ordFi "order_check_unsat_bytes" (orderAbi wl)
      #[probBA, .empty] 5 50 1
    let jitMs ← measureProgBestMs ordJit "order_check_unsat_bytes" (orderAbi wl)
      #[probBA, .empty] 5 100 1
    let cMs ← benchClangRef refBin "ord" probBA .empty wl 1000
    IO.println s!"ROW\t{label}\t{encMs}\t{fiMs}\t{jitMs}\t{cMs}"

public def main (args : List String) : IO Unit := do
  match args with
  | ["--direct"] => runDirectMode
  | _ => runG1Mode (args.head?.getD "./lfk_order_ref")
