/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FastInterp.ParallelCompile
import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.FastInterp.SlotAllocLemmas
import LeanQbe.T.Examples.FastInterp.SolverInstances
import LeanQbe.T.Examples.FastInterp.KissatFiPrepass
import LeanQbe.T.Examples.FastInterp.BigNumFiPrepass
import LeanQbe.T.Examples.FastInterp.Kit
import LeanQbe.T.Examples.FastInterp.KitLemmas
import LeanQbe.T.Examples.LratBytes.Ref.Format
import LeanQbe.T.Notation
meta import LeanQbe.T.FastInterp.ParallelCompile
meta import LeanQbe.T.FastInterp.Entry
meta import LeanQbe.T.FastInterp.SlotAllocLemmas
meta import LeanQbe.T.Examples.FastInterp.SolverInstances
meta import LeanQbe.T.Examples.FastInterp.KissatFiPrepass
meta import LeanQbe.T.Examples.FastInterp.BigNumFiPrepass
meta import LeanQbe.T.Examples.FastInterp.Kit
meta import LeanQbe.T.Examples.FastInterp.KitLemmas
meta import LeanQbe.T.Examples.LratBytes.Ref.Format
meta import LeanQbe.T.Examples.Kissat.Proofs.Full
meta import LeanQbe.T.Notation

/-!
# FastInterp Parallel Compilation Differential Test & Axiom Audit (`FastInterpParallelTest`)

Verifies `LeanQbe.T.FastInterp.ParallelCompile`:
1. Propositional pipeline equivalence and `Verified6` composition with zero new soundness theorems
   (`fiPrepassPar_eq`, `compilePar_eq`, `slotAllocPar_eq`, `fusePar_eq`);
2. Live `#guard` differential checks (`parallel == sequential`) on:
   * `lratBytesModule` (threshold fallback, forced `workers = 4, threshold = 1`, single-worker,
     `workers = 0`, plus live `runFastInterpRc` `accept = 1` / `reject = 0`),
   * `81`-fn `bignumFiMod` + `bignumFiPlan`,
   * `455`-fn `kissatFiMod` + `kissatFiPlan` (`Prog` bit-identity + `sat3` SAT model re-check +
     `php(3,2)` UNSAT `rc = 20`);
3. Single-line `#print axioms` audit (`<= std3`, `0` `unsafe`) on every exported symbol.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterpParallelTest

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.FastInterp
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Kissat.Src.Full (kissatModule)
open LeanQbe.T.Examples.Kissat.Proofs.Full

private def toBA (xs : List UInt8) : ByteArray :=
  ByteArray.mk xs.toArray

private def extractKissatModelFromMem (len1 len2 : Nat) (mem' : ByteArray) : ByteArray :=
  let workOff := fiInnerWorkPtrNat len1 len2
  if workOff + 2376 > mem'.size then
    ByteArray.empty
  else
    let workPtr := UInt64.ofNat workOff
    let mv := (fiReadU64LEBA mem' (workOff + 2304)).toNat
    let valsPtr := fiReadU64LEBA mem' (workOff + 2368)
    if mv == 0 || valsPtr < workPtr then
      ByteArray.empty
    else
      let valsOff := (valsPtr - workPtr).toNat
      let start := workOff + valsOff
      let stop := start + 2 * mv
      if stop ≤ mem'.size then mem'.extract start stop else ByteArray.empty

private def sat3DimacsStr : String :=
  "p cnf 3 3\n1 2 0\n-1 3 0\n-2 -3 0\n"

private def mkPhpDimacs (pigeons holes : Nat) : String :=
  let nvars := pigeons * holes
  let atLeastOne : List String :=
    (List.range pigeons).map fun i =>
      let lits := (List.range holes).map fun j => s!"{i * holes + j + 1}"
      String.intercalate " " lits ++ " 0"
  let atMostOne : List String :=
    (List.range holes).flatMap fun j =>
      (List.range pigeons).flatMap fun i1 =>
        (List.range pigeons).filterMap fun i2 =>
          if i1 < i2 then
            some s!"-{i1 * holes + j + 1} -{i2 * holes + j + 1} 0"
          else none
  let cls := atLeastOne ++ atMostOne
  s!"p cnf {nvars} {cls.length}\n" ++ String.intercalate "\n" cls ++ "\n"

private def fullOptPipeline (plan? : Option InlPlan) (M : Module) : Except CompileError Prog := do
  let M' := match plan? with | some pl => fiPrepass pl M | none => fiPrepassNoInl M
  let P0 ← FastInterp.compile M'
  pure (FastInterp.fuse (FastInterp.slotAlloc P0))

private def fullOptPipelinePar (plan? : Option InlPlan) (M : Module)
    (workers threshold : Nat) : Except CompileError Prog := do
  let M' := match plan? with
    | some pl => fiPrepassPar pl M workers threshold
    | none => fiPrepassNoInlPar M workers threshold
  let P0 ← compilePar M' workers threshold
  pure (fusePar (slotAllocPar P0 workers threshold) workers threshold)

private theorem fullOptPipelinePar_eq (plan? : Option InlPlan) (M : Module)
    (workers threshold : Nat) :
    fullOptPipelinePar plan? M workers threshold = fullOptPipeline plan? M := by
  cases plan? with
  | none =>
    simp [fullOptPipelinePar, fullOptPipeline, fiPrepassNoInlPar_eq, compilePar_eq,
      slotAllocPar_eq, fusePar_eq]
  | some pl =>
    simp [fullOptPipelinePar, fullOptPipeline, fiPrepassPar_eq, compilePar_eq,
      slotAllocPar_eq, fusePar_eq]

private def checkSameCompiled (plan? : Option InlPlan) (M : Module)
    (workers threshold : Nat) : Bool :=
  match fullOptPipelinePar plan? M workers threshold, fullOptPipeline plan? M with
  | .ok pPar, .ok pSer => pPar == pSer
  | _, _ => false

/-! ## 1. Differential Equality: LRAT (`lratBytesModule`) -/

#guard
  checkSameCompiled none lratBytesModule defaultParWorkers defaultParThreshold &&
    checkSameCompiled none lratBytesModule 4 1 &&
    checkSameCompiled none lratBytesModule 1 1 &&
    checkSameCompiled none lratBytesModule 0 0

#guard
  let Mpar := fiPrepassNoInlPar lratBytesModule 4 1
  match hC : compilePar Mpar 4 1 with
  | .error _ => false
  | .ok P0 =>
    let P1 := slotAllocPar P0 4 1
    let P2 := fusePar P1 4 1
    have hM' : Mpar = fiPrepassNoInl lratBytesModule := fiPrepassNoInlPar_eq lratBytesModule 4 1
    have hCSeq : FastInterp.compile Mpar = .ok P0 :=
      (compilePar_eq Mpar 4 1).symm.trans hC
    let V0 := Verified6.ofPrepassNoInlEq (M' := Mpar) hM'
      lratBytesExactEnv_moduleOk lratBytesModule_externs
      lratCheckBytes_mem_module lratBytes_spec6At hCSeq
    let V1 := V0.slotAllocWith P1 (slotAllocPar_eq V0.P 4 1)
    let V2 := V1.fuseWith P2 (fusePar_eq V1.P 4 1)
    let cnf := toBA nvDimacsBytes
    let prfOk := toBA nvLratAcceptBytes
    let prfBad := toBA nvLratRejectBytes
    if hOk : cnf.size + prfOk.size + 512 < USize.size then
      if hBad : cnf.size + prfBad.size + 512 < USize.size then
        runFastInterpRc V2 cnf prfOk 512 trivial hOk == 1 &&
          runFastInterpRc V2 cnf prfBad 512 trivial hBad == 0
      else false
    else false

/-! ## 2. Differential Equality: BigNum (`81`-fn `bignumFiMod` + `bignumFiPlan`) -/

#guard
  let Mser := fiPrepass bignumFiPlan bignumFiMod
  let Mpar := fiPrepassPar bignumFiPlan bignumFiMod 8 defaultParThreshold
  Mpar.fns.length == Mser.fns.length &&
    Mpar.fns.map Fn.name == Mser.fns.map Fn.name &&
    checkSameCompiled (some bignumFiPlan) bignumFiMod 8 defaultParThreshold &&
    checkSameCompiled (some bignumFiPlan) bignumFiMod defaultParWorkers defaultParThreshold

/-! ## 3. Differential Equality & Execution: Kissat (`455`-fn `kissatFiMod` + `kissatFiPlan`) -/

#guard
  let Mser := fiPrepass kissatFiPlan kissatFiMod
  let Mpar := fiPrepassPar kissatFiPlan kissatFiMod defaultParWorkers defaultParThreshold
  let sameMeta :=
    Mpar.fns.length == kissatModule.fns.length + 1 &&
    Mpar.fns.length == Mser.fns.length &&
    Mpar.fns.map Fn.name == Mser.fns.map Fn.name
  match hC : compilePar Mpar defaultParWorkers defaultParThreshold,
      FastInterp.compile Mser with
  | .ok p0Par, .ok p0Ser =>
    let p1Par := slotAllocPar p0Par defaultParWorkers defaultParThreshold
    let p1Ser := FastInterp.slotAlloc p0Ser
    let p2Par := fusePar p1Par defaultParWorkers defaultParThreshold
    let p2Ser := FastInterp.fuse p1Ser
    let eqProgs := p0Par == p0Ser && p1Par == p1Ser && p2Par == p2Ser &&
      p0Par.code.size == 130939 && p1Par.code.size == 110786 && p2Par.code.size == 74733
    have hM' : Mpar = fiPrepass kissatFiPlan kissatFiMod :=
      fiPrepassPar_eq kissatFiPlan kissatFiMod defaultParWorkers defaultParThreshold
    have hCSeq : FastInterp.compile Mpar = .ok p0Par :=
      (compilePar_eq Mpar defaultParWorkers defaultParThreshold).symm.trans hC
    let V0 := kissatFiOptDual_verified6_of hM' hCSeq
    let V1 := V0.slotAllocWith p1Par (slotAllocPar_eq V0.P defaultParWorkers defaultParThreshold)
    let V2 := V1.fuseWith p2Par (fusePar_eq V1.P defaultParWorkers defaultParThreshold)
    let workLen := 1024 * 1024
    let fuel : UInt64 := 100000000
    let satCnf := sat3DimacsStr.toUTF8
    let satBs1 := kissatFiInput1 fuel satCnf
    let unsatCnf := (mkPhpDimacs 3 2).toUTF8
    let unsatBs1 := kissatFiInput1 fuel unsatCnf
    let satOk :=
      if hSat : satBs1.size + ByteArray.empty.size + workLen < USize.size then
        runFastInterpWith V2 satBs1 ByteArray.empty workLen trivial hSat fun rc mem' =>
          rc == 10 && kissatFiRecheckModelBA satCnf (extractKissatModelFromMem satBs1.size 0 mem')
      else false
    let unsatOk :=
      if hUn : unsatBs1.size + ByteArray.empty.size + workLen < USize.size then
        runFastInterpRc V2 unsatBs1 ByteArray.empty workLen trivial hUn == 20
      else false
    sameMeta && eqProgs && satOk && unsatOk
  | _, _ => false

/-! ## 4. Single-line `#print axioms` Audit (`<= std3`) -/

#print axioms LeanQbe.T.FastInterp.defaultParThreshold
#print axioms LeanQbe.T.FastInterp.defaultParWorkers
#print axioms LeanQbe.T.FastInterp.fiPrepassNoInlPar
#print axioms LeanQbe.T.FastInterp.fiPrepassNoInlPar_eq
#print axioms LeanQbe.T.FastInterp.fiPrepassPar
#print axioms LeanQbe.T.FastInterp.fiPrepassPar_eq
#print axioms LeanQbe.T.FastInterp.compilePar
#print axioms LeanQbe.T.FastInterp.compilePar_eq
#print axioms LeanQbe.T.FastInterp.slotAllocPar
#print axioms LeanQbe.T.FastInterp.slotAllocPar_eq
#print axioms LeanQbe.T.FastInterp.fusePar
#print axioms LeanQbe.T.FastInterp.fusePar_eq

end LeanQbeTest.T.FastInterpParallelTest
