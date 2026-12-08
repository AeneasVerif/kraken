/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FastInterp.ParallelCompile
import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.FastInterp.SlotAllocLemmas
import LeanQbe.T.Examples.FastInterp.LratFiLemmas
import LeanQbe.T.Examples.FastInterp.BigNumFiPrepass
import LeanQbe.T.Examples.FastInterp.KitLemmas
import LeanQbe.T.Examples.LratBytes.Ref.Format
import LeanQbe.T.Notation
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.FastInterp.ParallelCompile
meta import LeanQbe.T.FastInterp.Entry
meta import LeanQbe.T.FastInterp.SlotAllocLemmas
meta import LeanQbe.T.Examples.FastInterp.LratFiLemmas
meta import LeanQbe.T.Examples.FastInterp.BigNumFiPrepass
meta import LeanQbe.T.Examples.FastInterp.Kit
meta import LeanQbe.T.Examples.FastInterp.KitLemmas
meta import LeanQbe.T.Examples.LratBytes.Ref.Format
meta import LeanQbe.T.Notation
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# FastInterp Parallel Compilation LRAT, BigNum & Axiom Audit (`Parallel.LratBigNum`)

Sharded from `FastInterpParallelTest` (Sections 1, 2, 4): propositional pipeline equivalence,
live `#guard` differential checks (`lratBytesModule`, `81`-fn `bignumFiMod`), and single-line
`#print axioms` audit (`<= std3`) across all `ParallelCompile` exports.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterp.Parallel.LratBigNum

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.FastInterp
open LeanQbe.T.Examples.LratBytes

private def toBA (xs : List UInt8) : ByteArray :=
  ByteArray.mk xs.toArray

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

private def lratCheckBytesFn : Fn :=
  ⟨"lrat_check_bytes", [i64, i64, i64, i64, i64, i64], [i64], lratCheckBytes⟩

private def LratFiBase0Post (cnf prf : List UInt8) (n : Nat)
    (r : BitVec 64) (m' : Mem 64) : Prop :=
  r = (if runLratCheckBytes cnf prf n then 1#64 else 0#64) ∧
  (r = 1#64 → ∃ f : CNF Nat, parseDimacs cnf = some f ∧ f.Unsat) ∧
  (bytes 0#64 cnf ⋆ bytes (fiPtr2 cnf.length) prf ⋆
    region (fiPtrOut cnf.length prf.length) n) m'

private theorem lratBytes_spec6At :
    Spec6At lratBytesExactEnv lratBytesModule lratCheckBytesFn
      (fun _ _ _ => True) LratFiBase0Post := by
  refine ⟨⟨rfl, rfl⟩, fun bs1 bs2 n _ hfit => ?_⟩
  exact lrat_check_bytes_base0_unsat_wp bs1 bs2 n hfit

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

/-! ## 3. Single-line `#print axioms` Audit (`<= std3`) -/

#assert_std3 LeanQbe.T.FastInterp.defaultParThreshold
#assert_std3 LeanQbe.T.FastInterp.defaultParWorkers
#assert_std3 LeanQbe.T.FastInterp.fiPrepassNoInlPar
#assert_std3 LeanQbe.T.FastInterp.fiPrepassNoInlPar_eq
#assert_std3 LeanQbe.T.FastInterp.fiPrepassPar
#assert_std3 LeanQbe.T.FastInterp.fiPrepassPar_eq
#assert_std3 LeanQbe.T.FastInterp.compilePar
#assert_std3 LeanQbe.T.FastInterp.compilePar_eq
#assert_std3 LeanQbe.T.FastInterp.slotAllocPar
#assert_std3 LeanQbe.T.FastInterp.slotAllocPar_eq

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``LeanQbe.T.FastInterp.fusePar, ``LeanQbe.T.FastInterp.fusePar_eq]
end LeanQbeTest.T.FastInterp.Parallel.LratBigNum
