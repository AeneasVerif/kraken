/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FastInterp.RB64
import LeanQbe.T.FastInterp.RB64.Statements
import LeanQbe.T.FastInterp.RB64.E2ELemmas
import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.FastInterp.Realization
import LeanQbe.T.Examples.Native.Collatz
import LeanQbe.T.Examples.FastInterp.BenchCollatz
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.FastInterp.RB64
meta import LeanQbe.T.FastInterp.RB64.E2ELemmas
meta import LeanQbe.T.FastInterp.Entry
meta import LeanQbe.T.FastInterp.Realization
meta import LeanQbe.T.Examples.Native.Collatz
meta import LeanQbe.T.Examples.FastInterp.BenchCollatz
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# RB64-PR6 End-to-End Composed Soundness, Wiring & Axiom Tests (`RB64E2ESoundTest`)

Validates the final closed `QBE IR → RB64 → SlotAlloc → CopyProp → Fuse → FuseAmode → Pack64VM`
verified compiler and VM stack:
1. Type-level composition checks for `compileModule_sound`, `VerifiedModProp.ofRB64`,
   `VerifiedProg.ofRB64`, `Verified6.ofSpecRB64`, `Verified.ofSpecRB64`, `compileVM_runLIR_sound`,
   `compileVM_runPackedSafe_sound`, `compileModuleToVM_runPackedSafe_sound`, `compileToPack64RB64`,
   and `FastInterpRealization.compile` with `{ frontend := .rb64 }` (`runChecked_returns`).
2. Runtime `#guard` end-to-end execution parity on `collatzUnit` (`FastInterpRealization` RB64 vs
   legacy, `runChecked`) and `collatzFiMod` (`Verified6.ofSpecRB64`, `compileToPack64RB64`,
   `runFastInterpPackedRc`, `cp.isReady`).
3. Strict `<= std3` axiom audit via `#assert_std3`, `#guard_msgs in #print axioms`,
   `AxiomAudit.checkDeclsStd3`, and `AxiomAudit.checkAllowedAxioms`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterp.RB64E2ESoundTest

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.FastInterp
open LeanQbe.T.FastInterp.RB64
open LeanQbe.T.FastInterp.QbeToRB64
open LeanQbe.T.Examples.Native.Collatz
open LeanQbe.T.Examples.FastInterp

/-! ## 1. Proof-Level End-to-End Composition Checks -/

example : CompileModuleSound := RB64.compileModule_sound

example {M : Module} {P : FastInterp.Prog} (hc : RB64.compileModuleToLIR M = .ok P) :
    VerifiedModProp M (FastInterp.fuse (FastInterp.slotAlloc P)) :=
  RB64.qbe_to_optLir_rb64_verifiedModProp hc

/-- Proof-carrying `Verified6.ofSpecRB64` + `slotAlloc` + `fuse` + `Pack64` postcondition theorem
on `collatzFiMod` (`<= std3`, zero kernel unfolding). -/
theorem collatzFi_rb64_packed_rc_sound {P : FastInterp.Prog}
    (hc : RB64.compileModuleToLIR collatzFiMod = .ok P)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    let V0 := Verified6.ofSpecRB64 collatzFiMod_ok rfl
      (entry_mem_linkEntry collatzMod collatzFiFn collatzFiExtern) collatzFi_spec6At hc
    let V := V0.slotAlloc.fuse
    ∃ (mem' : ByteArray) (m' : Mem 64),
      mem'.size = bs1.size + bs2.size + n ∧
      MemRefines mem' m' ∧
      V.Post bs1.data.toList bs2.data.toList n
        (runFastInterpPackedRc V V.pack64 bs1 bs2 n trivial hFit).toBitVec m' :=
  runFastInterpPackedRc_post _ _ bs1 bs2 n trivial hFit

/-- End-to-end `FastInterpRealization` soundness for `collatzUnit` compiled via
`{ frontend := .rb64 }` (`<= std3`). -/
theorem collatzUnit_rb64_runChecked_returns
    (fi : FastInterpRealization collatzUnit)
    (n fuel : UInt64) :
    let hFit : arenaTotalBytes #[] (collatzProc n fuel).abi.scratch < USize.size := USize.size_pos
    let hdom : (collatzProc n fuel).dom ((#[] : Array ByteArray).map (·.data.toList)) = true := by
      simpa [collatzProc] using collatzDom_empty n fuel
    let res := fi.runChecked (collatzProc n fuel) rfl #[] hdom hFit
    (collatzProc n fuel).Returns ((#[] : Array ByteArray).map (·.data.toList))
      ⟨res.1.toBitVec, res.2.map (·.data.toList)⟩ :=
  fi.runChecked_returns (collatzProc n fuel) rfl #[]
    (by simpa [collatzProc] using collatzDom_empty n fuel) USize.size_pos

/-! ## 2. Runtime End-to-End Execution Guards (`RB64 == Legacy`) -/

-- `FastInterpRealization.compile` with `{ frontend := .rb64 }` and `compileRB64Strict` on
-- `collatzUnit`, checking `runChecked` bit-for-bit parity against `.legacy`!
#guard
  let hFit : arenaTotalBytes #[] (collatzProc 27 200).abi.scratch < USize.size := USize.size_pos
  match FastInterpRealization.compile collatzUnit rfl { frontend := .legacy },
        FastInterpRealization.compile collatzUnit rfl { frontend := .rb64 },
        FastInterpRealization.compileRB64Strict collatzUnit rfl with
  | .ok fiLeg, .ok fiRb, .ok fiStrict =>
    let cases : List (UInt64 × UInt64 × UInt64) :=
      [(6, 8, 1), (27, 200, 1), (27, 50, 0), (837799, 1000, 1)]
    cases.all fun (n, fuel, exp) =>
      let hdom : (collatzProc n fuel).dom (Array.map (fun x : ByteArray => x.data.toList) #[]) =
          true := by simpa [collatzProc] using collatzDom_empty n fuel
      let rLeg := (fiLeg.runChecked (collatzProc n fuel) rfl #[] hdom hFit).1
      let rRb := (fiRb.runChecked (collatzProc n fuel) rfl #[] hdom hFit).1
      let rSt := (fiStrict.runChecked (collatzProc n fuel) rfl #[] hdom hFit).1
      rLeg == exp && rRb == exp && rSt == exp
  | _, _, _ => false

-- `Verified6.ofSpecRB64` + `compileToPack64RB64` end-to-end on `collatzFiMod`.
#guard
  match hC : RB64.compileModuleToLIR collatzFiMod, RB64.compileToPack64RB64 collatzFiMod false with
  | .ok _, .ok vp =>
    let V0 := Verified6.ofSpecRB64 collatzFiMod_ok rfl
      (entry_mem_linkEntry collatzMod collatzFiFn collatzFiExtern) collatzFi_spec6At hC
    let V := V0.slotAlloc.fuse
    let pp := V.pack64
    let bs1 := mkFiInput1 27 200 ByteArray.empty
    let bs2 := ByteArray.empty
    if hFit : bs1.size + bs2.size + 0 < USize.size then
      let rc := runFastInterpPackedRc V pp bs1 bs2 0 trivial hFit
      rc == 1 && vp.cp.isReady && checkPacked V.P pp
    else
      false
  | _, _ => false

/-! ## 3. Strict `<= std3` Kernel Axiom Audits -/

-- Pure `0`-`@[extern]`, `0`-`Task` end-to-end headlines (`#assert_std3` + `checkDeclsStd3`):
#assert_std3 LeanQbe.T.FastInterp.FiFrontend
#assert_std3 LeanQbe.T.FastInterp.FiCompileOpts
#assert_std3 LeanQbe.T.FastInterp.RB64.compileModule_sound
#assert_std3 LeanQbe.T.FastInterp.RB64.compileModuleToLIR_spec
#assert_std3 LeanQbe.T.FastInterp.RB64.qbe_to_fusedLir_rb64_verifiedModProp
#assert_std3 LeanQbe.T.FastInterp.RB64.qbe_to_fusedLir_rb64_sound
#assert_std3 LeanQbe.T.FastInterp.RB64.rb64_to_fusedLir_sound
#assert_std3 LeanQbe.T.FastInterp.RB64.rb64_to_optRB64_toFI_sound
#assert_std3 LeanQbe.T.FastInterp.VerifiedModProp.ofRB64Split
#assert_std3 LeanQbe.T.FastInterp.VerifiedModProp.ofRB64Prog
#assert_std3 LeanQbe.T.FastInterp.VerifiedModProp.ofRB64Opt
#assert_std3 LeanQbe.T.FastInterp.VerifiedModProp.ofRB64
#assert_std3 LeanQbe.T.FastInterp.VerifiedMod.ofRB64Opt
#assert_std3 LeanQbe.T.FastInterp.VerifiedMod.ofRB64
#assert_std3 LeanQbe.T.FastInterp.VerifiedProg.ofVerifiedModProp
#assert_std3 LeanQbe.T.FastInterp.VerifiedProg.ofRB64

#eval LeanQbeTest.T.Common.AxiomAudit.checkDeclsStd3 [
  ``LeanQbe.T.FastInterp.FiFrontend,
  ``LeanQbe.T.FastInterp.FiCompileOpts,
  ``LeanQbe.T.FastInterp.RB64.compileModule_sound,
  ``LeanQbe.T.FastInterp.RB64.compileModuleToLIR_spec,
  ``LeanQbe.T.FastInterp.RB64.qbe_to_fusedLir_rb64_verifiedModProp,
  ``LeanQbe.T.FastInterp.RB64.qbe_to_fusedLir_rb64_sound,
  ``LeanQbe.T.FastInterp.RB64.rb64_to_fusedLir_sound,
  ``LeanQbe.T.FastInterp.RB64.rb64_to_optRB64_toFI_sound,
  ``LeanQbe.T.FastInterp.VerifiedModProp.ofRB64Split,
  ``LeanQbe.T.FastInterp.VerifiedModProp.ofRB64Prog,
  ``LeanQbe.T.FastInterp.VerifiedModProp.ofRB64Opt,
  ``LeanQbe.T.FastInterp.VerifiedModProp.ofRB64,
  ``LeanQbe.T.FastInterp.VerifiedMod.ofRB64Opt,
  ``LeanQbe.T.FastInterp.VerifiedMod.ofRB64,
  ``LeanQbe.T.FastInterp.VerifiedProg.ofVerifiedModProp,
  ``LeanQbe.T.FastInterp.VerifiedProg.ofRB64
]

-- Full `SlotAlloc` / `Pack64VM` (`ByteArrayLE`) / `Task.spawn` end-to-end theorems (`<= std3`):

/-- info:
'LeanQbe.T.FastInterp.RB64.qbe_to_optLir_rb64_verifiedModProp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.RB64.qbe_to_optLir_rb64_verifiedModProp

/-- info:
'LeanQbe.T.FastInterp.RB64.qbe_to_optLir_rb64_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.RB64.qbe_to_optLir_rb64_sound

/-- info:
'LeanQbe.T.FastInterp.RB64.rb64_to_optLir_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.RB64.rb64_to_optLir_sound

/-- info:
'LeanQbe.T.FastInterp.RB64.compileVM_runLIR_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.RB64.compileVM_runLIR_sound

/-- info:
'LeanQbe.T.FastInterp.RB64.compileVM_runPackedSafe_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.RB64.compileVM_runPackedSafe_sound

/-- info:
'LeanQbe.T.FastInterp.RB64.compileVM_kernelCheckPackedCompat'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.RB64.compileVM_kernelCheckPackedCompat

/-- info:
'LeanQbe.T.FastInterp.RB64.compileModuleToVM_verifiedModProp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.RB64.compileModuleToVM_verifiedModProp

/-- info:
'LeanQbe.T.FastInterp.RB64.compileModuleToVM_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.RB64.compileModuleToVM_sound

/-- info:
'LeanQbe.T.FastInterp.RB64.compileModuleToVM_runPackedSafe_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.RB64.compileModuleToVM_runPackedSafe_sound

/-- info:
'LeanQbe.T.FastInterp.RB64.compileToPack64RB64_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.RB64.compileToPack64RB64_sound

/-- info:
'LeanQbe.T.FastInterp.FastInterpRealization.compileRB64Strict'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.FastInterpRealization.compileRB64Strict

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``LeanQbe.T.FastInterp.RB64.qbe_to_optLir_rb64_verifiedModProp,
  ``LeanQbe.T.FastInterp.RB64.qbe_to_optLir_rb64_sound,
  ``LeanQbe.T.FastInterp.RB64.rb64_to_optLir_sound,
  ``LeanQbe.T.FastInterp.RB64.compileModulePar_wf,
  ``LeanQbe.T.FastInterp.RB64.compileModulePar_sound,
  ``LeanQbe.T.FastInterp.RB64.compileModuleToLIRPar_eq,
  ``LeanQbe.T.FastInterp.RB64.compileVM_shape,
  ``LeanQbe.T.FastInterp.RB64.compileVM_runLIR_sound,
  ``LeanQbe.T.FastInterp.RB64.compileVMPar_eq,
  ``LeanQbe.T.FastInterp.RB64.compileVM_runPackedSafe_sound,
  ``LeanQbe.T.FastInterp.RB64.compileVM_kernelCheckPackedCompat,
  ``LeanQbe.T.FastInterp.RB64.compileModuleToVM_verifiedModProp,
  ``LeanQbe.T.FastInterp.RB64.compileModuleToVM_sound,
  ``LeanQbe.T.FastInterp.RB64.compileModuleToVMPar_eq,
  ``LeanQbe.T.FastInterp.RB64.compileModuleToVM_runPackedSafe_sound,
  ``LeanQbe.T.FastInterp.RB64.compileToPack64RB64,
  ``LeanQbe.T.FastInterp.RB64.compileToPack64RB64_sound,
  ``LeanQbe.T.FastInterp.Verified6.ofVerifiedModProp,
  ``LeanQbe.T.FastInterp.Verified6.ofSpecRB64,
  ``LeanQbe.T.FastInterp.Verified.ofSpecRB64,
  ``LeanQbe.T.FastInterp.compileAutoParRB64,
  ``LeanQbe.T.FastInterp.compileAutoParRB64Opt,
  ``LeanQbe.T.FastInterp.FastInterpRealization.compile,
  ``LeanQbe.T.FastInterp.FastInterpRealization.compileRB64Strict,
  ``collatzFi_rb64_packed_rc_sound,
  ``collatzUnit_rb64_runChecked_returns
]

end LeanQbeTest.T.FastInterp.RB64E2ESoundTest
