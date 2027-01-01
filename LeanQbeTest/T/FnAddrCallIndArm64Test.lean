/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.FnAddrCallIndDualCommon
import LeanQbe.T.Arm64.Native.RealizeRo
import LeanQbe.T.Spill
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Spill
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbe.T.Arm64.Native.ByteSemRo
meta import LeanQbe.T.MainGen
meta import LeanQbe.T.Native.RoPortable
meta import LeanQbeTest.T.FnAddrCallIndDualCommon
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# End-to-End AArch64 `FN-2` `fnAddr` + `callInd` + `.data.rel.ro` Vtable Realization Test

Strictly arch-isolated leaf test (`0` Amd64/X64 imports, private imports only, `<= std3`)
certifying `fnIndMod` from `FnAddrCallIndDualCommon` onto `Arm64.Native.byteSemRoRel` via
`DirectCertGen` + `assembleArm64RoCodeImage` + `Arm64.Native.realizeGenStratified`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FnAddrCallIndArm64Test

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.Native LeanQbe.T.Arm64.AsmV2
open LeanQbeTest.T.FnAddrCallIndDualCommon

/-! ## 1. Compile-Time Arch-Isolation Guard (`0` X64 Imports) -/

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show CoreM Unit from checkEnvNoX64OrVll "FnAddrCallIndArm64Test"
end

/-! ## 2. Unified `DirectCertGen` Compilation & AArch64 `RoCodeImage` Assembly -/

private def armFnIndHints : List armIsa.Hints :=
  by_elab
    let h1 := Spill.hints armIsa fnAdd7 []
    let h2 := Spill.hints armIsa fnAdd3 []
    let h3 := Spill.hints armIsa fnDispatchInd []
    return Lean.toExpr [h1, h2, h3]

private def armFnIndRaw : List Kraken.AArch64.Directive × List (Sym × Nat) :=
  by_elab
    match compileModuleGenDirectAux fnIndCtx armIsa armIsa.frame.raBytes [] [] 0
        fnIndMod.fns armFnIndHints with
    | .ok p => return Lean.toExpr p
    | .error e => throwError "armFnIndRaw compile failed: {e}"

private def armFnIndCode : List Kraken.AArch64.Directive := armFnIndRaw.1
private def armFnIndBounds : List (Sym × Nat) := armFnIndRaw.2

private theorem armFnInd_dir :
    compileModuleGenDirectAux fnIndCtx armTarget.toIsa armTarget.frame.raBytes [] [] 0
      fnIndMod.fns armFnIndHints = .ok (armFnIndCode, armFnIndBounds) := by
  t_kernel_rfl

private theorem armFnInd_bounds_le : ∀ p ∈ armFnIndBounds, p.2 ≤ 2048 := by
  intro p hp
  have hall : armFnIndBounds.all (fun q => Nat.ble q.2 2048) = true := by t_kernel_rfl
  exact Nat.le_of_ble_eq_true (List.all_eq_true.mp hall p hp)

private def armFnIndCert :
    DirectCertGen armTarget fnIndCtx fnIndMod [] [] 0 2048 :=
  DirectCertGen.ofSingle armFnIndHints armFnIndCode armFnIndBounds armFnInd_dir armFnInd_bounds_le

private theorem armFnIndCert_code_eq : armFnIndCert.code = armFnIndCode :=
  List.append_nil _

private theorem armFnIndCert_bounds_eq : armFnIndCert.bounds = armFnIndBounds :=
  List.append_nil _

private theorem armFnInd_abiClean : abiClean armFnIndCert.code = true := by
  rw [armFnIndCert_code_eq]; t_kernel_rfl

private theorem armFnInd_noLitAddr : noLitAddrProgRo armFnIndCert.code = true := by
  rw [armFnIndCert_code_eq]; t_kernel_rfl

private theorem armFnIndBounds_len : armFnIndBounds.length = 3 := by t_kernel_rfl

private theorem armPreCalleeBounds_le :
    (armFnIndBounds.take 2).all (fun p => Nat.ble p.2 indBudgetVal) = true := by
  t_kernel_rfl

private def armFnIndBuilt (img : RoCodeImage) : Prop :=
  (∃ ablob, assembleArm64RoCodeImage fnIndExports armFnIndCert.code fnIndMod.rodata =
    .ok (img, ablob)) ∧
  checkRoImgConformsAt img fnIndMod.rodata = true

private def armFnIndBuildOk : Bool :=
  match assembleArm64RoCodeImage fnIndExports armFnIndCode fnIndMod.rodata with
  | .ok (img, _) => img.nxValid fnIndExports && checkRoImgConformsAt img fnIndMod.rodata
  | .error _ => false

#guard armFnIndBuildOk

/-! ## 3. Closed Host-Free AArch64 `byteSemRoRel` Realization & Concrete Witnesses (`<= std3`) -/

private noncomputable def armFnIndRealization {img : RoCodeImage} (hbuilt : armFnIndBuilt img) :
    RealizationRoAt Arm64.Native.byteSemRoRel fnIndMod (fnIndEnv armFnIndBounds)
      (stratifiedCodeSpec fnIndMod (fnIndEnv armFnIndBounds) indBudgetVal armFnIndCert.bounds) :=
  Arm64.Native.realizeGenStratified fnIndMod (fnIndEnv armFnIndBounds) armFnIndCert
    (by unfold maxNativeStack; decide) (by decide) (by decide)
    fnIndExports img hbuilt.1.choose hbuilt.1.choose_spec
    (RoImgConformsAt.of_check hbuilt.2) armFnInd_abiClean armFnInd_noLitAddr
    (fnInd_realization_hfns armFnIndCert_bounds_eq)
    (fnInd_realization_hfnBody armFnIndBounds_len armFnIndCert_bounds_eq)

theorem arm64_fnAddr_callInd_byteSemRoRel_spec {img : RoCodeImage} (hbuilt : armFnIndBuilt img) :
    img.Spec Arm64.Native.byteSemRoRel indDom "dispatch_ind" indAbi indPost :=
  fnAddr_callInd_spec_of (armFnIndRealization hbuilt)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    armFnIndBounds_len armPreCalleeBounds_le armFnIndCert_bounds_eq

/-- Concrete input `#[[0x03]]`: `add7(3) = 10`, `add3(10, 10, 5) = 25` (`0x19#64`). -/
theorem arm64_fnAddr_callInd_returns_03 {img : RoCodeImage} (hbuilt : armFnIndBuilt img) :
    ∃ obs, img.Returns Arm64.Native.byteSemRoRel "dispatch_ind" indAbi #[[0x03]] obs ∧
      obs.rc = 25#64 ∧ obs.outs = #[] :=
  fnAddr_callInd_returns_03_of (armFnIndRealization hbuilt)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    armFnIndBounds_len armPreCalleeBounds_le armFnIndCert_bounds_eq

/-- Concrete input `#[[0x0a]]`: `add7(10) = 17`, `add3(17, 17, 5) = 39` (`0x27#64`). -/
theorem arm64_fnAddr_callInd_returns_0a {img : RoCodeImage} (hbuilt : armFnIndBuilt img) :
    ∃ obs, img.Returns Arm64.Native.byteSemRoRel "dispatch_ind" indAbi #[[0x0a]] obs ∧
      obs.rc = 39#64 ∧ obs.outs = #[] :=
  fnAddr_callInd_returns_0a_of (armFnIndRealization hbuilt)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    armFnIndBounds_len armPreCalleeBounds_le armFnIndCert_bounds_eq

#assert_std3 fnInd_realization_hfns
#assert_std3 fnInd_realization_hfnBody
#assert_std3 fnInd_callSpec
#assert_std3 arm64_fnAddr_callInd_byteSemRoRel_spec
#assert_std3 arm64_fnAddr_callInd_returns_03
#assert_std3 arm64_fnAddr_callInd_returns_0a

end LeanQbeTest.T.FnAddrCallIndArm64Test
