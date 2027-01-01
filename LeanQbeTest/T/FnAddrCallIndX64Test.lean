/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.FnAddrCallIndDualCommon
import LeanQbe.T.Amd64.Native.RealizeRo
import LeanQbe.T.Spill
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Spill
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Amd64.Native.ByteSemRo
meta import LeanQbe.T.MainGen
meta import LeanQbe.T.Native.RoPortable
meta import LeanQbeTest.T.FnAddrCallIndDualCommon
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# End-to-End x86-64 `FN-2` `fnAddr` + `callInd` + `.data.rel.ro` Vtable Realization Test

Strictly arch-isolated leaf test (`0` Arm64 imports, private imports only, `<= std3`) certifying
`fnIndMod` from `FnAddrCallIndDualCommon` onto `Amd64.Native.byteSemRoRel` via `DirectCertGen` +
`assembleX64RoCodeImage` + `Amd64.Native.realizeGenStratified`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FnAddrCallIndX64Test

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native LeanQbe.T.Amd64.AsmV2
open LeanQbeTest.T.FnAddrCallIndDualCommon

/-! ## 1. Compile-Time Arch-Isolation Guard (`0` Arm64 Imports) -/

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show CoreM Unit from checkEnvNoArmOrVll "FnAddrCallIndX64Test"
end

/-! ## 2. Unified `DirectCertGen` Compilation & x86-64 `RoCodeImage` Assembly -/

private def x64FnIndHints : List x64Isa.Hints :=
  by_elab
    let h1 := Spill.hints x64Isa fnAdd7 []
    let h2 := Spill.hints x64Isa fnAdd3 []
    let h3 := Spill.hints x64Isa fnDispatchInd []
    return Lean.toExpr [h1, h2, h3]

private def x64FnIndRaw : List Kraken.X64.Directive × List (Sym × Nat) :=
  by_elab
    match compileModuleGenDirectAux fnIndCtx x64Isa x64Isa.frame.raBytes [] [] 0
        fnIndMod.fns x64FnIndHints with
    | .ok p => return Lean.toExpr p
    | .error e => throwError "x64FnIndRaw compile failed: {e}"

private def x64FnIndCode : List Kraken.X64.Directive := x64FnIndRaw.1
private def x64FnIndBounds : List (Sym × Nat) := x64FnIndRaw.2

private theorem x64FnInd_dir :
    compileModuleGenDirectAux fnIndCtx x64Target.toIsa x64Target.frame.raBytes [] [] 0
      fnIndMod.fns x64FnIndHints = .ok (x64FnIndCode, x64FnIndBounds) := by
  t_kernel_rfl

private theorem x64FnInd_bounds_le : ∀ p ∈ x64FnIndBounds, p.2 ≤ 2048 := by
  intro p hp
  have hall : x64FnIndBounds.all (fun q => Nat.ble q.2 2048) = true := by t_kernel_rfl
  exact Nat.le_of_ble_eq_true (List.all_eq_true.mp hall p hp)

private def x64FnIndCert :
    DirectCertGen x64Target fnIndCtx fnIndMod [] [] 0 2048 :=
  DirectCertGen.ofSingle x64FnIndHints x64FnIndCode x64FnIndBounds x64FnInd_dir x64FnInd_bounds_le

private theorem x64FnIndCert_code_eq : x64FnIndCert.code = x64FnIndCode :=
  List.append_nil _

private theorem x64FnIndCert_bounds_eq : x64FnIndCert.bounds = x64FnIndBounds :=
  List.append_nil _

private theorem x64FnInd_abiClean : abiClean x64FnIndCert.code = true := by
  rw [x64FnIndCert_code_eq]; t_kernel_rfl

private theorem x64FnInd_noBareRel : noBareRelLabelProg x64FnIndCert.code = true := by
  rw [x64FnIndCert_code_eq]; t_kernel_rfl

private theorem x64FnIndBounds_len : x64FnIndBounds.length = 3 := by t_kernel_rfl

private theorem x64PreCalleeBounds_le :
    (x64FnIndBounds.take 2).all (fun p => Nat.ble p.2 indBudgetVal) = true := by
  t_kernel_rfl

private def x64FnIndBuilt (img : RoCodeImage) : Prop :=
  assembleX64RoCodeImage {} fnIndExports x64FnIndCert.code fnIndMod.rodata = .ok img ∧
  checkRoImgConformsAt img fnIndMod.rodata = true

private def x64FnIndBuildOk : Bool :=
  match assembleX64RoCodeImage {} fnIndExports x64FnIndCode fnIndMod.rodata with
  | .ok img => img.nxValid fnIndExports && checkRoImgConformsAt img fnIndMod.rodata
  | .error _ => false

#guard x64FnIndBuildOk

/-! ## 3. Closed Host-Free x86-64 `byteSemRoRel` Realization & Concrete Witnesses (`<= std3`) -/

private noncomputable def x64FnIndRealization {img : RoCodeImage} (hbuilt : x64FnIndBuilt img) :
    RealizationRoAt Amd64.Native.byteSemRoRel fnIndMod (fnIndEnv x64FnIndBounds)
      (stratifiedCodeSpec fnIndMod (fnIndEnv x64FnIndBounds) indBudgetVal x64FnIndCert.bounds) :=
  Amd64.Native.realizeGenStratified fnIndMod (fnIndEnv x64FnIndBounds) x64FnIndCert
    (by unfold maxNativeStack; decide) (by decide) (by decide)
    fnIndExports img hbuilt.1 (RoImgConformsAt.of_check hbuilt.2)
    x64FnInd_abiClean x64FnInd_noBareRel (fun _ h => nomatch h)
    (fnInd_realization_hfns x64FnIndCert_bounds_eq)
    (fnInd_realization_hfnBody x64FnIndBounds_len x64FnIndCert_bounds_eq)

theorem x64_fnAddr_callInd_byteSemRoRel_spec {img : RoCodeImage} (hbuilt : x64FnIndBuilt img) :
    img.Spec Amd64.Native.byteSemRoRel indDom "dispatch_ind" indAbi indPost :=
  fnAddr_callInd_spec_of (x64FnIndRealization hbuilt)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    x64FnIndBounds_len x64PreCalleeBounds_le x64FnIndCert_bounds_eq

/-- Concrete input `#[[0x03]]`: `add7(3) = 10`, `add3(10, 10, 5) = 25` (`0x19#64`). -/
theorem x64_fnAddr_callInd_returns_03 {img : RoCodeImage} (hbuilt : x64FnIndBuilt img) :
    ∃ obs, img.Returns Amd64.Native.byteSemRoRel "dispatch_ind" indAbi #[[0x03]] obs ∧
      obs.rc = 25#64 ∧ obs.outs = #[] :=
  fnAddr_callInd_returns_03_of (x64FnIndRealization hbuilt)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    x64FnIndBounds_len x64PreCalleeBounds_le x64FnIndCert_bounds_eq

/-- Concrete input `#[[0x0a]]`: `add7(10) = 17`, `add3(17, 17, 5) = 39` (`0x27#64`). -/
theorem x64_fnAddr_callInd_returns_0a {img : RoCodeImage} (hbuilt : x64FnIndBuilt img) :
    ∃ obs, img.Returns Amd64.Native.byteSemRoRel "dispatch_ind" indAbi #[[0x0a]] obs ∧
      obs.rc = 39#64 ∧ obs.outs = #[] :=
  fnAddr_callInd_returns_0a_of (x64FnIndRealization hbuilt)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    x64FnIndBounds_len x64PreCalleeBounds_le x64FnIndCert_bounds_eq

#assert_std3 fnInd_realization_hfns
#assert_std3 fnInd_realization_hfnBody
#assert_std3 fnInd_callSpec
#assert_std3 x64_fnAddr_callInd_byteSemRoRel_spec
#assert_std3 x64_fnAddr_callInd_returns_03
#assert_std3 x64_fnAddr_callInd_returns_0a

end LeanQbeTest.T.FnAddrCallIndX64Test
