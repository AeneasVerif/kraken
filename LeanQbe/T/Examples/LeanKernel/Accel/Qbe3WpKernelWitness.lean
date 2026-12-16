/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.Qbe3WpKernelSound
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Concrete Inhabited Non-Vacuity Witnesses for `Qbe3WpKernelSound` (`Qbe3WpKernelWitness`)

Architecture-free (`0` Amd64/Arm64/Kraken.X64/Kraken.AArch64 imports, `0` `sorry`, `<= std3`,
`#assert_std3`) concrete non-vacuity inhabitants proving ALL contracts in `Qbe3WpKernelSound.lean`
are jointly consistent, realizable, and concretely inhabited:

1. **Concrete `WFStd3B (≤ 8)` & `WFStd3StdHooks` Environment `envQbe3Witness`:**
   Extends `Spec/Cert.lean`'s `envPrelude` by 4 monomorphic `VDecl.defn`s (`Native.qbe3ModTag`,
   `Native.qbe3ValTag`, `Native.Qbe3WpSingleton`, `Native.evalQbe3Wp`) with `0` extra axioms.
2. **Concrete `VEnvFaithfulQbe3` (Both Bounded `Sort 0..8` & Unbounded `∀ u`):**
   - `nv_envQbe3Witness_faithful_bounded8` (`0` extra hypotheses beyond `std3`!)
   - `nv_envQbe3Witness_faithful_unbounded` (parametric ONLY in `OmegaInaccessible.{u}`)

Companion file `Qbe3WpKernelWitnessLk.lean` constructs `lkenvQbe3Witness`, proves
`LkEnvPinnedForQbe3` (bounded & unbounded), positive `ProofGate` acceptance on `qbe3Ret42Mod`,
negative rejection on `qbe3BadOobMod` & `f64NanStoreMod`, and zero-hypothesis Mutation 6
refutation (`nv_qbe3_mutation6_extern_impl_refuted`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.Qbe3WpKernelWitness

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsWhnf
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.MutationTest
open LeanQbe.T.Examples.LeanKernel.Accel.Qbe3WpKernelSound

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "Qbe3WpKernelWitness leaked arch imports: {arch.toList}"

public section

/-! ## 1. `envPrelude` Constants, `VExpr` Prop-Tree Typing, & Monomorphic Defn Builder -/

@[expose] def qbe3Out42 : Qbe3Out :=
  (42, ByteArray.empty, ByteArray.empty, ByteArray.empty)

@[expose] def vNameQbe3ModTag : VName := lkNameToVName qbe3ModTagName
@[expose] def vNameQbe3ValTag : VName := lkNameToVName qbe3ValTagName
@[expose] def vNameQbe3Sing : VName := lkNameToVName ({} : Qbe3KernelNames).qbe3WpSingletonName
@[expose] def vNameQbe3Eval : VName := lkNameToVName ({} : Qbe3KernelNames).evalQbe3WpName

@[expose] def vQbe3TagType : VExpr :=
  .forallE (.const vNameBool []) (.forallE (.sort .zero) (.const vNameBool []))

@[expose] def vQbe3TagVal : VExpr :=
  .lam (.const vNameBool []) (.lam (.sort .zero) (.bvar 1))

@[expose] def vBoolRecProp (k b : VExpr) : VExpr :=
  VExpr.apps (.const vNameBool.mkRec [.succ .zero])
    [.lam (.const vNameBool []) (.sort .zero), vEqBoolFalseTrue, k, b]

@[expose] def vQbe3SingType : VExpr :=
  let b := VExpr.const vNameBool []
  .forallE b (.forallE b (.forallE b (.forallE b (.forallE b (.sort .zero)))))

@[expose] def vQbe3SingVal : VExpr :=
  let b := VExpr.const vNameBool []
  let body :=
    vBoolRecProp
      (vBoolRecProp
        (vBoolRecProp
          (vBoolRecProp
            (vBoolRecProp (.const vNameTrue []) (.bvar 0))
            (.bvar 1))
          (.bvar 2))
        (.bvar 3))
      (.bvar 4)
  .lam b (.lam b (.lam b (.lam b (.lam b body))))

@[expose] def vQbe3SingHeadApp : VExpr :=
  VExpr.apps (.const vNameQbe3Sing []) [.bvar 4, .bvar 3, .bvar 2, .bvar 1, .bvar 0]

@[expose] def vQbe3EvalType : VExpr :=
  let b := VExpr.const vNameBool []
  .forallE b (.forallE b (.forallE b (.forallE b (.forallE b
    (.forallE vQbe3SingHeadApp (.sort .zero))))))

@[expose] def vQbe3EvalVal : VExpr :=
  let b := VExpr.const vNameBool []
  .lam b (.lam b (.lam b (.lam b (.lam b (.lam vQbe3SingHeadApp (vOutProp qbe3Out42))))))

@[expose] def addMonoDefnEnv (env : SpecVEnv) (nm : VName) (ty val : VExpr) : SpecVEnv :=
  (env.addConstRaw nm ⟨0, ty⟩).addDefEq ⟨0, .const nm [], val, ty⟩

@[expose] def addMonoDefnBud (bud : VBudget) (nm : VName) (ty val : VExpr) : VBudget :=
  { okConst := fun c us => (c = nm ∧ us = []) ∨ (c ≠ nm ∧ bud.okConst c us)
  , okDefEq := fun df us =>
      (df = ⟨0, .const nm [], val, ty⟩ ∧ us = []) ∨
      (df ≠ ⟨0, .const nm [], val, ty⟩ ∧ bud.okDefEq df us) }

@[expose] def envW1 : SpecVEnv := addMonoDefnEnv envPrelude vNameQbe3ModTag vQbe3TagType vQbe3TagVal
@[expose] def budW1 : VBudget := addMonoDefnBud budPrelude8 vNameQbe3ModTag vQbe3TagType vQbe3TagVal
@[expose] def envW2 : SpecVEnv := addMonoDefnEnv envW1 vNameQbe3ValTag vQbe3TagType vQbe3TagVal
@[expose] def budW2 : VBudget := addMonoDefnBud budW1 vNameQbe3ValTag vQbe3TagType vQbe3TagVal
@[expose] def envW3 : SpecVEnv := addMonoDefnEnv envW2 vNameQbe3Sing vQbe3SingType vQbe3SingVal
@[expose] def budW3 : VBudget := addMonoDefnBud budW2 vNameQbe3Sing vQbe3SingType vQbe3SingVal

/-- Concrete `WFStd3B (≤ 8)` & `WFStd3StdHooks` declarative `SpecVEnv` inhabiting
`VEnvFaithfulQbe3` (bounded & unbounded) over `qbe3ConcreteSyntaxCodec`! -/
@[expose] def envQbe3Witness : SpecVEnv :=
  addMonoDefnEnv envW3 vNameQbe3Eval vQbe3EvalType vQbe3EvalVal

/-- Concrete `Sort 0..8` budget for `envQbe3Witness`. -/
@[expose] def budQbe3Witness8 : VBudget :=
  addMonoDefnBud budW3 vNameQbe3Eval vQbe3EvalType vQbe3EvalVal

private theorem vName_ne_of_root {a b : VName} {ra rb : String}
    (ha : vNameRoot a = some ra.toUTF8.toList)
    (hb : vNameRoot b = some rb.toUTF8.toList) (hne : ra ≠ rb) : a ≠ b := fun h => by
  subst h; rw [ha] at hb; injection hb with h1; exact hne (String.toUTF8_toList_inj h1)

private theorem vName_last_ne {p1 p2 : VName} {s1 s2 : String} (hne : s1 ≠ s2) :
    VName.str p1 s1.toUTF8.toList ≠ VName.str p2 s2.toUTF8.toList :=
  VName.appendStr_ne_of_ne hne

private theorem envPrelude_const_none_of_root {nm : VName} {r0 : String}
    (hroot : vNameRoot nm = some r0.toUTF8.toList)
    (hrEq : r0 ≠ "Eq") (hrQ : r0 ≠ "Quot") (hrNat : r0 ≠ "Nat") (hrBool : r0 ≠ "Bool")
    (hrProd : r0 ≠ "Prod") (hrPUnit : r0 ≠ "PUnit") (hrFalse : r0 ≠ "False")
    (hrTrue : r0 ≠ "True") (hrId : r0 ≠ "id") (hrIdRfl : r0 ≠ "id_rfl") :
    envPrelude.constants nm = none := by
  have hNotInd : ∀ (e : SpecVEnv) (d : VInductDecl) (r : String),
      r0 ≠ r →
      (∀ it ∈ d.types, vNameRoot it.name = some r.toUTF8.toList ∧
        ∀ c ∈ it.ctors, vNameRoot c.name = some r.toUTF8.toList) →
      e.constants nm = none → (d.addInduct e).constants nm = none := fun e d r hneR hrt he => by
    have hnotmem : nm ∉ d.allDeclaredNames := fun hm => by
      simp only [VInductDecl.allDeclaredNames, List.mem_append, List.mem_map,
        List.mem_flatMap] at hm
      rcases hm with (⟨it, hit, rfl⟩ | ⟨it, hit, c, hc, rfl⟩) | ⟨it, hit, rfl⟩
      · exact vName_ne_of_root hroot (hrt it hit).1 hneR rfl
      · exact vName_ne_of_root hroot ((hrt it hit).2 c hc) hneR rfl
      · have h1 := (hrt it hit).1
        cases hnm' : it.name with
        | anonymous => rw [hnm'] at h1; cases h1
        | str _ _ =>
          exact vName_ne_of_root hroot
            (by simpa [VName.mkRec, VName.appendStr, vNameRoot, hnm'] using h1) hneR rfl
        | num _ _ =>
          exact vName_ne_of_root hroot
            (by simpa [VName.mkRec, VName.appendStr, vNameRoot, hnm'] using h1) hneR rfl
    rw [addInduct_lookup_old hnotmem]; exact he
  have hEq : envEq.constants nm = none :=
    hNotInd VEnv.empty vEqDecl "Eq" hrEq (fun it hit => by
      simp [vEqDecl] at hit; subst hit
      exact ⟨rfl, fun c hc => by simp at hc; subst hc; rfl⟩) rfl
  have hQ : envQuot.constants nm = none := by
    have h1 := vName_ne_of_root hroot (b := vNameQuot) rfl hrQ
    have h2 := vName_ne_of_root hroot (b := vNameQuotMk) rfl hrQ
    have h3 := vName_ne_of_root hroot (b := vNameQuotLift) rfl hrQ
    have h4 := vName_ne_of_root hroot (b := vNameQuotInd) rfl hrQ
    simp [envQuot, VEnv.addQuot, VEnv.addDefEqList, VEnv.addConstRaw, h1, h2, h3, h4, hEq]
  have hNat : envNat.constants nm = none :=
    hNotInd envQuot vNatDecl "Nat" hrNat (fun it hit => by
      simp [vNatDecl] at hit; subst hit
      exact ⟨rfl, fun c hc => by simp at hc; rcases hc with rfl | rfl <;> rfl⟩) hQ
  have hBool : envBool.constants nm = none :=
    hNotInd envNat vBoolDecl "Bool" hrBool (fun it hit => by
      simp [vBoolDecl] at hit; subst hit
      exact ⟨rfl, fun c hc => by simp at hc; rcases hc with rfl | rfl <;> rfl⟩) hNat
  have hProd : envProd.constants nm = none :=
    hNotInd envBool vProdDecl "Prod" hrProd (fun it hit => by
      simp [vProdDecl] at hit; subst hit
      exact ⟨rfl, fun c hc => by simp at hc; subst hc; rfl⟩) hBool
  have hPUnit : envPUnit.constants nm = none :=
    hNotInd envProd vPUnitDecl "PUnit" hrPUnit (fun it hit => by
      simp [vPUnitDecl] at hit; subst hit
      exact ⟨rfl, fun c hc => by simp at hc; subst hc; rfl⟩) hProd
  have hFalse : envFalse.constants nm = none :=
    hNotInd envPUnit vFalseDecl "False" hrFalse (fun it hit => by
      simp [vFalseDecl] at hit; subst hit; exact ⟨rfl, fun _ hc => by cases hc⟩) hPUnit
  have hTrue : envTrue.constants nm = none :=
    hNotInd envFalse vTrueDecl "True" hrTrue (fun it hit => by
      simp [vTrueDecl] at hit; subst hit
      exact ⟨rfl, fun c hc => by simp at hc; subst hc; rfl⟩) hFalse
  have hId : envId.constants nm = none := by
    have hneId := vName_ne_of_root hroot (b := vNameId) rfl hrId
    simp [envId, VEnv.addDefEq, VEnv.addConstRaw, hneId, hTrue]
  have hneIdRfl := vName_ne_of_root hroot (b := vNameIdRfl) rfl hrIdRfl
  simp [envPrelude, VEnv.addConstRaw, hneIdRfl, hId]

private theorem list_contains_eq_false_of_not_mem {α : Type} [BEq α] [LawfulBEq α]
    {xs : List α} {x : α} (h : x ∉ xs) : xs.contains x = false := by
  cases hc : xs.contains x with
  | false => rfl
  | true => exact False.elim (h (List.mem_of_elem_eq_true hc))

private theorem addInductBudget_okConst_of_root {InBound : Nat → Prop} {bud : VBudget}
    {d : VInductDecl} {okI : List Nat → Prop} {c : VName} {us : List Nat} {rc rd : String}
    (hc : vNameRoot c = some rc.toUTF8.toList)
    (hd : ∀ it ∈ d.types, vNameRoot it.name = some rd.toUTF8.toList ∧
      ∀ ct ∈ it.ctors, vNameRoot ct.name = some rd.toUTF8.toList)
    (hne : rc ≠ rd) (hok : bud.okConst c us) :
    (addInductBudget (InBound := InBound) bud d okI).okConst c us := by
  have hnotmem : ∀ nm ∈ d.allDeclaredNames, nm ≠ c := fun nm hm heq => by
    subst heq
    simp only [VInductDecl.allDeclaredNames, List.mem_append, List.mem_map,
      List.mem_flatMap] at hm
    rcases hm with (⟨it, hit, rfl⟩ | ⟨it, hit, ct, hct, rfl⟩) | ⟨it, hit, rfl⟩
    · exact vName_ne_of_root hc (hd it hit).1 hne rfl
    · exact vName_ne_of_root hc ((hd it hit).2 ct hct) hne rfl
    · have h1 := (hd it hit).1
      cases hnm' : it.name with
      | anonymous => rw [hnm'] at h1; cases h1
      | str _ _ =>
        exact vName_ne_of_root hc
          (by simpa [VName.mkRec, VName.appendStr, vNameRoot, hnm'] using h1) hne rfl
      | num _ _ =>
        exact vName_ne_of_root hc
          (by simpa [VName.mkRec, VName.appendStr, vNameRoot, hnm'] using h1) hne rfl
  have hc1 : d.indNames.contains c = false :=
    list_contains_eq_false_of_not_mem fun hm => by
      simp only [VInductDecl.indNames, List.mem_map] at hm
      obtain ⟨it, hit, rfl⟩ := hm
      exact hnotmem it.name
        (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
          (List.mem_map.mpr ⟨it, hit, rfl⟩))))) rfl
  have hc2 : (d.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c = false :=
    list_contains_eq_false_of_not_mem fun hm => by
      simp only [List.mem_flatMap, List.mem_map] at hm
      obtain ⟨it, hit, ct, hct, rfl⟩ := hm
      exact hnotmem ct.name
        (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr
          (List.mem_flatMap.mpr ⟨it, hit, List.mem_map.mpr ⟨ct, hct, rfl⟩⟩))))) rfl
  have hc3 : (d.types.map fun it => it.name.mkRec).contains c = false :=
    list_contains_eq_false_of_not_mem fun hm => by
      simp only [List.mem_map] at hm
      obtain ⟨it, hit, rfl⟩ := hm
      exact hnotmem it.name.mkRec
        (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨it, hit, rfl⟩))) rfl
  dsimp only [addInductBudget]; rw [hc1, hc2, hc3]; exact hok

theorem envPrelude_has_eq_const :
    envPrelude.constants vNameEq = some ⟨1, vEqType⟩ := by
  have hQuotLe : envQuot.LE envPrelude :=
    VEnv.le_trans (VInductDecl.le_addInduct vNatDecl_wf)
      (VEnv.le_trans (VInductDecl.le_addInduct vBoolDecl_wf)
        (VEnv.le_trans (VInductDecl.le_addInduct vProdDecl_wf)
          (VEnv.le_trans (VInductDecl.le_addInduct vPUnitDecl_wf)
            (VEnv.le_trans (VInductDecl.le_addInduct vFalseDecl_wf)
              (VEnv.le_trans (VInductDecl.le_addInduct vTrueDecl_wf)
                (VEnv.le_trans nv_id_addDecl.le nv_id_rfl_addDecl.le))))))
  exact (VEnv.le_trans (VEnv.le_addQuot nv_quot_precond) hQuotLe).1 _ _ nv_quot_precond.1

theorem budPrelude8_ok_eq1 : budPrelude8.okConst vNameEq [1] := by
  have hEq0 : budEq8.okConst vNameEq [1] := by
    simp [budEq8, addInductBudget, VInductDecl.indNames, vEqDecl, okLe6]
  have hQ : budQuot8.okConst vNameEq [1] := by
    have h1 := vName_ne_of_root (a := vNameEq) (b := vNameQuot) rfl rfl (by decide)
    have h2 := vName_ne_of_root (a := vNameEq) (b := vNameQuotMk) rfl rfl (by decide)
    have h3 := vName_ne_of_root (a := vNameEq) (b := vNameQuotInd) rfl rfl (by decide)
    have h4 := vName_ne_of_root (a := vNameEq) (b := vNameQuotLift) rfl rfl (by decide)
    simp [budQuot8, h1, h2, h3, h4, hEq0]
  have hN : budNat8.okConst vNameEq [1] :=
    addInductBudget_okConst_of_root (rc := "Eq") (rd := "Nat") rfl (fun it hit => by
      simp [vNatDecl] at hit; subst hit
      exact ⟨rfl, fun c hc => by simp at hc; rcases hc with rfl | rfl <;> rfl⟩) (by decide) hQ
  have hB : budBool8.okConst vNameEq [1] :=
    addInductBudget_okConst_of_root (rc := "Eq") (rd := "Bool") rfl (fun it hit => by
      simp [vBoolDecl] at hit; subst hit
      exact ⟨rfl, fun c hc => by simp at hc; rcases hc with rfl | rfl <;> rfl⟩) (by decide) hN
  have hPr : budProd8.okConst vNameEq [1] :=
    addInductBudget_okConst_of_root (rc := "Eq") (rd := "Prod") rfl (fun it hit => by
      simp [vProdDecl] at hit; subst hit
      exact ⟨rfl, fun c hc => by simp at hc; subst hc; rfl⟩) (by decide) hB
  have hPu : budPUnit8.okConst vNameEq [1] :=
    addInductBudget_okConst_of_root (rc := "Eq") (rd := "PUnit") rfl (fun it hit => by
      simp [vPUnitDecl] at hit; subst hit
      exact ⟨rfl, fun c hc => by simp at hc; subst hc; rfl⟩) (by decide) hPr
  have hFa : budFalse8.okConst vNameEq [1] :=
    addInductBudget_okConst_of_root (rc := "Eq") (rd := "False") rfl (fun it hit => by
      simp [vFalseDecl] at hit; subst hit; exact ⟨rfl, fun _ hc => by cases hc⟩) (by decide) hPu
  have hTr : budTrue8.okConst vNameEq [1] :=
    addInductBudget_okConst_of_root (rc := "Eq") (rd := "True") rfl (fun it hit => by
      simp [vTrueDecl] at hit; subst hit
      exact ⟨rfl, fun c hc => by simp at hc; subst hc; rfl⟩) (by decide) hFa
  have hneId := vName_ne_of_root (a := vNameEq) (b := vNameId) rfl rfl (by decide)
  have hneIdRfl := vName_ne_of_root (a := vNameEq) (b := vNameIdRfl) rfl rfl (by decide)
  simp [budPrelude8, budId8, hneId, hneIdRfl, hTr]

theorem envPrelude_has_true :
    envPrelude.constants vNameTrue = some ⟨0, .sort .zero⟩ := by
  have hT0 : envTrue.constants vNameTrue = some ⟨0, .sort .zero⟩ := by
    have h0 := (addInduct_const_lookup vTrueDecl_wf).1 0 (by simp [vTrueDecl])
    simpa [envTrue, vTrueDecl, VInductDecl.indTypeExpr, VExpr.foralls, vNameTrue] using h0
  exact (VEnv.le_trans nv_id_addDecl.le nv_id_rfl_addDecl.le).1 _ _ hT0

theorem envPrelude_has_trueIntro :
    envPrelude.constants vNameTrueIntro = some ⟨0, .const vNameTrue []⟩ := by
  have h0 := (addInduct_const_lookup vTrueDecl_wf).2.1 0 (by simp [vTrueDecl]) 0
    (by simp [vTrueDecl])
  have hT0 : envTrue.constants vNameTrueIntro = some ⟨0, .const vNameTrue []⟩ := by
    simpa [envTrue, vTrueDecl, VInductDecl.ctorTypeExpr, VInductDecl.indLvls,
      VInductDecl.numParams, VLevel.params, VExpr.foralls, VExpr.apps, VExpr.bvars,
      vNameTrue, vNameTrueIntro] using h0
  exact (VEnv.le_trans nv_id_addDecl.le nv_id_rfl_addDecl.le).1 _ _ hT0

theorem budPrelude8_ok_false : budPrelude8.okConst vNameFalse [] := by
  have hF : budFalse8.okConst vNameFalse [] := by
    simp [budFalse8, addInductBudget, vFalseDecl, VInductDecl.indNames, vNameFalse]
  have hT : budTrue8.okConst vNameFalse [] :=
    addInductBudget_okConst_of_root (rc := "False") (rd := "True") rfl (fun it hit => by
      simp [vTrueDecl] at hit; subst hit
      exact ⟨rfl, fun c hc => by simp at hc; subst hc; rfl⟩) (by decide) hF
  have hneId := vName_ne_of_root (a := vNameFalse) (b := vNameId) rfl rfl (by decide)
  have hneIdRfl := vName_ne_of_root (a := vNameFalse) (b := vNameIdRfl) rfl rfl (by decide)
  simp [budPrelude8, budId8, hneId, hneIdRfl, hT]

theorem budPrelude8_ok_true : budPrelude8.okConst vNameTrue [] := by
  have hT : budTrue8.okConst vNameTrue [] := by
    simp [budTrue8, addInductBudget, vTrueDecl, VInductDecl.indNames, vNameTrue]
  have hneId := vName_ne_of_root (a := vNameTrue) (b := vNameId) rfl rfl (by decide)
  have hneIdRfl := vName_ne_of_root (a := vNameTrue) (b := vNameIdRfl) rfl rfl (by decide)
  simp [budPrelude8, budId8, hneId, hneIdRfl, hT]

theorem budPrelude8_ok_trueIntro : budPrelude8.okConst vNameTrueIntro [] := by
  have hTI : budTrue8.okConst vNameTrueIntro [] := by
    have hne1 : vTrueDecl.indNames.contains vNameTrueIntro = false :=
      list_contains_eq_false_of_not_mem fun hm => by
        simp only [vTrueDecl, VInductDecl.indNames, List.map_cons, List.map_nil,
          List.mem_singleton] at hm
        exact VName.mkStr2_ne_mkStr1 "True" "intro" "True" hm
    have hct : (vTrueDecl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains
        vNameTrueIntro = true := by
      simp [vTrueDecl, vNameTrueIntro]
    dsimp only [budTrue8, addInductBudget]; rw [hne1, hct]; trivial
  have hneId := vName_ne_of_root (a := vNameTrueIntro) (b := vNameId) rfl rfl (by decide)
  have hneIdRfl := vName_ne_of_root (a := vNameTrueIntro) (b := vNameIdRfl) rfl rfl (by decide)
  simp [budPrelude8, budId8, hneId, hneIdRfl, hTI]

theorem hasTypeB_forall_prop {InBound : Nat → Prop} {bud : VBudget} {env : SpecVEnv}
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {A B : VExpr} {u : VLevel}
    (hu : u.WF U) (hInu : InBound (u.eval v)) (hIn0 : InBound 0) (hIn1 : InBound 1)
    (hA : HasTypeB InBound bud env U v Γ A (.sort u))
    (hB : HasTypeB InBound bud env U v (A :: Γ) B (.sort .zero)) :
    HasTypeB InBound bud env U v Γ (.forallE A B) (.sort .zero) :=
  .defeq (u := .succ (.imax u .zero)) (by simpa [VLevel.eval] using hIn1)
    (.sortDF (l1 := .imax u .zero) (l2 := .zero) ⟨hu, trivial⟩ trivial
      (fun _ => rfl) (by simpa [VLevel.eval] using hIn1))
    (.forallEDF hInu (by simpa [VLevel.eval] using hIn0) hA hB)

private theorem hasTypeB_forall_sort1 {InBound : Nat → Prop} {bud : VBudget} {env : SpecVEnv}
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {A B : VExpr} {u : VLevel}
    (hu : u.WF U) (hInu : InBound (u.eval v)) (hIn1 : InBound 1) (hIn2 : InBound 2)
    (heq : (VLevel.imax u (.succ .zero)).Equiv (.succ .zero))
    (hA : HasTypeB InBound bud env U v Γ A (.sort u))
    (hB : HasTypeB InBound bud env U v (A :: Γ) B (.sort (.succ .zero))) :
    HasTypeB InBound bud env U v Γ (.forallE A B) (.sort (.succ .zero)) := by
  have h2 : InBound ((VLevel.imax u (.succ .zero)).eval v + 1) := by
    rw [heq v]; exact hIn2
  exact .defeq (u := .succ (.imax u (.succ .zero))) h2
    (.sortDF (l1 := .imax u (.succ .zero)) (l2 := .succ .zero) ⟨hu, trivial⟩ trivial heq h2)
    (.forallEDF hInu (by simpa [VLevel.eval] using hIn1) hA hB)

theorem hasTypeB_vNatProp {InBound : Nat → Prop} {bud : VBudget} {env : SpecVEnv}
    (hIn0 : InBound 0) (hIn1 : InBound 1)
    (hF : env.constants vNameFalse = some ⟨0, .sort .zero⟩) (hokF : bud.okConst vNameFalse [])
    (hT : env.constants vNameTrue = some ⟨0, .sort .zero⟩) (hokT : bud.okConst vNameTrue []) :
    ∀ (n : Nat) (U : Nat) (v : Nat → Nat) (Γ : List VExpr),
      HasTypeB InBound bud env U v Γ (vNatProp n) (.sort .zero) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro U v Γ
    unfold vNatProp
    by_cases h0 : n = 0
    · simp only [h0, ↓reduceDIte]
      exact .constDF hF rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokF
    · simp only [h0, ↓reduceDIte]
      have hA : HasTypeB InBound bud env U v Γ
          (if n % 2 == 0 then vProp0 else vProp1) (.sort .zero) := by
        split
        · exact .constDF hF rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokF
        · exact .constDF hT rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokT
      exact hasTypeB_forall_prop (u := .zero) trivial hIn0 hIn0 hIn1 hA
        (ih (n / 2) (by omega) U v _)

private theorem hasTypeB_vOutProp {InBound : Nat → Prop} {bud : VBudget} {env : SpecVEnv}
    (hIn0 : InBound 0) (hIn1 : InBound 1)
    (hF : env.constants vNameFalse = some ⟨0, .sort .zero⟩) (hokF : bud.okConst vNameFalse [])
    (hT : env.constants vNameTrue = some ⟨0, .sort .zero⟩) (hokT : bud.okConst vNameTrue [])
    (o : Qbe3Out) (U : Nat) (v : Nat → Nat) (Γ : List VExpr) :
    HasTypeB InBound bud env U v Γ (vOutProp o) (.sort .zero) :=
  hasTypeB_forall_prop (u := .zero) trivial hIn0 hIn0 hIn1
    (hasTypeB_vNatProp hIn0 hIn1 hF hokF hT hokT _ U v Γ)
    (hasTypeB_forall_prop (u := .zero) trivial hIn0 hIn0 hIn1
      (hasTypeB_vNatProp hIn0 hIn1 hF hokF hT hokT _ U v _)
      (hasTypeB_forall_prop (u := .zero) trivial hIn0 hIn0 hIn1
        (hasTypeB_vNatProp hIn0 hIn1 hF hokF hT hokT _ U v _)
        (hasTypeB_vNatProp hIn0 hIn1 hF hokF hT hokT _ U v _)))

private theorem vNatProp_hasConst_false {p : VName → Bool}
    (hpF : p vNameFalse = false) (hpT : p vNameTrue = false) :
    ∀ n : Nat, (vNatProp n).hasConst p = false := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold vNatProp
    by_cases h0 : n = 0
    · simp only [h0, ↓reduceDIte, vProp0, VExpr.hasConst, hpF]
    · simp only [h0, ↓reduceDIte, vPropPair, VExpr.hasConst, ih (n / 2) (by omega), Bool.or_false]
      split <;> simp [vProp0, vProp1, VExpr.hasConst, hpF, hpT]

private theorem addMonoDefn_ok {bud : VBudget} {env : SpecVEnv} {nm : VName} {ty val : VExpr}
    (hfresh : env.constants nm = none)
    (hroot : vNameRoot nm = some "Native".toUTF8.toList)
    (htwf : ty.WF 0 0) (hvwf : val.WF 0 0)
    (htUses : ty.hasConst (fun n => (env.constants n).isNone) = false)
    (hvUses : val.hasConst (fun n => (env.constants n).isNone) = false)
    (htySort : ∃ u, HasTypeB (fun k => k ≤ 8) bud env 0 (fun _ => 0) [] ty (.sort u))
    (hvalTy : ∀ v, HasTypeB (fun k => k ≤ 8) bud env 0 v [] val ty) :
    AddDeclB (fun k => k ≤ 8) bud env (.defn nm 0 ty val)
      (addMonoDefnBud bud nm ty val) (addMonoDefnEnv env nm ty val) ∧
    VEnv.AddDecl env (.defn nm 0 ty val) (addMonoDefnEnv env nm ty val) ∧
    RespectsStdHooks (.defn nm 0 ty val) := by
  have hHooks : RespectsStdHooks (.defn nm 0 ty val) :=
    respectsStdHooks_of_root_ne
      (fun c hc => by simp [declDeclaredNames] at hc; subst hc; exact hroot)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨?_, ?_, hHooks⟩
  · exact .defn hfresh hHooks htwf hvwf htUses hvUses
      (fun _ _ hne hok => hok.elim (fun h => absurd h.1 hne) (fun h => h.2))
      (fun _ _ hne hok => hok.elim (fun h => absurd h.1 hne) (fun h => h.2))
      (fun us _ _ => hvalTy (fun i => us.getD i 0))
  · obtain ⟨u, hty⟩ := htySort
    exact .defn hfresh hty.toIsDefEq (hvalTy (fun _ => 0)).toIsDefEq htwf hvwf

private theorem addMonoDefn_le (env : SpecVEnv) (nm : VName) (ty val : VExpr)
    (hfresh : env.constants nm = none) :
    env.LE (addMonoDefnEnv env nm ty val) :=
  VEnv.le_trans (VEnv.le_addConstRaw hfresh) (VEnv.le_addDefEq _ _)

/-! ## 2. Concrete `WFStd3B (≤ 8)` & `WFStd3StdHooks` Proofs for `envQbe3Witness` -/

private theorem hasTypeB_vQbe3Tag {bud : VBudget} {env : SpecVEnv}
    (hB : VEnvHasBool bud env) (v : Nat → Nat) :
    HasTypeB (fun k => k ≤ 8) bud env 0 v [] vQbe3TagType (.sort (.succ .zero)) ∧
    HasTypeB (fun k => k ≤ 8) bud env 0 v [] vQbe3TagVal vQbe3TagType := by
  have hBoolTy : ∀ Γ, HasTypeB (fun k => k ≤ 8) bud env 0 v Γ (.const vNameBool [])
      (.sort (.succ .zero)) := fun _ =>
    .constDF hB.bool_const rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hB.ok_bool
  have hPropTy : ∀ Γ, HasTypeB (fun k => k ≤ 8) bud env 0 v Γ (.sort .zero)
      (.sort (.succ .zero)) := fun _ =>
    .sortDF trivial trivial (fun _ => rfl) (by simp [VLevel.eval])
  have hTy : HasTypeB (fun k => k ≤ 8) bud env 0 v [] vQbe3TagType (.sort (.succ .zero)) :=
    hasTypeB_forall_sort1 (u := .succ .zero) trivial (by simp [VLevel.eval]) (by omega) (by omega)
      (fun _ => by simp [VLevel.eval]) (hBoolTy [])
      (hasTypeB_forall_sort1 (u := .succ .zero) trivial (by simp [VLevel.eval]) (by omega)
        (by omega) (fun _ => by simp [VLevel.eval]) (hPropTy _) (hBoolTy _))
  have hVal : HasTypeB (fun k => k ≤ 8) bud env 0 v [] vQbe3TagVal vQbe3TagType :=
    .lamDF (by simp [VLevel.eval]) (hBoolTy [])
      (.lamDF (by simp [VLevel.eval]) (hPropTy _) (.bvar (.succ .zero)))
  exact ⟨hTy, hVal⟩

theorem hasTypeB_vBoolRecProp {bud : VBudget} {env : SpecVEnv}
    (hB : VEnvHasBool bud env)
    (hEq : env.constants vNameEq = some ⟨1, vEqType⟩) (hokEq1 : bud.okConst vNameEq [1])
    {v : Nat → Nat} {Γ : List VExpr} {k b : VExpr}
    (hk : HasTypeB (fun k => k ≤ 8) bud env 0 v Γ k (.sort .zero))
    (hb : HasTypeB (fun k => k ≤ 8) bud env 0 v Γ b (.const vNameBool [])) :
    HasTypeB (fun k => k ≤ 8) bud env 0 v Γ (vBoolRecProp k b) (.sort .zero) := by
  have hBoolTy : ∀ Γ', HasTypeB (fun k => k ≤ 8) bud env 0 v Γ' (.const vNameBool [])
      (.sort (.succ .zero)) := fun _ =>
    .constDF hB.bool_const rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hB.ok_bool
  have hPropTy : ∀ Γ', HasTypeB (fun k => k ≤ 8) bud env 0 v Γ' (.sort .zero)
      (.sort (.succ .zero)) := fun _ =>
    .sortDF trivial trivial (fun _ => rfl) (by simp [VLevel.eval])
  have hRec : HasTypeB (fun k => k ≤ 8) bud env 0 v Γ (.const vNameBool.mkRec [.succ .zero])
      (.forallE (.forallE (.const vNameBool []) (.sort (.succ .zero)))
        (.forallE (.app (.bvar 0) (.const vNameBoolFalse []))
          (.forallE (.app (.bvar 1) (.const vNameBoolTrue []))
            (.forallE (.const vNameBool []) (.app (.bvar 3) (.bvar 0)))))) :=
    .constDF hB.rec_const rfl rfl (fun _ hl => by cases List.mem_singleton.mp hl; trivial)
      (fun _ hl => by cases List.mem_singleton.mp hl; trivial) (.cons (fun _ => rfl) .nil)
      (by simpa [VLevel.eval] using hB.ok_rec1)
  let mot := VExpr.lam (.const vNameBool []) (.sort .zero)
  have hMot : HasTypeB (fun k => k ≤ 8) bud env 0 v Γ mot
      (.forallE (.const vNameBool []) (.sort (.succ .zero))) :=
    .lamDF (by simp [VLevel.eval]) (hBoolTy Γ) (hPropTy _)
  have h1 := IsDefEqB.appDF hRec hMot
  have hBetaF : IsDefEqB (fun k => k ≤ 8) bud env 0 v Γ
      (.app mot (.const vNameBoolFalse [])) (.sort .zero) (.sort (.succ .zero)) :=
    .beta (by simp [VLevel.eval]) (hBoolTy Γ) (hPropTy _)
      (.constDF hB.false_const rfl rfl (fun _ h => by cases h) (fun _ h => by cases h) .nil
        hB.ok_false)
  have hEqC : HasTypeB (fun k => k ≤ 8) bud env 0 v Γ (.const vNameEq [.succ .zero])
      (vEqType.instL [.succ .zero]) :=
    .constDF hEq rfl rfl (fun _ hl => by cases List.mem_singleton.mp hl; trivial)
      (fun _ hl => by cases List.mem_singleton.mp hl; trivial) (.cons (fun _ => rfl) .nil)
      (by simpa [VLevel.eval] using hokEq1)
  have hEqFT : HasTypeB (fun k => k ≤ 8) bud env 0 v Γ vEqBoolFalseTrue (.sort .zero) :=
    .appDF (.appDF (.appDF hEqC (hBoolTy Γ))
      (.constDF hB.false_const rfl rfl (fun _ h => by cases h) (fun _ h => by cases h) .nil
        hB.ok_false))
      (.constDF hB.true_const rfl rfl (fun _ h => by cases h) (fun _ h => by cases h) .nil
        hB.ok_true)
  have hFalseTy : HasTypeB (fun k => k ≤ 8) bud env 0 v Γ vEqBoolFalseTrue
      (.app mot (.const vNameBoolFalse [])) :=
    .defeq (by simp [VLevel.eval]) (.symm hBetaF) hEqFT
  have h2 := IsDefEqB.appDF h1 hFalseTy
  have hBetaT : IsDefEqB (fun k => k ≤ 8) bud env 0 v Γ
      (.app mot (.const vNameBoolTrue [])) (.sort .zero) (.sort (.succ .zero)) :=
    .beta (by simp [VLevel.eval]) (hBoolTy Γ) (hPropTy _)
      (.constDF hB.true_const rfl rfl (fun _ h => by cases h) (fun _ h => by cases h) .nil
        hB.ok_true)
  have hkTy : HasTypeB (fun k => k ≤ 8) bud env 0 v Γ k (.app mot (.const vNameBoolTrue [])) :=
    .defeq (by simp [VLevel.eval]) (.symm hBetaT) hk
  have h3 := IsDefEqB.appDF h2 hkTy
  have h4 : HasTypeB (fun k => k ≤ 8) bud env 0 v Γ (vBoolRecProp k b) (.app mot b) := by
    have h4' := IsDefEqB.appDF h3 hb
    simpa [HasTypeB, vBoolRecProp, VExpr.apps, VExpr.inst, VExpr.liftN, VExpr.liftN_zero,
      mot] using h4'
  have hBetaB : IsDefEqB (fun k => k ≤ 8) bud env 0 v Γ
      (.app mot b) (.sort .zero) (.sort (.succ .zero)) :=
    .beta (by simp [VLevel.eval]) (hBoolTy Γ) (hPropTy _) hb
  exact .defeq (by simp [VLevel.eval]) hBetaB h4

private theorem hasTypeB_vQbe3Sing {bud : VBudget} {env : SpecVEnv}
    (hB : VEnvHasBool bud env)
    (hEq : env.constants vNameEq = some ⟨1, vEqType⟩) (hokEq1 : bud.okConst vNameEq [1])
    (hT : env.constants vNameTrue = some ⟨0, .sort .zero⟩) (hokT : bud.okConst vNameTrue [])
    (v : Nat → Nat) :
    HasTypeB (fun k => k ≤ 8) bud env 0 v [] vQbe3SingType (.sort (.succ .zero)) ∧
    HasTypeB (fun k => k ≤ 8) bud env 0 v [] vQbe3SingVal vQbe3SingType := by
  have hBoolTy : ∀ Γ, HasTypeB (fun k => k ≤ 8) bud env 0 v Γ (.const vNameBool [])
      (.sort (.succ .zero)) := fun _ =>
    .constDF hB.bool_const rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hB.ok_bool
  have hPropTy : ∀ Γ, HasTypeB (fun k => k ≤ 8) bud env 0 v Γ (.sort .zero)
      (.sort (.succ .zero)) := fun _ =>
    .sortDF trivial trivial (fun _ => rfl) (by simp [VLevel.eval])
  have hArr := fun {Γ B} (hB' : HasTypeB (fun k => k ≤ 8) bud env 0 v
      ((.const vNameBool []) :: Γ) B (.sort (.succ .zero))) =>
    hasTypeB_forall_sort1 (u := .succ .zero) trivial (by simp [VLevel.eval]) (by omega) (by omega)
      (fun _ => by simp [VLevel.eval]) (hBoolTy Γ) hB'
  have hTy : HasTypeB (fun k => k ≤ 8) bud env 0 v [] vQbe3SingType (.sort (.succ .zero)) :=
    hArr (hArr (hArr (hArr (hArr (hPropTy _)))))
  have hTrue : ∀ Γ, HasTypeB (fun k => k ≤ 8) bud env 0 v Γ (.const vNameTrue []) (.sort .zero) :=
    fun _ => .constDF hT rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokT
  have hBody : HasTypeB (fun k => k ≤ 8) bud env 0 v
      (List.replicate 5 (.const vNameBool []))
      (vBoolRecProp (vBoolRecProp (vBoolRecProp (vBoolRecProp
        (vBoolRecProp (.const vNameTrue []) (.bvar 0)) (.bvar 1)) (.bvar 2)) (.bvar 3)) (.bvar 4))
      (.sort .zero) :=
    hasTypeB_vBoolRecProp hB hEq hokEq1
      (hasTypeB_vBoolRecProp hB hEq hokEq1
        (hasTypeB_vBoolRecProp hB hEq hokEq1
          (hasTypeB_vBoolRecProp hB hEq hokEq1
            (hasTypeB_vBoolRecProp hB hEq hokEq1 (hTrue _) (.bvar .zero))
            (.bvar (.succ .zero)))
          (.bvar (.succ (.succ .zero))))
        (.bvar (.succ (.succ (.succ .zero)))))
      (.bvar (.succ (.succ (.succ (.succ .zero)))))
  have hVal : HasTypeB (fun k => k ≤ 8) bud env 0 v [] vQbe3SingVal vQbe3SingType :=
    .lamDF (by simp [VLevel.eval]) (hBoolTy _)
      (.lamDF (by simp [VLevel.eval]) (hBoolTy _)
        (.lamDF (by simp [VLevel.eval]) (hBoolTy _)
          (.lamDF (by simp [VLevel.eval]) (hBoolTy _)
            (.lamDF (by simp [VLevel.eval]) (hBoolTy _) hBody))))
  exact ⟨hTy, hVal⟩

/-- **Concrete `WFStd3B (≤ 8)` & `WFStd3StdHooks` for `envQbe3Witness` (`0` extra hyps!):** -/
theorem nv_envQbe3Witness_wf :
    WFStd3B (fun k => k ≤ 8) budQbe3Witness8 envQbe3Witness ∧
    WFStd3StdHooks envQbe3Witness ∧
    envPrelude.LE envQbe3Witness := by
  have hNoneN : ∀ nm, vNameRoot nm = some "Native".toUTF8.toList →
      envPrelude.constants nm = none := fun _ hr =>
    envPrelude_const_none_of_root (r0 := "Native") hr (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hfr1 : envPrelude.constants vNameQbe3ModTag = none := hNoneN _ rfl
  have hB0 : VEnvHasBool budPrelude8 envPrelude := envPrelude_hasBool_bud8
  have hT1 := hasTypeB_vQbe3Tag hB0
  have hTagTyWf : vQbe3TagType.WF 0 0 := VExpr.wf_of_wfBool (by decide)
  have hTagValWf : vQbe3TagVal.WF 0 0 := VExpr.wf_of_wfBool (by decide)
  have hStep1 := addMonoDefn_ok (bud := budPrelude8) (env := envPrelude)
    (nm := vNameQbe3ModTag) (ty := vQbe3TagType) (val := vQbe3TagVal)
    hfr1 rfl hTagTyWf hTagValWf
    (by simp [vQbe3TagType, VExpr.hasConst, hB0.bool_const])
    (by simp [vQbe3TagVal, VExpr.hasConst, hB0.bool_const])
    ⟨.succ .zero, (hT1 (fun _ => 0)).1⟩ (fun v => (hT1 v).2)
  have hle1 : envPrelude.LE envW1 := addMonoDefn_le _ _ _ _ hfr1
  have hfr2 : envW1.constants vNameQbe3ValTag = none := by
    have hne : vNameQbe3ValTag ≠ vNameQbe3ModTag := vName_last_ne (by decide)
    simp [envW1, addMonoDefnEnv, VEnv.addDefEq, VEnv.addConstRaw, hne, hNoneN vNameQbe3ValTag rfl]
  have hB1 : VEnvHasBool budW1 envW1 :=
    { bool_const := hle1.1 _ _ hB0.bool_const
    , false_const := hle1.1 _ _ hB0.false_const
    , true_const := hle1.1 _ _ hB0.true_const
    , rec_const := hle1.1 _ _ hB0.rec_const
    , iota_false := hle1.2 _ hB0.iota_false
    , iota_true := hle1.2 _ hB0.iota_true
    , ok_bool := Or.inr ⟨vName_ne_of_root rfl rfl (by decide), hB0.ok_bool⟩
    , ok_false := Or.inr ⟨vName_ne_of_root rfl rfl (by decide), hB0.ok_false⟩
    , ok_true := Or.inr ⟨vName_ne_of_root rfl rfl (by decide), hB0.ok_true⟩
    , ok_rec1 := Or.inr ⟨vName_ne_of_root rfl rfl (by decide), hB0.ok_rec1⟩
    , ok_iota_false1 := Or.inr ⟨(fun h => by cases congrArg VDefEq.uvars h), hB0.ok_iota_false1⟩
    , ok_iota_true1 := Or.inr ⟨(fun h => by cases congrArg VDefEq.uvars h), hB0.ok_iota_true1⟩ }
  have hT2 := hasTypeB_vQbe3Tag hB1
  have hStep2 := addMonoDefn_ok (bud := budW1) (env := envW1)
    (nm := vNameQbe3ValTag) (ty := vQbe3TagType) (val := vQbe3TagVal)
    hfr2 rfl hTagTyWf hTagValWf
    (by simp [vQbe3TagType, VExpr.hasConst, hB1.bool_const])
    (by simp [vQbe3TagVal, VExpr.hasConst, hB1.bool_const])
    ⟨.succ .zero, (hT2 (fun _ => 0)).1⟩ (fun v => (hT2 v).2)
  have hle2 : envW1.LE envW2 := addMonoDefn_le _ _ _ _ hfr2
  have hle02 : envPrelude.LE envW2 := VEnv.le_trans hle1 hle2
  have hfr3 : envW2.constants vNameQbe3Sing = none := by
    have hne1 : vNameQbe3Sing ≠ vNameQbe3ModTag := vName_last_ne (by decide)
    have hne2 : vNameQbe3Sing ≠ vNameQbe3ValTag := vName_last_ne (by decide)
    simp [envW2, envW1, addMonoDefnEnv, VEnv.addDefEq, VEnv.addConstRaw, hne1, hne2,
      hNoneN vNameQbe3Sing rfl]
  have hB2 : VEnvHasBool budW2 envW2 :=
    { bool_const := hle2.1 _ _ hB1.bool_const
    , false_const := hle2.1 _ _ hB1.false_const
    , true_const := hle2.1 _ _ hB1.true_const
    , rec_const := hle2.1 _ _ hB1.rec_const
    , iota_false := hle2.2 _ hB1.iota_false
    , iota_true := hle2.2 _ hB1.iota_true
    , ok_bool := Or.inr ⟨vName_ne_of_root rfl rfl (by decide), hB1.ok_bool⟩
    , ok_false := Or.inr ⟨vName_ne_of_root rfl rfl (by decide), hB1.ok_false⟩
    , ok_true := Or.inr ⟨vName_ne_of_root rfl rfl (by decide), hB1.ok_true⟩
    , ok_rec1 := Or.inr ⟨vName_ne_of_root rfl rfl (by decide), hB1.ok_rec1⟩
    , ok_iota_false1 := Or.inr ⟨(fun h => by cases congrArg VDefEq.uvars h), hB1.ok_iota_false1⟩
    , ok_iota_true1 := Or.inr ⟨(fun h => by cases congrArg VDefEq.uvars h), hB1.ok_iota_true1⟩ }
  have hF2 : envW2.constants vNameFalse = some ⟨0, .sort .zero⟩ :=
    hle02.1 _ _ envPrelude_has_false
  have hEq2 : envW2.constants vNameEq = some ⟨1, vEqType⟩ := hle02.1 _ _ envPrelude_has_eq_const
  have hTr2 : envW2.constants vNameTrue = some ⟨0, .sort .zero⟩ := hle02.1 _ _ envPrelude_has_true
  have hokF2 : budW2.okConst vNameFalse [] :=
    Or.inr ⟨vName_ne_of_root rfl rfl (by decide),
      Or.inr ⟨vName_ne_of_root rfl rfl (by decide), budPrelude8_ok_false⟩⟩
  have hokEq2 : budW2.okConst vNameEq [1] :=
    Or.inr ⟨vName_ne_of_root rfl rfl (by decide),
      Or.inr ⟨vName_ne_of_root rfl rfl (by decide), budPrelude8_ok_eq1⟩⟩
  have hokT2 : budW2.okConst vNameTrue [] :=
    Or.inr ⟨vName_ne_of_root rfl rfl (by decide),
      Or.inr ⟨vName_ne_of_root rfl rfl (by decide), budPrelude8_ok_true⟩⟩
  have hT3 := hasTypeB_vQbe3Sing hB2 hEq2 hokEq2 hTr2 hokT2
  have hStep3 := addMonoDefn_ok (bud := budW2) (env := envW2)
    (nm := vNameQbe3Sing) (ty := vQbe3SingType) (val := vQbe3SingVal)
    hfr3 rfl (VExpr.wf_of_wfBool (by decide)) (VExpr.wf_of_wfBool (by decide))
    (by simp [vQbe3SingType, VExpr.hasConst, hB2.bool_const])
    (by simp [vQbe3SingVal, vBoolRecProp, vEqBoolFalseTrue, VExpr.apps, VExpr.hasConst,
      hB2.bool_const, hB2.false_const, hB2.true_const, hB2.rec_const, hEq2, hTr2])
    ⟨.succ .zero, (hT3 (fun _ => 0)).1⟩ (fun v => (hT3 v).2)
  have hle3 : envW2.LE envW3 := addMonoDefn_le _ _ _ _ hfr3
  have hle03 : envPrelude.LE envW3 := VEnv.le_trans hle02 hle3
  have hwfB3 : WFStd3B (fun k => k ≤ 8) budW3 envW3 :=
    .decl (.decl (.decl nv_prelude_wfStd3B8 hStep1.1) hStep2.1) hStep3.1
  have hfr4 : envW3.constants vNameQbe3Eval = none := by
    have hne1 : vNameQbe3Eval ≠ vNameQbe3ModTag := vName_last_ne (by decide)
    have hne2 : vNameQbe3Eval ≠ vNameQbe3ValTag := vName_last_ne (by decide)
    have hne3 : vNameQbe3Eval ≠ vNameQbe3Sing := vName_last_ne (by decide)
    simp [envW3, envW2, envW1, addMonoDefnEnv, VEnv.addDefEq, VEnv.addConstRaw, hne1, hne2, hne3,
      hNoneN vNameQbe3Eval rfl]
  have hBool3 : envW3.constants vNameBool = some ⟨0, .sort (.succ .zero)⟩ :=
    hle3.1 _ _ hB2.bool_const
  have hokBool3 : budW3.okConst vNameBool [] :=
    Or.inr ⟨vName_ne_of_root rfl rfl (by decide), hB2.ok_bool⟩
  have hSing3 : envW3.constants vNameQbe3Sing = some ⟨0, vQbe3SingType⟩ := by
    simp [envW3, addMonoDefnEnv, VEnv.addDefEq, VEnv.addConstRaw]
  have hokSing3 : budW3.okConst vNameQbe3Sing [] := Or.inl ⟨rfl, rfl⟩
  have hF3 : envW3.constants vNameFalse = some ⟨0, .sort .zero⟩ := hle3.1 _ _ hF2
  have hTr3 : envW3.constants vNameTrue = some ⟨0, .sort .zero⟩ := hle3.1 _ _ hTr2
  have hokF3 : budW3.okConst vNameFalse [] :=
    Or.inr ⟨vName_ne_of_root rfl rfl (by decide), hokF2⟩
  have hokT3 : budW3.okConst vNameTrue [] :=
    Or.inr ⟨vName_ne_of_root rfl rfl (by decide), hokT2⟩
  have hEvalTyVal : ∀ v,
      HasTypeB (fun k => k ≤ 8) budW3 envW3 0 v [] vQbe3EvalType (.sort (.succ .zero)) ∧
      HasTypeB (fun k => k ≤ 8) budW3 envW3 0 v [] vQbe3EvalVal vQbe3EvalType := fun v => by
    have hBoolTy : ∀ Γ, HasTypeB (fun k => k ≤ 8) budW3 envW3 0 v Γ (.const vNameBool [])
        (.sort (.succ .zero)) := fun _ =>
      .constDF hBool3 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokBool3
    have hPropTy : ∀ Γ, HasTypeB (fun k => k ≤ 8) budW3 envW3 0 v Γ (.sort .zero)
        (.sort (.succ .zero)) := fun _ =>
      .sortDF trivial trivial (fun _ => rfl) (by simp [VLevel.eval])
    have hSingApp : HasTypeB (fun k => k ≤ 8) budW3 envW3 0 v
        (List.replicate 5 (.const vNameBool [])) vQbe3SingHeadApp (.sort .zero) := by
      have h0 : HasTypeB (fun k => k ≤ 8) budW3 envW3 0 v (List.replicate 5 (.const vNameBool []))
          (.const vNameQbe3Sing []) vQbe3SingType :=
        .constDF hSing3 rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokSing3
      have h1 := IsDefEqB.appDF h0 (.bvar (.succ (.succ (.succ (.succ .zero)))))
      have h2 := IsDefEqB.appDF h1 (.bvar (.succ (.succ (.succ .zero))))
      have h3 := IsDefEqB.appDF h2 (.bvar (.succ (.succ .zero)))
      have h4 := IsDefEqB.appDF h3 (.bvar (.succ .zero))
      exact IsDefEqB.appDF h4 (.bvar .zero)
    have hArr := fun {Γ B} (hB' : HasTypeB (fun k => k ≤ 8) budW3 envW3 0 v
        ((.const vNameBool []) :: Γ) B (.sort (.succ .zero))) =>
      hasTypeB_forall_sort1 (u := .succ .zero) trivial (by simp [VLevel.eval]) (by omega)
        (by omega) (fun _ => by simp [VLevel.eval]) (hBoolTy Γ) hB'
    have hTy : HasTypeB (fun k => k ≤ 8) budW3 envW3 0 v [] vQbe3EvalType (.sort (.succ .zero)) :=
      hArr (hArr (hArr (hArr (hArr
        (hasTypeB_forall_sort1 (u := .zero) trivial (by simp [VLevel.eval]) (by omega) (by omega)
          (fun _ => by simp [VLevel.eval]) hSingApp (hPropTy _))))))
    have hVal : HasTypeB (fun k => k ≤ 8) budW3 envW3 0 v [] vQbe3EvalVal vQbe3EvalType :=
      .lamDF (by simp [VLevel.eval]) (hBoolTy _)
        (.lamDF (by simp [VLevel.eval]) (hBoolTy _)
          (.lamDF (by simp [VLevel.eval]) (hBoolTy _)
            (.lamDF (by simp [VLevel.eval]) (hBoolTy _)
              (.lamDF (by simp [VLevel.eval]) (hBoolTy _)
                (.lamDF (by simp [VLevel.eval]) hSingApp
                  (hasTypeB_vOutProp (by omega) (by omega) hF3 hokF3 hTr3 hokT3 qbe3Out42
                    0 v _))))))
    exact ⟨hTy, hVal⟩
  have hOut42Uses :
      (vOutProp qbe3Out42).hasConst (fun n => (envW3.constants n).isNone) = false := by
    have hpF : (envW3.constants vNameFalse).isNone = false := by simp [hF3]
    have hpT : (envW3.constants vNameTrue).isNone = false := by simp [hTr3]
    simp [vOutProp, vPropPair, vBytesProp, VExpr.hasConst,
      vNatProp_hasConst_false (p := fun n => (envW3.constants n).isNone) hpF hpT]
  have hStep4 := addMonoDefn_ok (bud := budW3) (env := envW3)
    (nm := vNameQbe3Eval) (ty := vQbe3EvalType) (val := vQbe3EvalVal)
    hfr4 rfl (VExpr.wf_of_wfBool (by decide))
    (by
      have ho := (qbe3ConcreteSyntaxCodec).vOut_wf qbe3Out42
      have hcl6 : (vOutProp qbe3Out42).ClosedN 6 := VExpr.closedN_mono (Nat.zero_le 6) ho.2
      exact ⟨by simp [vQbe3EvalVal, vQbe3SingHeadApp, VExpr.apps, VExpr.LevelWF]; exact ho.1,
        by simp [vQbe3EvalVal, vQbe3SingHeadApp, VExpr.apps, VExpr.ClosedN]; exact hcl6⟩)
    (by simp [vQbe3EvalType, vQbe3SingHeadApp, VExpr.apps, VExpr.hasConst, hBool3, hSing3])
    (by simp [vQbe3EvalVal, vQbe3SingHeadApp, VExpr.apps, VExpr.hasConst, hBool3, hSing3,
      hOut42Uses])
    ⟨.succ .zero, (hEvalTyVal (fun _ => 0)).1⟩ (fun v => (hEvalTyVal v).2)
  refine ⟨.decl hwfB3 hStep4.1, ?_, VEnv.le_trans hle03 (addMonoDefn_le _ _ _ _ hfr4)⟩
  have hW1S : WFStd3StdHooks envW1 :=
    .decl (d := .defn vNameQbe3ModTag 0 vQbe3TagType vQbe3TagVal)
      nv_prelude_wfStd3StdHooks trivial hStep1.2.2 hStep1.2.1
  have hW2S : WFStd3StdHooks envW2 :=
    .decl (d := .defn vNameQbe3ValTag 0 vQbe3TagType vQbe3TagVal)
      hW1S trivial hStep2.2.2 hStep2.2.1
  have hW3S : WFStd3StdHooks envW3 :=
    .decl (d := .defn vNameQbe3Sing 0 vQbe3SingType vQbe3SingVal)
      hW2S trivial hStep3.2.2 hStep3.2.1
  exact .decl (d := .defn vNameQbe3Eval 0 vQbe3EvalType vQbe3EvalVal)
    hW3S trivial hStep4.2.2 hStep4.2.1

theorem nv_envQbe3Witness_wfStd3B8 :
    WFStd3B (fun k => k ≤ 8) budQbe3Witness8 envQbe3Witness :=
  nv_envQbe3Witness_wf.1

theorem nv_envQbe3Witness_wfStd3StdHooks :
    WFStd3StdHooks envQbe3Witness :=
  nv_envQbe3Witness_wf.2.1

/-! ## 3. Concrete Inhabitant of `VEnvFaithfulQbe3` (Bounded `Sort 0..8` & Unbounded `∀ u`) -/

theorem budQbe3Witness8_ok_of_root {c : VName} {us : List Nat} {rc : String}
    (hrc : vNameRoot c = some rc.toUTF8.toList) (hne : rc ≠ "Native")
    (hok : budPrelude8.okConst c us) : budQbe3Witness8.okConst c us :=
  Or.inr ⟨vName_ne_of_root hrc rfl hne,
    Or.inr ⟨vName_ne_of_root hrc rfl hne,
      Or.inr ⟨vName_ne_of_root hrc rfl hne,
        Or.inr ⟨vName_ne_of_root hrc rfl hne, hok⟩⟩⟩⟩

private theorem vDefEq_ne_of_lhs_const {nm1 nm2 : VName} {r1 r2 t1 t2 : VExpr}
    (hne : nm1 ≠ nm2) :
    (⟨0, .const nm1 [], r1, t1⟩ : VDefEq) ≠ ⟨0, .const nm2 [], r2, t2⟩ := fun h => by
  have h1 := congrArg VDefEq.lhs h; injection h1 with hnm _; exact hne hnm

private theorem budQbe3Witness8_okDefEq_of_uvars1 {df : VDefEq} {us : List Nat}
    (huv : df.uvars = 1) (hok : budPrelude8.okDefEq df us) : budQbe3Witness8.okDefEq df us :=
  have hne : ∀ nm val ty, df ≠ ⟨0, .const nm [], val, ty⟩ := fun _ _ _ h => by
    have h0 := congrArg VDefEq.uvars h; rw [huv] at h0; cases h0
  Or.inr ⟨hne _ _ _, Or.inr ⟨hne _ _ _, Or.inr ⟨hne _ _ _, Or.inr ⟨hne _ _ _, hok⟩⟩⟩⟩

theorem nv_envQbe3Witness_hasBool_bud8 : VEnvHasBool budQbe3Witness8 envQbe3Witness := by
  have hle := nv_envQbe3Witness_wf.2.2
  have h0 := envPrelude_hasBool_bud8
  exact
    { bool_const := hle.1 _ _ h0.bool_const
    , false_const := hle.1 _ _ h0.false_const
    , true_const := hle.1 _ _ h0.true_const
    , rec_const := hle.1 _ _ h0.rec_const
    , iota_false := hle.2 _ h0.iota_false
    , iota_true := hle.2 _ h0.iota_true
    , ok_bool := budQbe3Witness8_ok_of_root rfl (by decide) h0.ok_bool
    , ok_false := budQbe3Witness8_ok_of_root rfl (by decide) h0.ok_false
    , ok_true := budQbe3Witness8_ok_of_root rfl (by decide) h0.ok_true
    , ok_rec1 := budQbe3Witness8_ok_of_root rfl (by decide) h0.ok_rec1
    , ok_iota_false1 := budQbe3Witness8_okDefEq_of_uvars1 rfl h0.ok_iota_false1
    , ok_iota_true1 := budQbe3Witness8_okDefEq_of_uvars1 rfl h0.ok_iota_true1 }

private theorem nv_envQbe3Witness_hasNat_bud8 : VEnvHasNat budQbe3Witness8 envQbe3Witness := by
  have hle := nv_envQbe3Witness_wf.2.2
  have h0 := envPrelude_hasNat_bud8
  exact
    { nat_const := hle.1 _ _ h0.nat_const
    , zero_const := hle.1 _ _ h0.zero_const
    , succ_const := hle.1 _ _ h0.succ_const
    , rec_const := hle.1 _ _ h0.rec_const
    , ok_nat := budQbe3Witness8_ok_of_root rfl (by decide) h0.ok_nat
    , ok_zero := budQbe3Witness8_ok_of_root rfl (by decide) h0.ok_zero
    , ok_succ := budQbe3Witness8_ok_of_root rfl (by decide) h0.ok_succ
    , ok_rec0 := budQbe3Witness8_ok_of_root rfl (by decide) h0.ok_rec0 }

private theorem nv_envQbe3Witness_has_eq : (envQbe3Witness.constants vNameEq).isSome = true := by
  have h0 := envPrelude_has_eq
  cases he : envPrelude.constants vNameEq with
  | none => rw [he] at h0; cases h0
  | some ci => rw [nv_envQbe3Witness_wf.2.2.1 _ _ he]; rfl

private theorem envQbe3Witness_hasBool_top : VEnvHasBool VBudget.top envQbe3Witness :=
  let h := nv_envQbe3Witness_hasBool_bud8
  { bool_const := h.bool_const, false_const := h.false_const, true_const := h.true_const
  , rec_const := h.rec_const, iota_false := h.iota_false, iota_true := h.iota_true
  , ok_bool := trivial, ok_false := trivial, ok_true := trivial
  , ok_rec1 := trivial, ok_iota_false1 := trivial, ok_iota_true1 := trivial }

private theorem envQbe3Witness_hasNat_top : VEnvHasNat VBudget.top envQbe3Witness :=
  let h := nv_envQbe3Witness_hasNat_bud8
  { nat_const := h.nat_const, zero_const := h.zero_const, succ_const := h.succ_const
  , rec_const := h.rec_const, ok_nat := trivial, ok_zero := trivial, ok_succ := trivial
  , ok_rec0 := trivial }

theorem envQbe3Witness_defeq_modTag :
    envQbe3Witness.defeqs ⟨0, .const vNameQbe3ModTag [], vQbe3TagVal, vQbe3TagType⟩ := by
  simp [envQbe3Witness, envW3, envW2, envW1, addMonoDefnEnv, VEnv.addDefEq, VEnv.addConstRaw]

theorem envQbe3Witness_defeq_valTag :
    envQbe3Witness.defeqs ⟨0, .const vNameQbe3ValTag [], vQbe3TagVal, vQbe3TagType⟩ := by
  simp [envQbe3Witness, envW3, envW2, addMonoDefnEnv, VEnv.addDefEq, VEnv.addConstRaw]

theorem envQbe3Witness_defeq_sing :
    envQbe3Witness.defeqs ⟨0, .const vNameQbe3Sing [], vQbe3SingVal, vQbe3SingType⟩ := by
  simp [envQbe3Witness, envW3, addMonoDefnEnv, VEnv.addDefEq, VEnv.addConstRaw]

theorem envQbe3Witness_defeq_eval :
    envQbe3Witness.defeqs ⟨0, .const vNameQbe3Eval [], vQbe3EvalVal, vQbe3EvalType⟩ := by
  simp [envQbe3Witness, addMonoDefnEnv, VEnv.addDefEq, VEnv.addConstRaw]

theorem budQbe3Witness8_okDefEq_modTag :
    budQbe3Witness8.okDefEq ⟨0, .const vNameQbe3ModTag [], vQbe3TagVal, vQbe3TagType⟩ [] :=
  Or.inr ⟨vDefEq_ne_of_lhs_const (vName_last_ne (by decide)),
    Or.inr ⟨vDefEq_ne_of_lhs_const (vName_last_ne (by decide)),
      Or.inr ⟨vDefEq_ne_of_lhs_const (vName_last_ne (by decide)), Or.inl ⟨rfl, rfl⟩⟩⟩⟩

theorem budQbe3Witness8_okDefEq_valTag :
    budQbe3Witness8.okDefEq ⟨0, .const vNameQbe3ValTag [], vQbe3TagVal, vQbe3TagType⟩ [] :=
  Or.inr ⟨vDefEq_ne_of_lhs_const (vName_last_ne (by decide)),
    Or.inr ⟨vDefEq_ne_of_lhs_const (vName_last_ne (by decide)), Or.inl ⟨rfl, rfl⟩⟩⟩

theorem budQbe3Witness8_okDefEq_sing :
    budQbe3Witness8.okDefEq ⟨0, .const vNameQbe3Sing [], vQbe3SingVal, vQbe3SingType⟩ [] :=
  Or.inr ⟨vDefEq_ne_of_lhs_const (vName_last_ne (by decide)), Or.inl ⟨rfl, rfl⟩⟩

theorem budQbe3Witness8_okDefEq_eval :
    budQbe3Witness8.okDefEq ⟨0, .const vNameQbe3Eval [], vQbe3EvalVal, vQbe3EvalType⟩ [] :=
  Or.inl ⟨rfl, rfl⟩

private theorem evalExpr_vQbe3Tag_eq {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {M : ConstInterp H}
    (hM : EnvModel H bud envQbe3Witness M) (hB : VEnvHasBool bud envQbe3Witness)
    {tagNm : VName}
    (hDf : envQbe3Witness.defeqs ⟨0, .const tagNm [], vQbe3TagVal, vQbe3TagType⟩)
    (hokDf : bud.okDefEq ⟨0, .const tagNm [], vQbe3TagVal, vQbe3TagType⟩ [])
    (b : Bool) (P : VExpr)
    (hPMem : H.mem (evalExpr H M (fun _ => 0) [] P) (H.car (H.USetoid 0 H.inBound_zero))) :
    H.sEq (M.val vNameBool [])
      (evalExpr H M (fun _ => 0) [] (.app (.app (.const tagNm []) (vBoolCtor b)) P))
      (evalExpr H M (fun _ => 0) [] (vBoolCtor b)) := by
  let v0 : Nat → Nat := fun _ => 0
  let BoolS := M.val vNameBool []
  have hBoolS : H.IsSetoid BoolS := H.isSetoid_of_mem_USetoid (by
    simpa [evalExpr, VLevel.eval, evalSort_inBound H H.inBound_one] using
      (hM.consts_ok vNameBool ⟨0, .sort (.succ .zero)⟩ [] hB.bool_const rfl hB.ok_bool).2)
  have hbMem : H.mem (evalExpr H M v0 [] (vBoolCtor b)) (H.car BoolS) := by
    cases b
    · simpa [vBoolCtor, evalExpr] using
        (hM.consts_ok vNameBoolFalse ⟨0, .const vNameBool []⟩ [] hB.false_const rfl hB.ok_false).2
    · simpa [vBoolCtor, evalExpr] using
        (hM.consts_ok vNameBoolTrue ⟨0, .const vNameBool []⟩ [] hB.true_const rfl hB.ok_true).2
  have hUnf := hM.defeqs_ok ⟨0, .const tagNm [], vQbe3TagVal, vQbe3TagType⟩ [] hDf rfl hokDf
  let tele2 : List VExpr := [.const vNameBool [], .sort .zero]
  have hTy2 : evalExpr H M v0 [] vQbe3TagType =
      curriedPi H M v0 [] tele2 (fun _ => BoolS) := by rfl
  have hTR2 : TeleRel H M v0 [] [] tele2
      [evalExpr H M v0 [] (vBoolCtor b), evalExpr H M v0 [] P]
      [evalExpr H M v0 [] (vBoolCtor b), evalExpr H M v0 [] P] := by
    refine .cons rfl hBoolS (hBoolS.sEq_refl hbMem) (.cons rfl ?_ ?_ .nil)
    · simp only [evalExpr, VLevel.eval, evalSort_inBound H H.inBound_zero]
      exact H.isSetoid_USetoid 0 H.inBound_zero
    · simp only [evalExpr, VLevel.eval, evalSort_inBound H H.inBound_zero]
      exact H.sEq_USetoid.mpr ⟨hPMem, rfl⟩
  have hApp := (foldApps_sEq_curriedPi (hTy2 ▸ hUnf.1) (hTy2 ▸ hUnf.2) hTR2).2
  simp only [evalExpr, List.map_nil, foldApps_cons, foldApps_nil, vQbe3TagVal,
    VLevel.eval, evalSort_inBound H H.inBound_zero, List.getD_cons_zero,
    List.getD_cons_succ] at hApp
  rw [H.rawApp_rawLam hbMem, H.rawApp_rawLam hPMem] at hApp
  exact hApp

private theorem evalExpr_vBoolRecProp_eq {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {M : ConstInterp H}
    (hM : EnvModel H bud envQbe3Witness M) (hB : VEnvHasBool bud envQbe3Witness)
    (hCanEq : HasCanonicalEq H M)
    (kV : H.Val) (hkMem : H.mem kV (H.car (H.USetoid 0 H.inBound_zero)))
    (bV : H.Val) :
    (H.sEq (M.val vNameBool []) bV (M.val vNameBoolFalse []) →
      foldApps H (M.val vNameBool.mkRec [1])
        [H.rawLam (H.car (M.val vNameBool [])) (fun _ => H.USetoid 0 H.inBound_zero),
         evalExpr H M (fun _ => 0) [] vEqBoolFalseTrue, kV, bV] = H.propFalse) ∧
    (H.sEq (M.val vNameBool []) bV (M.val vNameBoolTrue []) →
      foldApps H (M.val vNameBool.mkRec [1])
        [H.rawLam (H.car (M.val vNameBool [])) (fun _ => H.USetoid 0 H.inBound_zero),
         evalExpr H M (fun _ => 0) [] vEqBoolFalseTrue, kV, bV] = kV) := by
  have hEqPF : evalExpr H M (fun _ => 0) [] vEqBoolFalseTrue = H.propFalse :=
    evalExpr_eq_bool_false_true_eq_propFalse hM hB hCanEq
  rw [hEqPF]
  let v1 : Nat → Nat := fun i => ([1] : List Nat).getD i 0
  have hv10 : v1 0 = 1 := rfl
  let BoolS := M.val vNameBool []
  have hBoolS : H.IsSetoid BoolS := H.isSetoid_of_mem_USetoid (by
    simpa [evalExpr, VLevel.eval, evalSort_inBound H H.inBound_one] using
      (hM.consts_ok vNameBool ⟨0, .sort (.succ .zero)⟩ [] hB.bool_const rfl hB.ok_bool).2)
  have hFMem : H.mem H.propFalse (H.car (H.USetoid 0 H.inBound_zero)) :=
    H.mem_USetoid_zero.mpr (H.mem_propSet.mpr (Or.inl rfl))
  have hbFMem : H.mem (M.val vNameBoolFalse []) (H.car BoolS) := by
    simpa [evalExpr] using
      (hM.consts_ok vNameBoolFalse ⟨0, .const vNameBool []⟩ [] hB.false_const rfl hB.ok_false).2
  have hbTMem : H.mem (M.val vNameBoolTrue []) (H.car BoolS) := by
    simpa [evalExpr] using
      (hM.consts_ok vNameBoolTrue ⟨0, .const vNameBool []⟩ [] hB.true_const rfl hB.ok_true).2
  let mot := H.rawLam (H.car BoolS) (fun _ => H.USetoid 0 H.inBound_zero)
  have hRMot : H.IsRespFam BoolS (fun _ => H.USetoid 1 H.inBound_one) :=
    ⟨hBoolS, fun _ _ => H.isSetoid_USetoid 1 H.inBound_one, fun _ _ _ => rfl⟩
  have hMotMem : H.mem mot (H.car (H.sPi BoolS fun _ => H.USetoid 1 H.inBound_one)) := by
    apply H.sLam_mem_sPi hRMot
    intro _ _ _
    exact H.sEq_USetoid.mpr ⟨H.USetoid_mem_succ 0 H.inBound_zero H.inBound_one, rfl⟩
  have hMotApp : ∀ x, H.mem x (H.car BoolS) → H.rawApp mot x = H.USetoid 0 H.inBound_zero :=
    fun _ hx => H.rawApp_rawLam hx
  let tele : List VExpr :=
    [ .forallE (.const vNameBool []) (.sort (.param 0))
    , .app (.bvar 0) (.const vNameBoolFalse [])
    , .app (.bvar 1) (.const vNameBoolTrue []) ]
  have hTR : TeleRel H M v1 [] [] tele
      [mot, H.propFalse, kV] [mot, H.propFalse, kV] := by
    refine .cons rfl ?_ ?_ (.cons rfl ?_ ?_ (.cons rfl ?_ ?_ .nil))
    · simp only [evalExpr, VLevel.eval, hv10, evalSort_inBound H H.inBound_one, List.map_nil]
      exact H.isSetoid_sPi_of_resp hRMot
    · simp only [evalExpr, VLevel.eval, hv10, evalSort_inBound H H.inBound_one, List.map_nil]
      exact (H.isSetoid_sPi_of_resp hRMot).sEq_refl hMotMem
    · simp only [evalExpr, List.getD_cons_zero, List.map_nil]
      change H.IsSetoid (H.rawApp mot (M.val vNameBoolFalse []))
      rw [hMotApp _ hbFMem]; exact H.isSetoid_USetoid 0 H.inBound_zero
    · simp only [evalExpr, List.getD_cons_zero, List.map_nil]
      change H.sEq (H.rawApp mot (M.val vNameBoolFalse [])) H.propFalse H.propFalse
      rw [hMotApp _ hbFMem]; exact H.sEq_USetoid.mpr ⟨hFMem, rfl⟩
    · simp only [evalExpr, List.getD_cons_succ, List.getD_cons_zero, List.map_nil]
      change H.IsSetoid (H.rawApp mot (M.val vNameBoolTrue []))
      rw [hMotApp _ hbTMem]; exact H.isSetoid_USetoid 0 H.inBound_zero
    · simp only [evalExpr, List.getD_cons_succ, List.getD_cons_zero, List.map_nil]
      change H.sEq (H.rawApp mot (M.val vNameBoolTrue [])) kV kV
      rw [hMotApp _ hbTMem]; exact H.sEq_USetoid.mpr ⟨hkMem, rfl⟩
  have hRecOk := hM.consts_ok vNameBool.mkRec ⟨1, vBoolRecType⟩ [1] hB.rec_const rfl hB.ok_rec1
  have hRecTy : evalExpr H M v1 [] vBoolRecType =
      curriedPi H M v1 [] tele (fun ρ' =>
        evalExpr H M v1 ρ' (.forallE (.const vNameBool []) (.app (.bvar 3) (.bvar 0)))) := rfl
  have hgPi := foldApps_sEq_curriedPi (hRecTy ▸ hRecOk.1)
    ((hRecTy ▸ hRecOk.1).sEq_refl (hRecTy ▸ hRecOk.2)) hTR
  have hResp : ∀ x y, H.sEq BoolS x y →
      H.rawApp (foldApps H (M.val vNameBool.mkRec [1]) [mot, H.propFalse, kV]) x =
      H.rawApp (foldApps H (M.val vNameBool.mkRec [1]) [mot, H.propFalse, kV]) y := by
    intro x y hxy
    have hR := ((H.mem_car_sPi (H.isSetoid_sPi_iff.mp hgPi.1)).mp
      (hgPi.1.sEq_mem_left hgPi.2)).2 x y hxy
    have hxM : H.mem x (H.car BoolS) := hBoolS.sEq_mem_left hxy
    change H.sEq (H.rawApp mot x) _ _ at hR
    rw [hMotApp x hxM, H.sEq_USetoid] at hR
    exact hR.2
  have hAppF : H.rawApp (foldApps H (M.val vNameBool.mkRec [1]) [mot, H.propFalse, kV])
      (M.val vNameBoolFalse []) = H.propFalse := by
    have hIota := hM.defeqs_ok vBoolIotaFalse [1] hB.iota_false rfl hB.ok_iota_false1
    have h1 : evalExpr H M v1 [] vBoolIotaFalse.type = curriedPi H M v1 [] tele
        (fun ρ' => evalExpr H M v1 ρ' (.app (.bvar 2) (.const vNameBoolFalse []))) := rfl
    have h2 : evalExpr H M v1 [] vBoolIotaFalse.lhs = curriedLam H M v1 [] tele
        (fun ρ' => evalExpr H M v1 ρ' (VExpr.apps (.const vNameBool.mkRec [.param 0])
          [.bvar 2, .bvar 1, .bvar 0, .const vNameBoolFalse []])) := rfl
    have h3 : evalExpr H M v1 [] vBoolIotaFalse.rhs =
        curriedLam H M v1 [] tele (fun ρ' => evalExpr H M v1 ρ' (.bvar 1)) := rfl
    have hf := (foldApps_sEq_curriedPi (h1 ▸ hIota.1) (h1 ▸ hIota.2) hTR).2
    rw [h2, h3, foldApps_curriedLam H M v1 hTR, foldApps_curriedLam H M v1 hTR] at hf
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.append_assoc,
      List.singleton_append, evalExpr_apps_eq_foldApps, evalExpr, List.map_cons, List.map_nil,
      VLevel.eval, foldApps_cons, foldApps_nil] at hf
    change H.sEq (H.rawApp mot (M.val vNameBoolFalse [])) _ _ at hf
    rw [hMotApp _ hbFMem, H.sEq_USetoid] at hf
    exact hf.2
  have hAppT : H.rawApp (foldApps H (M.val vNameBool.mkRec [1]) [mot, H.propFalse, kV])
      (M.val vNameBoolTrue []) = kV := by
    have hIota := hM.defeqs_ok vBoolIotaTrue [1] hB.iota_true rfl hB.ok_iota_true1
    have h1 : evalExpr H M v1 [] vBoolIotaTrue.type = curriedPi H M v1 [] tele
        (fun ρ' => evalExpr H M v1 ρ' (.app (.bvar 2) (.const vNameBoolTrue []))) := rfl
    have h2 : evalExpr H M v1 [] vBoolIotaTrue.lhs = curriedLam H M v1 [] tele
        (fun ρ' => evalExpr H M v1 ρ' (VExpr.apps (.const vNameBool.mkRec [.param 0])
          [.bvar 2, .bvar 1, .bvar 0, .const vNameBoolTrue []])) := rfl
    have h3 : evalExpr H M v1 [] vBoolIotaTrue.rhs =
        curriedLam H M v1 [] tele (fun ρ' => evalExpr H M v1 ρ' (.bvar 0)) := rfl
    have hf := (foldApps_sEq_curriedPi (h1 ▸ hIota.1) (h1 ▸ hIota.2) hTR).2
    rw [h2, h3, foldApps_curriedLam H M v1 hTR, foldApps_curriedLam H M v1 hTR] at hf
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.append_assoc,
      List.singleton_append, evalExpr_apps_eq_foldApps, evalExpr, List.map_cons, List.map_nil,
      VLevel.eval, foldApps_cons, foldApps_nil] at hf
    change H.sEq (H.rawApp mot (M.val vNameBoolTrue [])) _ _ at hf
    rw [hMotApp _ hbTMem, H.sEq_USetoid] at hf
    exact hf.2
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simpa [foldApps] using (hResp bV (M.val vNameBoolFalse []) h).trans hAppF
  · simpa [foldApps] using (hResp bV (M.val vNameBoolTrue []) h).trans hAppT

private theorem evalExpr_vPropPair_mem {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {a b : VExpr}
    (hbCl : b.ClosedN 0)
    (ha : H.mem (evalExpr H M (fun _ => 0) [] a) (H.car (H.USetoid 0 H.inBound_zero)))
    (hb : H.mem (evalExpr H M (fun _ => 0) [] b) (H.car (H.USetoid 0 H.inBound_zero))) :
    H.mem (evalExpr H M (fun _ => 0) [] (vPropPair a b)) (H.car (H.USetoid 0 H.inBound_zero)) := by
  have hSb : ∀ x, evalExpr H M (fun _ => 0) [x] b = evalExpr H M (fun _ => 0) [] b := fun x =>
    evalExpr_closed0 H M (fun _ => 0) hbCl [x]
  dsimp only [vPropPair, evalExpr]
  exact H.sPi_mem_USetoid (u := 0) (v := 0) (hu := H.inBound_zero) (hv := H.inBound_zero)
    (himax := H.inBound_zero) ha (fun x _ => by rw [hSb x]; exact hb)
    (fun x y _ => by rw [hSb x, hSb y])

private theorem evalExpr_vNatProp_mem {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {M : ConstInterp H}
    (hM : EnvModel H bud envQbe3Witness M)
    (hF : envQbe3Witness.constants vNameFalse = some ⟨0, .sort .zero⟩)
    (hokF : bud.okConst vNameFalse [])
    (hT : envQbe3Witness.constants vNameTrue = some ⟨0, .sort .zero⟩)
    (hokT : bud.okConst vNameTrue []) (n : Nat) :
    H.mem (evalExpr H M (fun _ => 0) [] (vNatProp n)) (H.car (H.USetoid 0 H.inBound_zero)) := by
  have hFM : H.mem (evalExpr H M (fun _ => 0) [] vProp0) (H.car (H.USetoid 0 H.inBound_zero)) := by
    simpa [vProp0, evalExpr, VLevel.eval, evalSort_inBound H H.inBound_zero] using
      (hM.consts_ok vNameFalse ⟨0, .sort .zero⟩ [] hF rfl hokF).2
  have hTM : H.mem (evalExpr H M (fun _ => 0) [] vProp1) (H.car (H.USetoid 0 H.inBound_zero)) := by
    simpa [vProp1, evalExpr, VLevel.eval, evalSort_inBound H H.inBound_zero] using
      (hM.consts_ok vNameTrue ⟨0, .sort .zero⟩ [] hT rfl hokT).2
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold vNatProp
    by_cases h0 : n = 0
    · simp only [h0, ↓reduceDIte]; exact hFM
    · simp only [h0, ↓reduceDIte]
      refine evalExpr_vPropPair_mem (vNatProp_wf (n / 2)).2 ?_ (ih (n / 2) (by omega))
      split
      · exact hFM
      · exact hTM

private theorem evalExpr_vListProp_mem {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {M : ConstInterp H} {α : Type} {f : α → VExpr}
    (hM : EnvModel H bud envQbe3Witness M)
    (hF : envQbe3Witness.constants vNameFalse = some ⟨0, .sort .zero⟩)
    (hokF : bud.okConst vNameFalse [])
    (hfw : ∀ x, (f x).WF 0 0)
    (hfm : ∀ x, H.mem (evalExpr H M (fun _ => 0) [] (f x)) (H.car (H.USetoid 0 H.inBound_zero))) :
    ∀ xs, H.mem (evalExpr H M (fun _ => 0) [] (vListProp f xs))
      (H.car (H.USetoid 0 H.inBound_zero))
  | [] => by
      simpa [vListProp, vProp0, evalExpr, VLevel.eval, evalSort_inBound H H.inBound_zero] using
        (hM.consts_ok vNameFalse ⟨0, .sort .zero⟩ [] hF rfl hokF).2
  | x :: xs =>
      evalExpr_vPropPair_mem (vListProp_wf hfw xs).2 (hfm x)
        (evalExpr_vListProp_mem hM hF hokF hfw hfm xs)

private theorem evalExpr_vModPayloadProp_mem {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud : VBudget} {M : ConstInterp H}
    (hM : EnvModel H bud envQbe3Witness M)
    (hF : envQbe3Witness.constants vNameFalse = some ⟨0, .sort .zero⟩)
    (hokF : bud.okConst vNameFalse [])
    (hT : envQbe3Witness.constants vNameTrue = some ⟨0, .sort .zero⟩)
    (hokT : bud.okConst vNameTrue []) (m : Module) :
    H.mem (evalExpr H M (fun _ => 0) [] (vModPayloadProp m))
      (H.car (H.USetoid 0 H.inBound_zero)) := by
  have hFM : H.mem (evalExpr H M (fun _ => 0) [] vProp0) (H.car (H.USetoid 0 H.inBound_zero)) := by
    simpa [vProp0, evalExpr, VLevel.eval, evalSort_inBound H H.inBound_zero] using
      (hM.consts_ok vNameFalse ⟨0, .sort .zero⟩ [] hF rfl hokF).2
  have hNat := evalExpr_vNatProp_mem hM hF hokF hT hokT
  have hTy : ∀ t, H.mem (evalExpr H M (fun _ => 0) [] (vTyProp t))
      (H.car (H.USetoid 0 H.inBound_zero)) := by
    intro t; induction t with
    | bool => exact evalExpr_vPropPair_mem trivial (hNat 0) hFM
    | bits n => exact evalExpr_vPropPair_mem (vNatProp_wf n).2 (hNat 1) (hNat n)
    | float f => exact evalExpr_vPropPair_mem (vNatProp_wf _).2 (hNat 2) (hNat _)
    | pair a b iha ihb =>
      exact evalExpr_vPropPair_mem (vPropPair_wf (vTyProp_wf a) (vTyProp_wf b)).2 (hNat 3)
        (evalExpr_vPropPair_mem (vTyProp_wf b).2 iha ihb)
  have hIt : ∀ it, H.mem (evalExpr H M (fun _ => 0) [] (vRodataItemProp it))
      (H.car (H.USetoid 0 H.inBound_zero)) := fun it => by
    cases it with
    | bytes _ => exact evalExpr_vPropPair_mem (vNatProp_wf _).2 (hNat 0) (hNat _)
    | zero n => exact evalExpr_vPropPair_mem (vNatProp_wf n).2 (hNat 1) (hNat n)
    | fnPtr _ => exact evalExpr_vPropPair_mem (vNatProp_wf _).2 (hNat 2) (hNat _)
    | roPtr _ _ =>
      exact evalExpr_vPropPair_mem (vPropPair_wf (vNatProp_wf _) (vNatProp_wf _)).2 (hNat 3)
        (evalExpr_vPropPair_mem (vNatProp_wf _).2 (hNat _) (hNat _))
  have hExtW : ∀ e, (vExternProp e).WF 0 0 := fun _ =>
    vPropPair_wf (vNatProp_wf _)
      (vPropPair_wf (vListProp_wf vTyProp_wf _) (vListProp_wf vTyProp_wf _))
  have hExtM : ∀ e, H.mem (evalExpr H M (fun _ => 0) [] (vExternProp e))
      (H.car (H.USetoid 0 H.inBound_zero)) := fun e =>
    evalExpr_vPropPair_mem (vPropPair_wf (vListProp_wf vTyProp_wf _) (vListProp_wf vTyProp_wf _)).2
      (hNat _)
      (evalExpr_vPropPair_mem (vListProp_wf vTyProp_wf _).2
        (evalExpr_vListProp_mem hM hF hokF vTyProp_wf hTy _)
        (evalExpr_vListProp_mem hM hF hokF vTyProp_wf hTy _))
  have hRoW : ∀ r, (vRodataDefProp r).WF 0 0 := fun _ =>
    vPropPair_wf (vNatProp_wf _) (vPropPair_wf (vNatProp_wf _)
      (vPropPair_wf (vListProp_wf vRodataItemProp_wf _) (vNatProp_wf _)))
  have hRoM : ∀ r, H.mem (evalExpr H M (fun _ => 0) [] (vRodataDefProp r))
      (H.car (H.USetoid 0 H.inBound_zero)) := fun r =>
    evalExpr_vPropPair_mem
      (vPropPair_wf (vNatProp_wf _)
        (vPropPair_wf (vListProp_wf vRodataItemProp_wf _) (vNatProp_wf _))).2
      (hNat _)
      (evalExpr_vPropPair_mem (vPropPair_wf (vListProp_wf vRodataItemProp_wf _) (vNatProp_wf _)).2
        (hNat _)
        (evalExpr_vPropPair_mem (vNatProp_wf _).2
          (evalExpr_vListProp_mem hM hF hokF vRodataItemProp_wf hIt _) (hNat _)))
  exact evalExpr_vPropPair_mem
    (vPropPair_wf (vListProp_wf hExtW _)
      (vPropPair_wf (vListProp_wf (fun _ => vNatProp_wf _) _) (vListProp_wf hRoW _))).2
    (hNat _)
    (evalExpr_vPropPair_mem
      (vPropPair_wf (vListProp_wf (fun _ => vNatProp_wf _) _) (vListProp_wf hRoW _)).2
      (evalExpr_vListProp_mem hM hF hokF hExtW hExtM _)
      (evalExpr_vPropPair_mem (vListProp_wf hRoW _).2
        (evalExpr_vListProp_mem hM hF hokF (fun _ => vNatProp_wf _) (fun _ => hNat _) _)
        (evalExpr_vListProp_mem hM hF hokF hRoW hRoM _)))

private theorem evalExpr_vQbe3Sing_false_of_not_ret42 {InBound : Nat → Prop}
    {H : SemHierarchy InBound} {bud : VBudget} {M : ConstInterp H}
    (hM : EnvModel H bud envQbe3Witness M) (hB : VEnvHasBool bud envQbe3Witness)
    (hCanEq : HasCanonicalEq H M)
    (hF : envQbe3Witness.constants vNameFalse = some ⟨0, .sort .zero⟩)
    (hokF : bud.okConst vNameFalse [])
    (hT : envQbe3Witness.constants vNameTrue = some ⟨0, .sort .zero⟩)
    (hokT : bud.okConst vNameTrue [])
    (hokMod : bud.okDefEq ⟨0, .const vNameQbe3ModTag [], vQbe3TagVal, vQbe3TagType⟩ [])
    (hokVal : bud.okDefEq ⟨0, .const vNameQbe3ValTag [], vQbe3TagVal, vQbe3TagType⟩ [])
    (hokSing : bud.okDefEq ⟨0, .const vNameQbe3Sing [], vQbe3SingVal, vQbe3SingType⟩ [])
    (mod : Module) (fn : Sym) (b0 b1 b2 : ByteArray)
    (hnotAll : ¬ (isRet42Mod mod = true ∧ fn = "qbe3_ret42" ∧
      b0 = ByteArray.empty ∧ b1 = ByteArray.empty ∧ b2 = ByteArray.empty)) :
    evalExpr H M (fun _ => 0) []
      (vMkQbe3WpSingletonApp {} qbe3ConcreteSyntaxCodec mod fn b0 b1 b2) =
      H.propFalse := by
  let v0 : Nat → Nat := fun _ => 0
  let BoolS := M.val vNameBool []
  have hBoolS : H.IsSetoid BoolS := H.isSetoid_of_mem_USetoid (by
    simpa [evalExpr, VLevel.eval, evalSort_inBound H H.inBound_one] using
      (hM.consts_ok vNameBool ⟨0, .sort (.succ .zero)⟩ [] hB.bool_const rfl hB.ok_bool).2)
  have hFM : H.mem H.propFalse (H.car (H.USetoid 0 H.inBound_zero)) :=
    H.mem_USetoid_zero.mpr (H.mem_propSet.mpr (Or.inl rfl))
  have hTM : H.mem (M.val vNameTrue []) (H.car (H.USetoid 0 H.inBound_zero)) := by
    simpa [evalExpr, VLevel.eval, evalSort_inBound H H.inBound_zero] using
      (hM.consts_ok vNameTrue ⟨0, .sort .zero⟩ [] hT rfl hokT).2
  have hEqM := evalExpr_vQbe3Tag_eq hM hB envQbe3Witness_defeq_modTag hokMod
    (isRet42Mod mod) (vModPayloadProp mod) (evalExpr_vModPayloadProp_mem hM hF hokF hT hokT mod)
  have hEqF := evalExpr_vQbe3Tag_eq hM hB envQbe3Witness_defeq_valTag hokVal
    (fn == "qbe3_ret42") (vSymProp fn) (evalExpr_vNatProp_mem hM hF hokF hT hokT _)
  have hEq0 := evalExpr_vQbe3Tag_eq hM hB envQbe3Witness_defeq_valTag hokVal
    (b0 == ByteArray.empty) (vBytesProp b0) (evalExpr_vNatProp_mem hM hF hokF hT hokT _)
  have hEq1 := evalExpr_vQbe3Tag_eq hM hB envQbe3Witness_defeq_valTag hokVal
    (b1 == ByteArray.empty) (vBytesProp b1) (evalExpr_vNatProp_mem hM hF hokF hT hokT _)
  have hEq2 := evalExpr_vQbe3Tag_eq hM hB envQbe3Witness_defeq_valTag hokVal
    (b2 == ByteArray.empty) (vBytesProp b2) (evalExpr_vNatProp_mem hM hF hokF hT hokT _)
  let aM := evalExpr H M v0 [] (qbe3ConcreteSyntaxCodec.vMod mod)
  let aF := evalExpr H M v0 [] (qbe3ConcreteSyntaxCodec.vSym fn)
  let a0 := evalExpr H M v0 [] (qbe3ConcreteSyntaxCodec.vBytes b0)
  let a1 := evalExpr H M v0 [] (qbe3ConcreteSyntaxCodec.vBytes b1)
  let a2 := evalExpr H M v0 [] (qbe3ConcreteSyntaxCodec.vBytes b2)
  have hMemM := hBoolS.sEq_mem_left hEqM
  have hMemF := hBoolS.sEq_mem_left hEqF
  have hMem0 := hBoolS.sEq_mem_left hEq0
  have hMem1 := hBoolS.sEq_mem_left hEq1
  have hMem2 := hBoolS.sEq_mem_left hEq2
  have hUnf := hM.defeqs_ok ⟨0, .const vNameQbe3Sing [], vQbe3SingVal, vQbe3SingType⟩ []
    envQbe3Witness_defeq_sing rfl hokSing
  let tele5 : List VExpr := List.replicate 5 (.const vNameBool [])
  have hTy5 : evalExpr H M v0 [] vQbe3SingType =
      curriedPi H M v0 [] tele5 (fun _ => H.USetoid 0 H.inBound_zero) := by
    simp [vQbe3SingType, tele5, curriedPi, evalExpr, VLevel.eval, evalSort_inBound H H.inBound_zero]
  have hTR5 : TeleRel H M v0 [] [] tele5 [aM, aF, a0, a1, a2] [aM, aF, a0, a1, a2] :=
    .cons rfl hBoolS (hBoolS.sEq_refl hMemM)
      (.cons rfl hBoolS (hBoolS.sEq_refl hMemF)
        (.cons rfl hBoolS (hBoolS.sEq_refl hMem0)
          (.cons rfl hBoolS (hBoolS.sEq_refl hMem1)
            (.cons rfl hBoolS (hBoolS.sEq_refl hMem2) .nil))))
  have hApp := (foldApps_sEq_curriedPi (hTy5 ▸ hUnf.1) (hTy5 ▸ hUnf.2) hTR5).2
  rw [H.sEq_USetoid] at hApp
  have hL : evalExpr H M v0 []
      (vMkQbe3WpSingletonApp {} qbe3ConcreteSyntaxCodec mod fn b0 b1 b2) =
      foldApps H (evalExpr H M v0 [] vQbe3SingVal) [aM, aF, a0, a1, a2] := by
    have h1 : evalExpr H M v0 []
        (vMkQbe3WpSingletonApp {} qbe3ConcreteSyntaxCodec mod fn b0 b1 b2) =
        foldApps H (M.val vNameQbe3Sing []) [aM, aF, a0, a1, a2] := by
      rw [vMkQbe3WpSingletonApp, evalExpr_apps_eq_foldApps]; rfl
    exact h1.trans hApp.2
  rw [hL]
  simp only [vQbe3SingVal, evalExpr, List.map_nil, foldApps_cons, foldApps_nil]
  have hMemM' : H.mem aM (H.car (M.val vNameBool [])) := hMemM
  have hMemF' : H.mem aF (H.car (M.val vNameBool [])) := hMemF
  have hMem0' : H.mem a0 (H.car (M.val vNameBool [])) := hMem0
  have hMem1' : H.mem a1 (H.car (M.val vNameBool [])) := hMem1
  have hMem2' : H.mem a2 (H.car (M.val vNameBool [])) := hMem2
  rw [H.rawApp_rawLam hMemM', H.rawApp_rawLam hMemF', H.rawApp_rawLam hMem0',
    H.rawApp_rawLam hMem1', H.rawApp_rawLam hMem2']
  simp only [vBoolRecProp, evalExpr_apps_eq_foldApps, evalExpr, List.map_cons, List.map_nil,
    VLevel.eval, evalSort_inBound H H.inBound_zero, List.getD_cons_zero, List.getD_cons_succ,
    foldApps_cons, foldApps_nil]
  rw [evalExpr_closed0 H M v0 (VExpr.wf_of_wfBool (by decide) : vEqBoolFalseTrue.WF 0 0).2
    [a2, a1, a0, aF, aM]]
  have hstep := evalExpr_vBoolRecProp_eq hM hB hCanEq
  have hRecEval : ∀ (b : Bool) (bV kV : H.Val),
      H.sEq BoolS bV (evalExpr H M v0 [] (vBoolCtor b)) →
      H.mem kV (H.car (H.USetoid 0 H.inBound_zero)) →
      foldApps H (M.val vNameBool.mkRec [1])
        [H.rawLam (H.car BoolS) (fun _ => H.USetoid 0 H.inBound_zero),
         evalExpr H M v0 [] vEqBoolFalseTrue, kV, bV] =
        (if b then kV else H.propFalse) := fun b bV kV hb hk => by
    cases b
    · exact (hstep kV hk bV).1 (by simpa [vBoolCtor, evalExpr] using hb)
    · exact (hstep kV hk bV).2 (by simpa [vBoolCtor, evalExpr] using hb)
  have hr2 := hRecEval (b2 == ByteArray.empty) a2 (M.val vNameTrue []) hEq2 hTM
  let r2 := if (b2 == ByteArray.empty) = true then M.val vNameTrue [] else H.propFalse
  have hr2M : H.mem r2 (H.car (H.USetoid 0 H.inBound_zero)) := by
    dsimp only [r2]; split <;> assumption
  have hr1 := hRecEval (b1 == ByteArray.empty) a1 r2 hEq1 hr2M
  let r1 := if (b1 == ByteArray.empty) = true then r2 else H.propFalse
  have hr1M : H.mem r1 (H.car (H.USetoid 0 H.inBound_zero)) := by
    dsimp only [r1]; split <;> assumption
  have hr0 := hRecEval (b0 == ByteArray.empty) a0 r1 hEq0 hr1M
  let r0 := if (b0 == ByteArray.empty) = true then r1 else H.propFalse
  have hr0M : H.mem r0 (H.car (H.USetoid 0 H.inBound_zero)) := by
    dsimp only [r0]; split <;> assumption
  have hrF := hRecEval (fn == "qbe3_ret42") aF r0 hEqF hr0M
  let rF := if (fn == "qbe3_ret42") = true then r0 else H.propFalse
  have hrFM : H.mem rF (H.car (H.USetoid 0 H.inBound_zero)) := by
    dsimp only [rF]; split <;> assumption
  have hrM := hRecEval (isRet42Mod mod) aM rF hEqM hrFM
  dsimp only [BoolS, r2, r1, r0, rF] at hr2 hr1 hr0 hrF hrM
  simp only [Nat.zero_add, foldApps_cons, foldApps_nil] at hr2 hr1 hr0 hrF hrM ⊢
  rw [hr2, hr1, hr0, hrF, hrM]
  cases hm : isRet42Mod mod <;> cases hf : (fn == "qbe3_ret42") <;>
    cases hb0 : (b0 == ByteArray.empty) <;> cases hb1 : (b1 == ByteArray.empty) <;>
    cases hb2 : (b2 == ByteArray.empty) <;> simp
  exact False.elim (hnotAll ⟨hm, beq_iff_eq.mp hf, beq_iff_eq.mp hb0,
    beq_iff_eq.mp hb1, beq_iff_eq.mp hb2⟩)

private theorem vLevel_eval_eq_of_wf0 :
    ∀ {l : VLevel}, l.WF 0 → ∀ (v1 v2 : Nat → Nat), l.eval v1 = l.eval v2
  | .zero, _, _, _ => rfl
  | .succ u, h, v1, v2 => congrArg Nat.succ (vLevel_eval_eq_of_wf0 (l := u) h v1 v2)
  | .max u w, ⟨hu, hw⟩, v1, v2 => by
      simp [VLevel.eval, vLevel_eval_eq_of_wf0 (l := u) hu v1 v2,
        vLevel_eval_eq_of_wf0 (l := w) hw v1 v2]
  | .imax u w, ⟨hu, hw⟩, v1, v2 => by
      simp [VLevel.eval, vLevel_eval_eq_of_wf0 (l := u) hu v1 v2,
        vLevel_eval_eq_of_wf0 (l := w) hw v1 v2]
  | .param _, h, _, _ => nomatch h

private theorem vLookup_levelWF0 {Γ : List VExpr} {i : Nat} {A : VExpr}
    (hΓ : ∀ T ∈ Γ, T.LevelWF 0) (hl : VLookup Γ i A) : A.LevelWF 0 := by
  induction hl with
  | zero => exact VExpr.levelWF_liftN (hΓ _ List.mem_cons_self)
  | succ _ ih => exact VExpr.levelWF_liftN (ih fun T hT => hΓ T (List.mem_cons_of_mem _ hT))

theorem vExpr_liftN_closedN :
    ∀ {e : VExpr} {k : Nat}, e.ClosedN k → ∀ (n : Nat), e.liftN n k = e
  | .bvar i, k, h, n => by
      simp only [VExpr.ClosedN] at h; simp [VExpr.liftN, show ¬ (k ≤ i) by omega]
  | .sort _, _, _, _ => rfl
  | .const _ _, _, _, _ => rfl
  | .app f a, _, ⟨hf, ha⟩, n => by
      simp [VExpr.liftN, vExpr_liftN_closedN hf n, vExpr_liftN_closedN ha n]
  | .lam t b, _, ⟨ht, hb⟩, n => by
      simp [VExpr.liftN, vExpr_liftN_closedN ht n, vExpr_liftN_closedN hb n]
  | .forallE t b, _, ⟨ht, hb⟩, n => by
      simp [VExpr.liftN, vExpr_liftN_closedN ht n, vExpr_liftN_closedN hb n]

theorem vExpr_inst_closedN :
    ∀ {e : VExpr} {k : Nat}, e.ClosedN k → ∀ (e0 : VExpr), e.inst e0 k = e
  | .bvar i, k, h, e0 => by simp only [VExpr.ClosedN] at h; simp [VExpr.inst, h]
  | .sort _, _, _, _ => rfl
  | .const _ _, _, _, _ => rfl
  | .app f a, _, ⟨hf, ha⟩, e0 => by
      simp [VExpr.inst, vExpr_inst_closedN hf e0, vExpr_inst_closedN ha e0]
  | .lam t b, _, ⟨ht, hb⟩, e0 => by
      simp [VExpr.inst, vExpr_inst_closedN ht e0, vExpr_inst_closedN hb e0]
  | .forallE t b, _, ⟨ht, hb⟩, e0 => by
      simp [VExpr.inst, vExpr_inst_closedN ht e0, vExpr_inst_closedN hb e0]

private theorem isDefEqB_zero_lift_uv {InBound : Nat → Prop} {bud : VBudget} {env : SpecVEnv}
    {v0 : Nat → Nat} {Γ : List VExpr} {e1 e2 A : VExpr}
    (h : IsDefEqB InBound bud env 0 v0 Γ e1 e2 A)
    (hΓ : ∀ T ∈ Γ, T.LevelWF 0) (U : Nat) (v : Nat → Nat) :
    e1.LevelWF 0 ∧ e2.LevelWF 0 ∧ A.LevelWF 0 ∧ IsDefEqB InBound bud env U v Γ e1 e2 A := by
  induction h with
  | bvar hl => exact ⟨trivial, trivial, vLookup_levelWF0 hΓ hl, .bvar hl⟩
  | symm _ ih =>
    obtain ⟨h1, h2, hA, hd⟩ := ih hΓ
    exact ⟨h2, h1, hA, .symm hd⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨h1, _, hA, hd1⟩ := ih1 hΓ
    obtain ⟨_, h3, _, hd2⟩ := ih2 hΓ
    exact ⟨h1, h3, hA, .trans hd1 hd2⟩
  | sortDF h1 h2 heq hIn =>
    have hev : VLevel.eval v _ = VLevel.eval v0 _ := vLevel_eval_eq_of_wf0 h1 v v0
    exact ⟨h1, h2, h1, .sortDF (VLevel.wf_mono (Nat.zero_le U) h1)
      (VLevel.wf_mono (Nat.zero_le U) h2) heq (by rw [hev]; exact hIn)⟩
  | constDF hc hl1 hl2 hw1 hw2 heq hok =>
    have hmap : List.map (VLevel.eval v) _ = List.map (VLevel.eval v0) _ :=
      List.map_congr_left fun l hl => vLevel_eval_eq_of_wf0 (hw1 l hl) v v0
    exact ⟨hw1, hw2, VExpr.levelWF_instL _ hw1,
      .constDF hc hl1 hl2 (fun l hl => VLevel.wf_mono (Nat.zero_le U) (hw1 l hl))
        (fun l hl => VLevel.wf_mono (Nat.zero_le U) (hw2 l hl)) heq (by rw [hmap]; exact hok)⟩
  | appDF _ _ ihf iha =>
    obtain ⟨hf1, hf2, hAB, hdf⟩ := ihf hΓ
    obtain ⟨ha1, ha2, _, hda⟩ := iha hΓ
    exact ⟨⟨hf1, ha1⟩, ⟨hf2, ha2⟩, VExpr.levelWF_inst hAB.2 ha1, .appDF hdf hda⟩
  | @lamDF Γ' A1 _ _ _ _ _ hIn _ _ ihA ihb =>
    obtain ⟨hA1, hA2, hu, hdA⟩ := ihA hΓ
    have hΓ' : ∀ T ∈ A1 :: Γ', T.LevelWF 0 := fun T hT => by
      rcases List.mem_cons.mp hT with rfl | hT'; exact hA1; exact hΓ T hT'
    obtain ⟨hb1, hb2, hB, hdb⟩ := ihb hΓ'
    have hev := vLevel_eval_eq_of_wf0 hu v v0
    exact ⟨⟨hA1, hb1⟩, ⟨hA2, hb2⟩, ⟨hA1, hB⟩, .lamDF (by rw [hev]; exact hIn) hdA hdb⟩
  | @forallEDF Γ' A1 _ _ _ _ _ hInu hInw _ _ ihA ihB =>
    obtain ⟨hA1, hA2, hu, hdA⟩ := ihA hΓ
    have hΓ' : ∀ T ∈ A1 :: Γ', T.LevelWF 0 := fun T hT => by
      rcases List.mem_cons.mp hT with rfl | hT'; exact hA1; exact hΓ T hT'
    obtain ⟨hB1, hB2, hw, hdB⟩ := ihB hΓ'
    have hevu := vLevel_eval_eq_of_wf0 hu v v0
    have hevw := vLevel_eval_eq_of_wf0 hw v v0
    exact ⟨⟨hA1, hB1⟩, ⟨hA2, hB2⟩, ⟨hu, hw⟩,
      .forallEDF (by rw [hevu]; exact hInu) (by rw [hevw]; exact hInw) hdA hdB⟩
  | defeq hIn _ _ ihAB ihe =>
    obtain ⟨_, hB, hu, hdAB⟩ := ihAB hΓ
    obtain ⟨h1, h2, _, hde⟩ := ihe hΓ
    have hev := vLevel_eval_eq_of_wf0 hu v v0
    exact ⟨h1, h2, hB, .defeq (by rw [hev]; exact hIn) hdAB hde⟩
  | @beta Γ' A' _ _ _ _ hIn _ _ _ ihA ihb iha =>
    obtain ⟨hA, _, hu, hdA⟩ := ihA hΓ
    have hΓ' : ∀ T ∈ A' :: Γ', T.LevelWF 0 := fun T hT => by
      rcases List.mem_cons.mp hT with rfl | hT'; exact hA; exact hΓ T hT'
    obtain ⟨hb, _, hB, hdb⟩ := ihb hΓ'
    obtain ⟨ha, _, _, hda⟩ := iha hΓ
    have hev := vLevel_eval_eq_of_wf0 hu v v0
    exact ⟨⟨⟨hA, hb⟩, ha⟩, VExpr.levelWF_inst hb ha, VExpr.levelWF_inst hB ha,
      .beta (by rw [hev]; exact hIn) hdA hdb hda⟩
  | eta hIn _ _ ihf ihA =>
    obtain ⟨hf, _, hAB, hdf⟩ := ihf hΓ
    obtain ⟨hA, _, hu, hdA⟩ := ihA hΓ
    have hev := vLevel_eval_eq_of_wf0 hu v v0
    exact ⟨⟨hA, ⟨VExpr.levelWF_liftN hf, trivial⟩⟩, hf, hAB,
      .eta (by rw [hev]; exact hIn) hdf hdA⟩
  | proofIrrel _ _ _ ihp ih1 ih2 =>
    obtain ⟨hp, _, _, hdp⟩ := ihp hΓ
    obtain ⟨h1, _, _, hd1⟩ := ih1 hΓ
    obtain ⟨h2, _, _, hd2⟩ := ih2 hΓ
    exact ⟨h1, h2, hp, .proofIrrel hdp hd1 hd2⟩
  | extra hdf hlen hwf hok =>
    have hmap : List.map (VLevel.eval v) _ = List.map (VLevel.eval v0) _ :=
      List.map_congr_left fun l hl => vLevel_eval_eq_of_wf0 (hwf l hl) v v0
    exact ⟨VExpr.levelWF_instL _ hwf, VExpr.levelWF_instL _ hwf, VExpr.levelWF_instL _ hwf,
      .extra hdf hlen (fun l hl => VLevel.wf_mono (Nat.zero_le U) (hwf l hl))
        (by rw [hmap]; exact hok)⟩

private theorem isDefEqB_vQbe3Eval_eq_out42 {InBound : Nat → Prop} {bud : VBudget}
    (hB : VEnvHasBool bud envQbe3Witness)
    (hIn0 : InBound 0) (hIn1 : InBound 1)
    (hokEvalDf : bud.okDefEq ⟨0, .const vNameQbe3Eval [], vQbe3EvalVal, vQbe3EvalType⟩ [])
    (hokModC : bud.okConst vNameQbe3ModTag [])
    (hokValC : bud.okConst vNameQbe3ValTag [])
    (hokSingC : bud.okConst vNameQbe3Sing [])
    (hokF : bud.okConst vNameFalse []) (hokT : bud.okConst vNameTrue [])
    (hcl : envQbe3Witness.Closed)
    (mod : Module) (fn : Sym) (b0 b1 b2 : ByteArray) (h' : VExpr)
    (hty : HasTypeB InBound bud envQbe3Witness 0 (fun _ => 0) [] h'
      (vMkQbe3WpSingletonApp {} qbe3ConcreteSyntaxCodec mod fn b0 b1 b2))
    (U : Nat) (v : Nat → Nat) :
    IsDefEqB InBound bud envQbe3Witness U v []
      (vMkEvalQbe3WpApp {} qbe3ConcreteSyntaxCodec mod fn b0 b1 b2 h')
      (vOutProp qbe3Out42) (.sort .zero) := by
  have hle := nv_envQbe3Witness_wf.2.2
  have hF : envQbe3Witness.constants vNameFalse = some ⟨0, .sort .zero⟩ :=
    hle.1 _ _ envPrelude_has_false
  have hT : envQbe3Witness.constants vNameTrue = some ⟨0, .sort .zero⟩ :=
    hle.1 _ _ envPrelude_has_true
  have hModC : envQbe3Witness.constants vNameQbe3ModTag = some ⟨0, vQbe3TagType⟩ := by
    have h1 : vNameQbe3ModTag ≠ vNameQbe3Eval := vName_last_ne (by decide)
    have h2 : vNameQbe3ModTag ≠ vNameQbe3Sing := vName_last_ne (by decide)
    have h3 : vNameQbe3ModTag ≠ vNameQbe3ValTag := vName_last_ne (by decide)
    simp [envQbe3Witness, envW3, envW2, envW1, addMonoDefnEnv, VEnv.addDefEq, VEnv.addConstRaw,
      h1, h2, h3]
  have hValC : envQbe3Witness.constants vNameQbe3ValTag = some ⟨0, vQbe3TagType⟩ := by
    have h1 : vNameQbe3ValTag ≠ vNameQbe3Eval := vName_last_ne (by decide)
    have h2 : vNameQbe3ValTag ≠ vNameQbe3Sing := vName_last_ne (by decide)
    simp [envQbe3Witness, envW3, envW2, addMonoDefnEnv, VEnv.addDefEq, VEnv.addConstRaw, h1, h2]
  have hSingC : envQbe3Witness.constants vNameQbe3Sing = some ⟨0, vQbe3SingType⟩ := by
    have h1 : vNameQbe3Sing ≠ vNameQbe3Eval := vName_last_ne (by decide)
    simp [envQbe3Witness, envW3, addMonoDefnEnv, VEnv.addDefEq, VEnv.addConstRaw, h1]
  have hBoolTy : ∀ Γ, HasTypeB InBound bud envQbe3Witness U v Γ (.const vNameBool [])
      (.sort (.succ .zero)) := fun _ =>
    .constDF hB.bool_const rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hB.ok_bool
  have hBoolV : ∀ Γ b, HasTypeB InBound bud envQbe3Witness U v Γ (vBoolCtor b)
      (.const vNameBool []) := fun _ b => by
    cases b
    · exact .constDF hB.false_const rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
        hB.ok_false
    · exact .constDF hB.true_const rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
        hB.ok_true
  have hPair : ∀ {Γ a b},
      HasTypeB InBound bud envQbe3Witness U v Γ a (.sort .zero) →
      HasTypeB InBound bud envQbe3Witness U v (a :: Γ) b (.sort .zero) →
      HasTypeB InBound bud envQbe3Witness U v Γ (vPropPair a b) (.sort .zero) :=
    fun ha hb => hasTypeB_forall_prop (u := .zero) trivial hIn0 hIn0 hIn1 ha hb
  have hPropNat : ∀ (n : Nat) (Γ : List VExpr),
      HasTypeB InBound bud envQbe3Witness U v Γ (vNatProp n) (.sort .zero) := fun n Γ =>
    hasTypeB_vNatProp hIn0 hIn1 hF hokF hT hokT n U v Γ
  have hPropList : ∀ {α : Type} {f : α → VExpr},
      (∀ x Γ, HasTypeB InBound bud envQbe3Witness U v Γ (f x) (.sort .zero)) →
      ∀ xs Γ, HasTypeB InBound bud envQbe3Witness U v Γ (vListProp f xs) (.sort .zero) := by
    intro α f hf xs; induction xs with
    | nil =>
      intro _; exact .constDF hF rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokF
    | cons x rest ih => intro Γ; exact hPair (hf x Γ) (ih _)
  have hModPay : ∀ Γ,
      HasTypeB InBound bud envQbe3Witness U v Γ (vModPayloadProp mod) (.sort .zero) := fun Γ => by
    have hTy : ∀ t Γ', HasTypeB InBound bud envQbe3Witness U v Γ' (vTyProp t) (.sort .zero) := by
      intro t; induction t with
      | bool =>
        intro Γ'
        exact hPair (hPropNat 0 Γ')
          (.constDF hF rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokF)
      | bits n => intro Γ'; exact hPair (hPropNat 1 Γ') (hPropNat n _)
      | float _ => intro Γ'; exact hPair (hPropNat 2 Γ') (hPropNat _ _)
      | pair a b iha ihb => intro Γ'; exact hPair (hPropNat 3 Γ') (hPair (iha _) (ihb _))
    have hIt : ∀ it Γ',
        HasTypeB InBound bud envQbe3Witness U v Γ' (vRodataItemProp it) (.sort .zero) :=
      fun it Γ' => by cases it with
      | bytes _ => exact hPair (hPropNat 0 Γ') (hPropNat _ _)
      | zero n => exact hPair (hPropNat 1 Γ') (hPropNat n _)
      | fnPtr _ => exact hPair (hPropNat 2 Γ') (hPropNat _ _)
      | roPtr _ _ => exact hPair (hPropNat 3 Γ') (hPair (hPropNat _ _) (hPropNat _ _))
    exact hPair (hPropNat _ Γ)
      (hPair
        (hPropList (fun _ Γ' => hPair (hPropNat _ Γ')
          (hPair (hPropList hTy _ _) (hPropList hTy _ _))) _ _)
        (hPair (hPropList (fun _ => hPropNat _) _ _)
          (hPropList (fun _ Γ' => hPair (hPropNat _ Γ')
            (hPair (hPropNat _ _)
              (hPair (hPropList hIt _ _) (hPropNat _ _)))) _ _)))
  let eM := qbe3ConcreteSyntaxCodec.vMod mod
  let eF := qbe3ConcreteSyntaxCodec.vSym fn
  let e0 := qbe3ConcreteSyntaxCodec.vBytes b0
  let e1 := qbe3ConcreteSyntaxCodec.vBytes b1
  let e2 := qbe3ConcreteSyntaxCodec.vBytes b2
  let o42 := vOutProp qbe3Out42
  have hModTy : ∀ Γ, HasTypeB InBound bud envQbe3Witness U v Γ eM (.const vNameBool []) := fun Γ =>
    .appDF (.appDF (.constDF hModC rfl rfl (fun _ h => by cases h) (fun _ h => by cases h) .nil
      hokModC) (hBoolV Γ _)) (hModPay Γ)
  have hSymTy : ∀ Γ, HasTypeB InBound bud envQbe3Witness U v Γ eF (.const vNameBool []) := fun Γ =>
    .appDF (.appDF (.constDF hValC rfl rfl (fun _ h => by cases h) (fun _ h => by cases h) .nil
      hokValC) (hBoolV Γ _)) (hPropNat _ Γ)
  have hB0Ty : ∀ Γ, HasTypeB InBound bud envQbe3Witness U v Γ e0 (.const vNameBool []) := fun Γ =>
    .appDF (.appDF (.constDF hValC rfl rfl (fun _ h => by cases h) (fun _ h => by cases h) .nil
      hokValC) (hBoolV Γ _)) (hPropNat _ Γ)
  have hB1Ty : ∀ Γ, HasTypeB InBound bud envQbe3Witness U v Γ e1 (.const vNameBool []) := fun Γ =>
    .appDF (.appDF (.constDF hValC rfl rfl (fun _ h => by cases h) (fun _ h => by cases h) .nil
      hokValC) (hBoolV Γ _)) (hPropNat _ Γ)
  have hB2Ty : ∀ Γ, HasTypeB InBound bud envQbe3Witness U v Γ e2 (.const vNameBool []) := fun Γ =>
    .appDF (.appDF (.constDF hValC rfl rfl (fun _ h => by cases h) (fun _ h => by cases h) .nil
      hokValC) (hBoolV Γ _)) (hPropNat _ Γ)
  have hOut42Ty : ∀ Γ, HasTypeB InBound bud envQbe3Witness U v Γ o42 (.sort .zero) := fun Γ =>
    hasTypeB_vOutProp hIn0 hIn1 hF hokF hT hokT qbe3Out42 U v Γ
  have hClM : eM.ClosedN 0 := (qbe3ConcreteSyntaxCodec.vMod_wf mod).2
  have hClF : eF.ClosedN 0 := (qbe3ConcreteSyntaxCodec.vSym_wf fn).2
  have hCl0 : e0.ClosedN 0 := (qbe3ConcreteSyntaxCodec.vBytes_wf b0).2
  have hCl1 : e1.ClosedN 0 := (qbe3ConcreteSyntaxCodec.vBytes_wf b1).2
  have hCl2 : e2.ClosedN 0 := (qbe3ConcreteSyntaxCodec.vBytes_wf b2).2
  have hClO : o42.ClosedN 0 := (qbe3ConcreteSyntaxCodec.vOut_wf qbe3Out42).2
  have hLift : ∀ {e : VExpr}, e.ClosedN 0 → ∀ n, e.liftN n 0 = e := fun hc n =>
    vExpr_liftN_closedN hc n
  have hInst : ∀ {e : VExpr}, e.ClosedN 0 → ∀ e0 k, e.inst e0 k = e := fun hc a k =>
    vExpr_inst_closedN (VExpr.closedN_mono (Nat.zero_le k) hc) a
  have htyU : HasTypeB InBound bud envQbe3Witness U v [] h'
      (vMkQbe3WpSingletonApp {} qbe3ConcreteSyntaxCodec mod fn b0 b1 b2) :=
    (isDefEqB_zero_lift_uv hty (fun _ h => nomatch h) U v).2.2.2
  have hEvalUnf : IsDefEqB InBound bud envQbe3Witness U v []
      (.const vNameQbe3Eval []) vQbe3EvalVal vQbe3EvalType := by
    have h0 := IsDefEqB.extra (InBound := InBound) (bud := bud) (env := envQbe3Witness)
      (U := U) (v := v) (Γ := []) (ls := []) envQbe3Witness_defeq_eval rfl
      (fun _ h => by cases h) hokEvalDf
    have hwfE := hcl.2 _ envQbe3Witness_defeq_eval
    change IsDefEqB InBound bud envQbe3Witness U v []
      (VExpr.instL (VLevel.params 0) (.const vNameQbe3Eval []))
      (VExpr.instL (VLevel.params 0) vQbe3EvalVal)
      (VExpr.instL (VLevel.params 0) vQbe3EvalType) at h0
    rw [VExpr.instL_id (U := 0) hwfE.1.1, VExpr.instL_id (U := 0) hwfE.2.1.1,
      VExpr.instL_id (U := 0) hwfE.2.2.1] at h0
    exact h0
  let s5 := VExpr.apps (.const vNameQbe3Sing []) [.bvar 4, .bvar 3, .bvar 2, .bvar 1, .bvar 0]
  let s4 := VExpr.apps (.const vNameQbe3Sing []) [eM, .bvar 3, .bvar 2, .bvar 1, .bvar 0]
  let s3 := VExpr.apps (.const vNameQbe3Sing []) [eM, eF, .bvar 2, .bvar 1, .bvar 0]
  let s2 := VExpr.apps (.const vNameQbe3Sing []) [eM, eF, e0, .bvar 1, .bvar 0]
  let s1 := VExpr.apps (.const vNameQbe3Sing []) [eM, eF, e0, e1, .bvar 0]
  let s0 := vMkQbe3WpSingletonApp {} qbe3ConcreteSyntaxCodec mod fn b0 b1 b2
  let bTy := VExpr.const vNameBool []
  have hSingC' : ∀ Γ, HasTypeB InBound bud envQbe3Witness U v Γ (.const vNameQbe3Sing [])
      vQbe3SingType := fun _ =>
    .constDF hSingC rfl rfl (fun _ h => by cases h) (fun _ h => by cases h) .nil hokSingC
  have hSing5 : HasTypeB InBound bud envQbe3Witness U v (List.replicate 5 bTy) s5 (.sort .zero) :=
    .appDF (.appDF (.appDF (.appDF (.appDF (hSingC' _)
      (.bvar (.succ (.succ (.succ (.succ .zero))))))
      (.bvar (.succ (.succ (.succ .zero)))))
      (.bvar (.succ (.succ .zero))))
      (.bvar (.succ .zero)))
      (.bvar .zero)
  have hSing4 : HasTypeB InBound bud envQbe3Witness U v (List.replicate 4 bTy) s4 (.sort .zero) :=
    .appDF (.appDF (.appDF (.appDF (.appDF (hSingC' _) (hModTy _))
      (.bvar (.succ (.succ (.succ .zero)))))
      (.bvar (.succ (.succ .zero))))
      (.bvar (.succ .zero)))
      (.bvar .zero)
  have hSing3 : HasTypeB InBound bud envQbe3Witness U v (List.replicate 3 bTy) s3 (.sort .zero) :=
    .appDF (.appDF (.appDF (.appDF (.appDF (hSingC' _) (hModTy _)) (hSymTy _))
      (.bvar (.succ (.succ .zero))))
      (.bvar (.succ .zero)))
      (.bvar .zero)
  have hSing2 : HasTypeB InBound bud envQbe3Witness U v (List.replicate 2 bTy) s2 (.sort .zero) :=
    .appDF (.appDF (.appDF (.appDF (.appDF (hSingC' _) (hModTy _)) (hSymTy _)) (hB0Ty _))
      (.bvar (.succ .zero)))
      (.bvar .zero)
  have hSing1 : HasTypeB InBound bud envQbe3Witness U v [bTy] s1 (.sort .zero) :=
    .appDF (.appDF (.appDF (.appDF (.appDF (hSingC' _) (hModTy _)) (hSymTy _)) (hB0Ty _)) (hB1Ty _))
      (.bvar .zero)
  have hSing0 : HasTypeB InBound bud envQbe3Witness U v [] s0 (.sort .zero) :=
    .appDF (.appDF (.appDF (.appDF (.appDF (hSingC' _) (hModTy _)) (hSymTy _)) (hB0Ty _)) (hB1Ty _))
      (hB2Ty _)
  have hB1 : IsDefEqB InBound bud envQbe3Witness U v []
      (.app (.const vNameQbe3Eval []) eM)
      (.lam bTy (.lam bTy (.lam bTy (.lam bTy (.lam s4 o42)))))
      (.forallE bTy (.forallE bTy (.forallE bTy (.forallE bTy (.forallE s4 (.sort .zero)))))) := by
    have ha := IsDefEqB.appDF hEvalUnf (hModTy [])
    have hb := IsDefEqB.beta (u := .succ .zero) hIn1 (hBoolTy [])
      (.lamDF (u := .succ .zero) hIn1 (hBoolTy _)
        (.lamDF (u := .succ .zero) hIn1 (hBoolTy _)
          (.lamDF (u := .succ .zero) hIn1 (hBoolTy _)
            (.lamDF (u := .succ .zero) hIn1 (hBoolTy _)
              (.lamDF (u := .zero) hIn0 hSing5 (hOut42Ty _)))))) (hModTy [])
    have htr := IsDefEqB.trans ha hb
    simpa [vQbe3EvalVal, vQbe3EvalType, vQbe3SingHeadApp, s4, s5, bTy, VExpr.apps, VExpr.inst,
      hLift hClM, hInst hClO] using htr
  have hB2 : IsDefEqB InBound bud envQbe3Witness U v []
      (.app (.app (.const vNameQbe3Eval []) eM) eF)
      (.lam bTy (.lam bTy (.lam bTy (.lam s3 o42))))
      (.forallE bTy (.forallE bTy (.forallE bTy (.forallE s3 (.sort .zero))))) := by
    have ha := IsDefEqB.appDF hB1 (hSymTy [])
    have hb := IsDefEqB.beta (u := .succ .zero) hIn1 (hBoolTy [])
      (.lamDF (u := .succ .zero) hIn1 (hBoolTy _)
        (.lamDF (u := .succ .zero) hIn1 (hBoolTy _)
          (.lamDF (u := .succ .zero) hIn1 (hBoolTy _)
            (.lamDF (u := .zero) hIn0 hSing4 (hOut42Ty _))))) (hSymTy [])
    have htr := IsDefEqB.trans ha hb
    simpa [s3, s4, bTy, VExpr.apps, VExpr.inst, hInst hClM, hLift hClF, hInst hClO] using htr
  have hB3 : IsDefEqB InBound bud envQbe3Witness U v []
      (.app (.app (.app (.const vNameQbe3Eval []) eM) eF) e0)
      (.lam bTy (.lam bTy (.lam s2 o42)))
      (.forallE bTy (.forallE bTy (.forallE s2 (.sort .zero)))) := by
    have ha := IsDefEqB.appDF hB2 (hB0Ty [])
    have hb := IsDefEqB.beta (u := .succ .zero) hIn1 (hBoolTy [])
      (.lamDF (u := .succ .zero) hIn1 (hBoolTy _)
        (.lamDF (u := .succ .zero) hIn1 (hBoolTy _)
          (.lamDF (u := .zero) hIn0 hSing3 (hOut42Ty _)))) (hB0Ty [])
    have htr := IsDefEqB.trans ha hb
    simpa [s2, s3, bTy, VExpr.apps, VExpr.inst, hInst hClM, hInst hClF, hLift hCl0, hInst hClO]
      using htr
  have hB4 : IsDefEqB InBound bud envQbe3Witness U v []
      (.app (.app (.app (.app (.const vNameQbe3Eval []) eM) eF) e0) e1)
      (.lam bTy (.lam s1 o42))
      (.forallE bTy (.forallE s1 (.sort .zero))) := by
    have ha := IsDefEqB.appDF hB3 (hB1Ty [])
    have hb := IsDefEqB.beta (u := .succ .zero) hIn1 (hBoolTy [])
      (.lamDF (u := .succ .zero) hIn1 (hBoolTy _)
        (.lamDF (u := .zero) hIn0 hSing2 (hOut42Ty _))) (hB1Ty [])
    have htr := IsDefEqB.trans ha hb
    simpa [s1, s2, bTy, VExpr.apps, VExpr.inst, hInst hClM, hInst hClF, hInst hCl0, hLift hCl1,
      hInst hClO] using htr
  have hB5 : IsDefEqB InBound bud envQbe3Witness U v []
      (.app (.app (.app (.app (.app (.const vNameQbe3Eval []) eM) eF) e0) e1) e2)
      (.lam s0 o42)
      (.forallE s0 (.sort .zero)) := by
    have ha := IsDefEqB.appDF hB4 (hB2Ty [])
    have hb := IsDefEqB.beta (u := .succ .zero) hIn1 (hBoolTy [])
      (.lamDF (u := .zero) hIn0 hSing1 (hOut42Ty _)) (hB2Ty [])
    have htr := IsDefEqB.trans ha hb
    simpa [s0, s1, bTy, vMkQbe3WpSingletonApp, vNameQbe3Sing, VExpr.apps, VExpr.inst,
      hInst hClM, hInst hClF, hInst hCl0, hInst hCl1, hLift hCl2, hInst hClO] using htr
  have hB6 : IsDefEqB InBound bud envQbe3Witness U v []
      (.app (.app (.app (.app (.app (.app (.const vNameQbe3Eval []) eM) eF) e0) e1) e2) h')
      o42 (.sort .zero) := by
    have ha := IsDefEqB.appDF hB5 htyU
    have hb := IsDefEqB.beta (u := .zero) hIn0 hSing0 (hOut42Ty _) htyU
    have htr := IsDefEqB.trans ha hb
    simpa [VExpr.inst, hInst hClO] using htr
  exact hB6

theorem ret42_of_vQbe3Sing_inhabited_b8 {mod : Module} {fn : Sym}
    {b0 b1 b2 : ByteArray} {h' : VExpr}
    (hwfMod : ModuleWf mod)
    (hty : HasTypeB (fun k => k ≤ 8) budQbe3Witness8 envQbe3Witness 0 (fun _ => 0) [] h'
      (vMkQbe3WpSingletonApp {} qbe3ConcreteSyntaxCodec mod fn b0 b1 b2)) :
    mod = qbe3Ret42Mod ∧ fn = "qbe3_ret42" ∧
      b0 = ByteArray.empty ∧ b1 = ByteArray.empty ∧ b2 = ByteArray.empty := by
  obtain ⟨hcl, _, M, hM, _, hhooks⟩ :=
    wfStd3B_model_exists boundedHierarchy8 nv_envQbe3Witness_wfStd3B8
  have hle := nv_envQbe3Witness_wf.2.2
  have hokF := budQbe3Witness8_ok_of_root rfl (by decide) budPrelude8_ok_false
  have hokT := budQbe3Witness8_ok_of_root rfl (by decide) budPrelude8_ok_true
  have hAll : isRet42Mod mod = true ∧ fn = "qbe3_ret42" ∧
      b0 = ByteArray.empty ∧ b1 = ByteArray.empty ∧ b2 = ByteArray.empty :=
    Classical.byContradiction fun hnotAll => by
      have hsd := hty.sound hcl hM .nil
      have hev := evalExpr_vQbe3Sing_false_of_not_ret42 hM nv_envQbe3Witness_hasBool_bud8
        (hhooks.1 nv_envQbe3Witness_has_eq).1 (hle.1 _ _ envPrelude_has_false) hokF
        (hle.1 _ _ envPrelude_has_true) hokT budQbe3Witness8_okDefEq_modTag
        budQbe3Witness8_okDefEq_valTag budQbe3Witness8_okDefEq_sing mod fn b0 b1 b2 hnotAll
      rw [hev] at hsd
      have hmem := boundedHierarchy8.isSetoid_propFalse.sEq_mem_left hsd.2.2
      rw [SemHierarchy.propFalse, SemHierarchy.sDisc, boundedHierarchy8.car_mkSetoid] at hmem
      exact boundedHierarchy8.not_mem_empty _ hmem
  exact ⟨eq_qbe3Ret42Mod_of_isRet42Mod hwfMod hAll.1, hAll.2⟩

theorem ret42_of_vQbe3Sing_inhabited_top.{u} (H : OmegaInaccessible.{u})
    {mod : Module} {fn : Sym} {b0 b1 b2 : ByteArray} {h' : VExpr}
    (hwfMod : ModuleWf mod)
    (hty : HasTypeB (fun _ => True) VBudget.top envQbe3Witness 0 (fun _ => 0) [] h'
      (vMkQbe3WpSingletonApp {} qbe3ConcreteSyntaxCodec mod fn b0 b1 b2)) :
    mod = qbe3Ret42Mod ∧ fn = "qbe3_ret42" ∧
      b0 = ByteArray.empty ∧ b1 = ByteArray.empty ∧ b2 = ByteArray.empty := by
  have hwfTop := wfStd3StdHooks_to_wfStd3B_top nv_envQbe3Witness_wfStd3StdHooks
  obtain ⟨hcl, _, M, hM, _, hhooks⟩ := wfStd3B_model_exists H hwfTop.2
  have hle := nv_envQbe3Witness_wf.2.2
  have hAll : isRet42Mod mod = true ∧ fn = "qbe3_ret42" ∧
      b0 = ByteArray.empty ∧ b1 = ByteArray.empty ∧ b2 = ByteArray.empty :=
    Classical.byContradiction fun hnotAll => by
      have hsd := hty.sound hcl hM .nil
      have hev := evalExpr_vQbe3Sing_false_of_not_ret42 hM envQbe3Witness_hasBool_top
        (hhooks.1 nv_envQbe3Witness_has_eq).1 (hle.1 _ _ envPrelude_has_false) trivial
        (hle.1 _ _ envPrelude_has_true) trivial trivial trivial trivial mod fn b0 b1 b2 hnotAll
      rw [hev] at hsd
      have hmem := H.isSetoid_propFalse.sEq_mem_left hsd.2.2
      rw [SemHierarchy.propFalse, SemHierarchy.sDisc, H.car_mkSetoid] at hmem
      exact H.not_mem_empty _ hmem
  exact ⟨eq_qbe3Ret42Mod_of_isRet42Mod hwfMod hAll.1, hAll.2⟩

/-- **Concrete Inhabitant of `VEnvFaithfulQbe3` (Bounded `Sort 0..8`, `0` extra hypotheses!):** -/
theorem nv_envQbe3Witness_faithful_bounded8 :
    VEnvFaithfulQbe3.{10} (fun k => k ≤ 8) {} qbe3ConcreteSyntaxCodec
      budQbe3Witness8 envQbe3Witness where
  has_eq := nv_envQbe3Witness_has_eq
  has_bool := nv_envQbe3Witness_hasBool_bud8
  has_nat := nv_envQbe3Witness_hasNat_bud8
  singleton_uninhabited_of_not := by
    intro H M _ hM hCanEq mod fn b0 b1 b2 hwfMod hnot ⟨w, hw⟩
    have hnotAll : ¬ (isRet42Mod mod = true ∧ fn = "qbe3_ret42" ∧
        b0 = ByteArray.empty ∧ b1 = ByteArray.empty ∧ b2 = ByteArray.empty) := by
      rintro ⟨hm, rfl, rfl, rfl, rfl⟩
      have hmeq := eq_qbe3Ret42Mod_of_isRet42Mod hwfMod hm
      subst hmeq
      obtain ⟨hwp42, _⟩ := qbe3Ret42_qbe3WpSingleton
      exact hnot hwp42
    have hle := nv_envQbe3Witness_wf.2.2
    have hokF := budQbe3Witness8_ok_of_root rfl (by decide) budPrelude8_ok_false
    have hokT := budQbe3Witness8_ok_of_root rfl (by decide) budPrelude8_ok_true
    have hev := evalExpr_vQbe3Sing_false_of_not_ret42 hM nv_envQbe3Witness_hasBool_bud8 hCanEq
      (hle.1 _ _ envPrelude_has_false) hokF (hle.1 _ _ envPrelude_has_true) hokT
      budQbe3Witness8_okDefEq_modTag budQbe3Witness8_okDefEq_valTag
      budQbe3Witness8_okDefEq_sing mod fn b0 b1 b2 hnotAll
    rw [hev, SemHierarchy.propFalse, SemHierarchy.sDisc, H.car_mkSetoid] at hw
    exact H.not_mem_empty w hw
  evalQbe3Wp_defEq := by
    intro mod fn b0 b1 b2 hwp h' hty U v
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ :=
      ret42_of_vQbe3Sing_inhabited_b8 (Qbe3WpSingleton.toModuleWf hwp) hty
    obtain ⟨_, heq42⟩ := qbe3Ret42_qbe3WpSingleton
    have houtEq : evalQbe3Wp qbe3Ret42Mod "qbe3_ret42" ByteArray.empty ByteArray.empty
        ByteArray.empty hwp = qbe3Out42 := heq42
    rw [houtEq]
    have hcl := (wfStd3B_model_exists boundedHierarchy8 nv_envQbe3Witness_wfStd3B8).1
    have hokModC : budQbe3Witness8.okConst vNameQbe3ModTag [] :=
      Or.inr ⟨vName_last_ne (by decide), Or.inr ⟨vName_last_ne (by decide),
        Or.inr ⟨vName_last_ne (by decide), Or.inl ⟨rfl, rfl⟩⟩⟩⟩
    have hokValC : budQbe3Witness8.okConst vNameQbe3ValTag [] :=
      Or.inr ⟨vName_last_ne (by decide), Or.inr ⟨vName_last_ne (by decide), Or.inl ⟨rfl, rfl⟩⟩⟩
    have hokSingC : budQbe3Witness8.okConst vNameQbe3Sing [] :=
      Or.inr ⟨vName_last_ne (by decide), Or.inl ⟨rfl, rfl⟩⟩
    exact isDefEqB_vQbe3Eval_eq_out42 nv_envQbe3Witness_hasBool_bud8 (by omega) (by omega)
      budQbe3Witness8_okDefEq_eval hokModC hokValC hokSingC
      (budQbe3Witness8_ok_of_root rfl (by decide) budPrelude8_ok_false)
      (budQbe3Witness8_ok_of_root rfl (by decide) budPrelude8_ok_true)
      hcl _ _ _ _ _ h' hty U v

/-- **Concrete Inhabitant of `VEnvFaithfulQbe3` (Unbounded `∀ u`, parametric in `H`):** -/
theorem nv_envQbe3Witness_faithful_unbounded.{u} (H : OmegaInaccessible.{u}) :
    VEnvFaithfulQbe3.{u} (fun _ => True) {} qbe3ConcreteSyntaxCodec
      VBudget.top envQbe3Witness where
  has_eq := nv_envQbe3Witness_has_eq
  has_bool := envQbe3Witness_hasBool_top
  has_nat := envQbe3Witness_hasNat_top
  singleton_uninhabited_of_not := by
    intro H' M _ hM hCanEq mod fn b0 b1 b2 hwfMod hnot ⟨w, hw⟩
    have hnotAll : ¬ (isRet42Mod mod = true ∧ fn = "qbe3_ret42" ∧
        b0 = ByteArray.empty ∧ b1 = ByteArray.empty ∧ b2 = ByteArray.empty) := by
      rintro ⟨hm, rfl, rfl, rfl, rfl⟩
      have hmeq := eq_qbe3Ret42Mod_of_isRet42Mod hwfMod hm
      subst hmeq
      obtain ⟨hwp42, _⟩ := qbe3Ret42_qbe3WpSingleton
      exact hnot hwp42
    have hle := nv_envQbe3Witness_wf.2.2
    have hev := evalExpr_vQbe3Sing_false_of_not_ret42 hM envQbe3Witness_hasBool_top hCanEq
      (hle.1 _ _ envPrelude_has_false) trivial (hle.1 _ _ envPrelude_has_true) trivial
      trivial trivial trivial mod fn b0 b1 b2 hnotAll
    rw [hev, SemHierarchy.propFalse, SemHierarchy.sDisc, H'.car_mkSetoid] at hw
    exact H'.not_mem_empty w hw
  evalQbe3Wp_defEq := by
    intro mod fn b0 b1 b2 hwp h' hty U v
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ :=
      ret42_of_vQbe3Sing_inhabited_top H (Qbe3WpSingleton.toModuleWf hwp) hty
    obtain ⟨_, heq42⟩ := qbe3Ret42_qbe3WpSingleton
    have houtEq : evalQbe3Wp qbe3Ret42Mod "qbe3_ret42" ByteArray.empty ByteArray.empty
        ByteArray.empty hwp = qbe3Out42 := heq42
    rw [houtEq]
    have hcl := (wfStd3B_model_exists boundedHierarchy8 nv_envQbe3Witness_wfStd3B8).1
    exact isDefEqB_vQbe3Eval_eq_out42 envQbe3Witness_hasBool_top trivial trivial
      trivial trivial trivial trivial trivial trivial hcl _ _ _ _ _ h' hty U v

end

/-! ## 4. `#assert_std3` Axiom Hygiene Audit -/

#assert_std3 envQbe3Witness
#assert_std3 budQbe3Witness8
#assert_std3 nv_envQbe3Witness_wf
#assert_std3 nv_envQbe3Witness_wfStd3B8
#assert_std3 nv_envQbe3Witness_wfStd3StdHooks
#assert_std3 nv_envQbe3Witness_faithful_bounded8
#assert_std3 nv_envQbe3Witness_faithful_unbounded

end LeanQbe.T.Examples.LeanKernel.Accel.Qbe3WpKernelWitness
