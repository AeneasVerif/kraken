/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvSynInv
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Zero-Hypothesis 10-Decl `bs_kissat` `GEnvModel` & CR/Normalization Witness
(`SingleFile/UnivKissatGEnvWitness`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) **`0`-hypothesis** (`!ty.isForall`,
compile-time `#eval`-verified!) concrete witnesses for the full 10-declaration Kissat environment
`envKissat10` (`False`, `Nat`, `String`, `UInt64 := Nat`, `ByteArray`, `Eq.{u}`, `NativeBinWp`,
`evalNativeBinRc`, `bvSolveRc`, `kissat_unsat_ok`, `ocKissat10 ≠ False`, ZERO `→ False`!):

1. **`kissat10BudOk_param` & `kissat10BudOk_bounded8`**:
   - Proves `Kissat10BudOk InBound8` symbolically on `budKissat10Param` (zero big-nat unfolding on
     `kissatUnsatProgNat ≈ 2^1344`) and specializes it to `budKissat10`.
2. **`wit_kissat10_crNorm_zero_hyp`** (`0` hypotheses, `isForall = false`, `Sort 0..8`, `<= std3`):
   - `WFStd3CastB7 budKissat10 budKissat10 envKissat10 ocKissat10` + `<= std3` consistency,
   - `TrEnvCastB ... lkenvKissat10Mk` + `EnvFreshAligned lkenvKissat10Mk envKissat10`,
   - Complete glued `GEnvModel boundedHierarchy8 budKissat10 envKissat10 U (fun _ => 1)` at all `U`,
   - `DefEqsSynInvB` + `DefEqsLamInvCastB` (at BOTH `ocKissat10` and `False`),
   - `CastBTypeTo13Wf`, `PiDomTransferCastBWf`, `BetaOneSoundCastBWf`,
   - ALL 5 head laws (`pi_sort_disj`, `pi_ind_disj`, `sort_ind_disj`, `quot_inj`, `ind_inj`) across
     all 6 inductives (`False`, `Nat`, `String`, `ByteArray`, `Eq`, `NativeBinWp`) + `UInt64`,
   - `ctx_strengthen.1` + `StrengthenLcUninhWf` across all `lkExprNoLetProj` on `lkenvKissat10Mk`,
   - Concrete positive `HasTypeCastB` derivation of `kissat_unsat_ok` and `IsDefEqCastB` delta
     reduction of `evalNativeBinRc`.
3. **`wit_kissat10_regimeB_unbounded`** (Regime B on `envKissat10` over ANY
   `H : SemHierarchy (fun _ => True)` at `VBudget.top`, NO `Sort 8` ceiling!):
   - `CastBTypeTo13Wf`, `PiDomTransferCastBWf`, `BetaOneSoundCastBWf`, all 5 head laws,
     `DefEqsSynInvB`, `DefEqsLamInvCastB` (at `ocKissat10` and `False`), AND unbounded 13-rule
     `envKissat10.HasType` strengthening on `CtxWf13`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvWitness

open scoped LeanQbe.T.BvHom
open LeanQbe.T hiding VEnv
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase (lkExprLC)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpBase (lkExprNoLetProj)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormEnc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormGlue
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormCastBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStepCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveCrWf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitnessHelpers
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvTrEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModel
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvHead
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvSynInv

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivKissatGEnvWitness leaked arch imports: {arch.toList}"

public section

/-! ## 1. Symbolic Budget Contract (`kissat10BudOk_param` & `kissat10BudOk_bounded8`) -/

private theorem addInductBudget_okConst_not_mem {InBound : Nat → Prop} {bud : VBudget}
    {decl : VInductDecl} {okInd : List Nat → Prop} {c : VName} {us : List Nat}
    (h : c ∉ decl.allDeclaredNames) :
    (addInductBudget (InBound := InBound) bud decl okInd).okConst c us = bud.okConst c us := by
  have h1 : decl.indNames.contains c = false := by
    cases hc : decl.indNames.contains c with
    | false => rfl
    | true =>
      exact False.elim (h (List.mem_append_left _ (List.mem_append_left _ (List.elem_iff.mp hc))))
  have h2 : (decl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c = false := by
    cases hc : (decl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c with
    | false => rfl
    | true =>
      exact False.elim (h (List.mem_append_left _ (List.mem_append_right _ (List.elem_iff.mp hc))))
  have h3 : (decl.types.map fun it => it.name.mkRec).contains c = false := by
    cases hc : (decl.types.map fun it => it.name.mkRec).contains c with
    | false => rfl
    | true => exact False.elim (h (List.mem_append_right _ (List.elem_iff.mp hc)))
  dsimp only [addInductBudget]
  rw [h1, h2, h3]; rfl

private theorem addInductBudget_okDefEq_not_mem {InBound : Nat → Prop} {bud : VBudget}
    {decl : VInductDecl} {okInd : List Nat → Prop} {df : VDefEq} {us : List Nat}
    (h : df ∉ decl.allDefEqs) :
    (addInductBudget (InBound := InBound) bud decl okInd).okDefEq df us = bud.okDefEq df us := by
  have h1 : ¬ (df ∈ decl.iotaDefEqs ∨ df ∈ decl.kDefEq?.toList) := by
    rintro (hm | hm) <;> exact h (by simp [VInductDecl.allDefEqs, hm])
  have h2 : ¬ (df ∈ decl.structEtaDefEq?.toList ∨ df ∈ decl.projRedDefEqs ∨
      df ∈ decl.unitEqDefEq?.toList) := by
    rintro (hm | hm | hm) <;> exact h (by simp [VInductDecl.allDefEqs, hm])
  dsimp only [addInductBudget]
  simp only [h1, h2, ↓reduceIte]

private theorem not_mem_decl_root {nm : VName} {decl : VInductDecl} {r1 r2 : String}
    (h1 : vNameRoot nm = some r1.toUTF8.toList)
    (h2 : ∀ x ∈ decl.allDeclaredNames, vNameRoot x = some r2.toUTF8.toList)
    (hne : r1 ≠ r2) : nm ∉ decl.allDeclaredNames :=
  fun hm => vName_ne_of_root_w h1 (h2 nm hm) hne rfl

private theorem root_all_vNat : ∀ x ∈ vNatDecl.allDeclaredNames,
    vNameRoot x = some "Nat".toUTF8.toList := by
  intro x hx
  simp only [VInductDecl.allDeclaredNames, vNatDecl, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> rfl

private theorem root_all_vString : ∀ x ∈ vStringDeclKw.allDeclaredNames,
    vNameRoot x = some "String".toUTF8.toList := by
  intro x hx
  simp only [VInductDecl.allDeclaredNames, vStringDeclKw, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> rfl

private theorem root_all_vByteArray : ∀ x ∈ vByteArrayDeclKw.allDeclaredNames,
    vNameRoot x = some "ByteArray".toUTF8.toList := by
  intro x hx
  simp only [VInductDecl.allDeclaredNames, vByteArrayDeclKw, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> rfl

private theorem root_all_vEq : ∀ x ∈ vEqDecl.allDeclaredNames,
    vNameRoot x = some "Eq".toUTF8.toList := by
  intro x hx
  simp only [VInductDecl.allDeclaredNames, vEqDecl, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> rfl

private theorem root_all_vWp (symNat b0Nat b1Nat workCap : Nat) :
    ∀ x ∈ (vWpDeclParam symNat b0Nat b1Nat workCap).allDeclaredNames,
      vNameRoot x = some "NativeBinWp".toUTF8.toList := by
  intro x hx
  simp only [VInductDecl.allDeclaredNames, vWpDeclParam, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> rfl

private theorem vDefEq_dom_ne {d1 d2 : VDefEq} {A1 A2 B1 B2 : VExpr}
    (h1 : d1.lhs = .lam A1 B1) (h2 : d2.lhs = .lam A2 B2) (hne : A1 ≠ A2) : d1 ≠ d2 := by
  intro heq; subst heq; rw [h1] at h2; injection h2 with hA _; exact hne hA

private theorem vDefEq_lhs_ne {d1 d2 : VDefEq} (hne : d1.lhs ≠ d2.lhs) : d1 ≠ d2 :=
  fun heq => hne (congrArg VDefEq.lhs heq)

private theorem vDefEq_uvars_ne {d1 d2 : VDefEq} (hne : d1.uvars ≠ d2.uvars) : d1 ≠ d2 :=
  fun heq => hne (congrArg VDefEq.uvars heq)

private theorem vName_ne_const_forall {a b : VName} {u1 u2 : VLevel} (hne : a ≠ b) :
    VExpr.forallE (.const a []) (.sort u1) ≠ VExpr.forallE (.const b []) (.sort u2) := by
  intro h; injection h with h1 _; exact hne (VExpr.const.inj h1).1

private theorem vName_ne_const_wpMot {a : VName} (hne : a ≠ vNameString) :
    VExpr.forallE (.const a []) (.sort (.param 0)) ≠ wpMotTyK := by
  intro h; injection h with h1 _; exact hne (VExpr.const.inj h1).1

private theorem bud10_okConst_step7_to_10 {symNat b0Nat b1Nat workCap ret : Nat}
    {c : VName} {us : List Nat} {r : String}
    (hr : vNameRoot c = some r.toUTF8.toList)
    (hneWp : r ≠ "NativeBinWp") (hneEv : r ≠ "evalNativeBinRc")
    (hneBv : r ≠ "bvSolveRc") (hneThm : r ≠ "kissat_unsat_ok") :
    (budKissat10Param symNat b0Nat b1Nat workCap ret).okConst c us = budKissat6.okConst c us := by
  have h10 : c ≠ vNameKissatUnsatOk := vName_ne_of_root_w hr rfl hneThm
  have h9 : c ≠ vNameBvSolveRc := vName_ne_of_root_w hr rfl hneBv
  have h8 : c ≠ vNameEvalNativeBinRc := vName_ne_of_root_w hr rfl hneEv
  simp only [budKissat10Param, budKissat9Param, budKissat8Param, budKissat7Param,
    budAddConst, budAddDefn, h10, h9, h8, ↓reduceIte]
  exact addInductBudget_okConst_not_mem (not_mem_decl_root hr (root_all_vWp _ _ _ _) hneWp)

private theorem bud10_okDefEq_step7_to_10 {symNat b0Nat b1Nat workCap ret : Nat}
    {df : VDefEq} {us : List Nat}
    (hneBv : df ≠ vBvSolveDf symNat) (hneEv : df ≠ vEvalBinDf ret)
    (hneWpI : df ≠ wpIotaDfK symNat b0Nat b1Nat workCap)
    (hneWpK : df ≠ wpKDfK symNat b0Nat b1Nat workCap) :
    (budKissat10Param symNat b0Nat b1Nat workCap ret).okDefEq df us = budKissat6.okDefEq df us := by
  simp only [budKissat10Param, budKissat9Param, budKissat8Param, budKissat7Param,
    budAddConst, budAddDefn, hneBv, hneEv, ↓reduceIte]
  refine addInductBudget_okDefEq_not_mem ?_
  rw [vWpDeclParam_allDefEqs_eq]; simp [hneWpI, hneWpK]

private theorem vWpDeclParam_iota_k_eq (symNat b0Nat b1Nat workCap : Nat) :
    (vWpDeclParam symNat b0Nat b1Nat workCap).iotaDefEqs =
      [wpIotaDfK symNat b0Nat b1Nat workCap] ∧
    (vWpDeclParam symNat b0Nat b1Nat workCap).kDefEq? =
      some (wpKDfK symNat b0Nat b1Nat workCap) := by
  have hall := vWpDeclParam_allDefEqs_eq symNat b0Nat b1Nat workCap
  have hEta : (vWpDeclParam symNat b0Nat b1Nat workCap).structEtaDefEq? = none := by
    simp [VInductDecl.structEtaDefEq?, VInductDecl.isNonRecStruct, vWpDeclParam]
  have hPR : (vWpDeclParam symNat b0Nat b1Nat workCap).projRedDefEqs = [] := by
    simp [VInductDecl.projRedDefEqs, VInductDecl.isNonRecStruct, vWpDeclParam]
  have hU : (vWpDeclParam symNat b0Nat b1Nat workCap).unitEqDefEq? = none := by
    simp [VInductDecl.unitEqDefEq?, VInductDecl.isUnitStruct, vWpDeclParam]
  have hIotaLen : (vWpDeclParam symNat b0Nat b1Nat workCap).iotaDefEqs.length = 1 := rfl
  simp only [VInductDecl.allDefEqs, hEta, hPR, hU, Option.toList_none, List.append_nil] at hall
  cases hi : (vWpDeclParam symNat b0Nat b1Nat workCap).iotaDefEqs with
  | nil => rw [hi] at hIotaLen; cases hIotaLen
  | cons a r =>
    cases r with
    | cons _ _ => rw [hi] at hIotaLen; cases hIotaLen
    | nil =>
      rw [hi] at hall
      cases hk : (vWpDeclParam symNat b0Nat b1Nat workCap).kDefEq? with
      | none => rw [hk] at hall; simp at hall
      | some b =>
        rw [hk] at hall
        simp only [Option.toList_some, List.cons_append, List.nil_append,
          List.cons.injEq, and_true] at hall
        exact ⟨by rw [hall.1], by rw [hall.2]⟩

private theorem struct1_parts_of_all {decl : VInductDecl} {dI dE dP : VDefEq}
    (hall : decl.allDefEqs = [dI, dE, dP]) (hk : decl.kDefEq? = none)
    (hu : decl.unitEqDefEq? = none) (hiLen : decl.iotaDefEqs.length = 1)
    (hprLen : decl.projRedDefEqs.length = 1) :
    decl.iotaDefEqs = [dI] ∧ decl.kDefEq? = none ∧
    decl.structEtaDefEq? = some dE ∧ decl.projRedDefEqs = [dP] := by
  simp only [VInductDecl.allDefEqs, hk, hu, Option.toList_none, List.append_nil] at hall
  cases hi : decl.iotaDefEqs with
  | nil => rw [hi] at hiLen; cases hiLen
  | cons a ra =>
    cases ra with
    | cons _ _ => rw [hi] at hiLen; cases hiLen
    | nil =>
      cases he : decl.structEtaDefEq? with
      | none => rw [hi, he] at hall; have := congrArg List.length hall; simp [hprLen] at this
      | some b =>
        cases hp : decl.projRedDefEqs with
        | nil => rw [hp] at hprLen; cases hprLen
        | cons c rc =>
          cases rc with
          | cons _ _ => rw [hp] at hprLen; cases hprLen
          | nil =>
            rw [hi, he, hp] at hall
            simp only [Option.toList_some, List.cons_append, List.nil_append,
              List.cons.injEq, and_true] at hall
            exact ⟨by rw [hall.1], hk, by rw [hall.2.1], by rw [hall.2.2]⟩

private theorem vStringDeclKw_parts_eq :
    vStringDeclKw.iotaDefEqs = [struct1IotaDfK vNameString vNameStringMk] ∧
    vStringDeclKw.kDefEq? = none ∧
    vStringDeclKw.structEtaDefEq? = some (struct1EtaDfK vNameString vNameStringMk) ∧
    vStringDeclKw.projRedDefEqs = [struct1ProjRedDfK vNameString vNameStringMk] :=
  struct1_parts_of_all vStringDeclKw_allDefEqs_eq rfl
    (by simp [vStringDeclKw, VInductDecl.unitEqDefEq?, VInductDecl.isUnitStruct]) rfl
    (by
      have hne : vNameNat ≠ vNameString := VName.mkStr1_ne_of_ne (by decide)
      simp [vStringDeclKw, VInductDecl.projRedDefEqs, VInductDecl.isNonRecStruct,
        VInductDecl.isRec, VInductDecl.hasIndOcc, VInductDecl.indNames, VExpr.hasConst, hne])

private theorem vByteArrayDeclKw_parts_eq :
    vByteArrayDeclKw.iotaDefEqs = [struct1IotaDfK vNameByteArray vNameByteArrayMk] ∧
    vByteArrayDeclKw.kDefEq? = none ∧
    vByteArrayDeclKw.structEtaDefEq? = some (struct1EtaDfK vNameByteArray vNameByteArrayMk) ∧
    vByteArrayDeclKw.projRedDefEqs = [struct1ProjRedDfK vNameByteArray vNameByteArrayMk] :=
  struct1_parts_of_all vByteArrayDeclKw_allDefEqs_eq rfl
    (by simp [vByteArrayDeclKw, VInductDecl.unitEqDefEq?, VInductDecl.isUnitStruct]) rfl
    (by
      have hne : vNameNat ≠ VName.mkStr1 "ByteArray" := VName.mkStr1_ne_of_ne (by decide)
      simp [vByteArrayDeclKw, VInductDecl.projRedDefEqs, VInductDecl.isNonRecStruct,
        VInductDecl.isRec, VInductDecl.hasIndOcc, VInductDecl.indNames, VExpr.hasConst, hne])

private theorem bud10_okDefEq_lam_le5 {symNat b0Nat b1Nat workCap ret : Nat}
    {df : VDefEq} {A B : VExpr} {us : List Nat}
    (hl : df.lhs = .lam A B) (hWp : A ≠ wpMotTyK) (hu : df.uvars ≠ 2) :
    (budKissat10Param symNat b0Nat b1Nat workCap ret).okDefEq df us = budKissat5.okDefEq df us := by
  have h1 : df ≠ vBvSolveDf symNat := vDefEq_lhs_ne (by rw [hl]; intro h; cases h)
  have h2 : df ≠ vEvalBinDf ret := vDefEq_lhs_ne (by rw [hl]; intro h; cases h)
  have h3 : df ≠ wpIotaDfK symNat b0Nat b1Nat workCap := vDefEq_dom_ne hl rfl hWp
  have h4 : df ≠ wpKDfK symNat b0Nat b1Nat workCap := vDefEq_dom_ne hl rfl hWp
  rw [bud10_okDefEq_step7_to_10 h1 h2 h3 h4]
  refine addInductBudget_okDefEq_not_mem ?_
  rw [vEqDecl_allDefEqs_eq]; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨vDefEq_uvars_ne hu, vDefEq_uvars_ne hu⟩

private theorem bud5_okDefEq_lam_le3 {df : VDefEq} {A B : VExpr} {us : List Nat}
    (hl : df.lhs = .lam A B) (hBA : df ∉ vByteArrayDeclKw.allDefEqs) :
    budKissat5.okDefEq df us = budKissat3.okDefEq df us := by
  have hU : df ≠ vUInt64DfW := vDefEq_lhs_ne (by rw [hl]; intro h; cases h)
  rw [budKissat5, addInductBudget_okDefEq_not_mem hBA]
  simp only [budKissat4, budAddDefn, hU, ↓reduceIte]

/-- Symbolic proof of `Kissat10BudOk InBound8` on `budKissat10Param` (zero big-nat unfolding!). -/
theorem kissat10BudOk_param (symNat b0Nat b1Nat workCap ret : Nat) :
    Kissat10BudOk InBound8 (budKissat10Param symNat b0Nat b1Nat workCap ret)
      symNat b0Nat b1Nat workCap ret := by
  let b10 := budKissat10Param symNat b0Nat b1Nat workCap ret
  have h6 := budKissat6_ok_lookups
  have hStrParts := vStringDeclKw_parts_eq
  have hBAParts := vByteArrayDeclKw_parts_eq
  have hWpParts := vWpDeclParam_iota_k_eq symNat b0Nat b1Nat workCap
  have hNatIota : vNatDecl.iotaDefEqs = [natIotaZeroDfK, natIotaSuccDfK] := by
    have h := vNatDecl_allDefEqs_eq
    simpa [VInductDecl.allDefEqs, VInductDecl.kDefEq?, VInductDecl.structEtaDefEq?,
      VInductDecl.projRedDefEqs, VInductDecl.unitEqDefEq?, VInductDecl.isNonRecStruct,
      VInductDecl.isUnitStruct, vNatDecl] using h
  have hEqIota : vEqDecl.iotaDefEqs = [eqIotaDfK] := rfl
  have hEqK : vEqDecl.kDefEq? = some eqKDfK := rfl
  have hC6 : ∀ {c : VName} {us : List Nat} {r : String},
      vNameRoot c = some r.toUTF8.toList → r ≠ "NativeBinWp" → r ≠ "evalNativeBinRc" →
      r ≠ "bvSolveRc" → r ≠ "kissat_unsat_ok" → b10.okConst c us = budKissat6.okConst c us :=
    fun hr h1 h2 h3 h4 => bud10_okConst_step7_to_10 hr h1 h2 h3 h4
  have hStrC : ∀ {c : VName} {us : List Nat} {r : String},
      vNameRoot c = some r.toUTF8.toList → r ≠ "Eq" → r ≠ "ByteArray" → r ≠ "UInt64" →
      budKissat6.okConst c us = budKissat3.okConst c us := fun {c _ _} hr hE hB hU => by
    have hU' : c ≠ vNameUInt64W := vName_ne_of_root_w hr rfl hU
    rw [budKissat6, addInductBudget_okConst_not_mem (not_mem_decl_root hr root_all_vEq hE),
      budKissat5, addInductBudget_okConst_not_mem (not_mem_decl_root hr root_all_vByteArray hB)]
    simp only [budKissat4, budAddDefn, hU', ↓reduceIte]
  have hNatC : ∀ {c : VName} {us : List Nat} {r : String},
      vNameRoot c = some r.toUTF8.toList → r ≠ "Eq" → r ≠ "ByteArray" → r ≠ "UInt64" →
      r ≠ "String" → budKissat6.okConst c us = budKissat2.okConst c us := fun hr hE hB hU hS => by
    rw [hStrC hr hE hB hU]
    exact addInductBudget_okConst_not_mem (not_mem_decl_root hr root_all_vString hS)
  have hIB7to8 : ∀ k, InBound7 k → InBound8 (k + 1) := fun k hk => by
    simp only [InBound7, InBound8] at hk ⊢; omega
  have hStrRecEq : ∀ k, b10.okConst vNameString.mkRec [k] ↔ InBound7 k := fun k => by
    rw [hC6 rfl (by decide) (by decide) (by decide) (by decide),
      hStrC rfl (by decide) (by decide) (by decide)]
    have hne1 : vNameString.mkRec ≠ vNameString :=
      (VName.mkStr1_ne_mkStr2 "String" "String" "rec").symm
    have hne2 : vNameString.mkRec ≠ VName.mkStr2 "String" "mk" :=
      (VName.mkStr2_ne_of_snd_ne (by decide)).symm
    simp [budKissat3, addInductBudget, VInductDecl.indNames, vStringDeclKw, elimUnivOfRec,
      hne1, hne2]
  have hBARecEq : ∀ k, b10.okConst vNameByteArray.mkRec [k] ↔ InBound7 k := fun k => by
    rw [hC6 rfl (by decide) (by decide) (by decide) (by decide), budKissat6,
      addInductBudget_okConst_not_mem (not_mem_decl_root rfl root_all_vEq (by decide))]
    have hne1 : (VName.mkStr1 "ByteArray").mkRec ≠ VName.mkStr1 "ByteArray" :=
      (VName.mkStr1_ne_mkStr2 "ByteArray" "ByteArray" "rec").symm
    have hne2 : (VName.mkStr1 "ByteArray").mkRec ≠ VName.mkStr2 "ByteArray" "mk" :=
      (VName.mkStr2_ne_of_snd_ne (by decide)).symm
    simp [budKissat5, addInductBudget, VInductDecl.indNames, vByteArrayDeclKw, elimUnivOfRec,
      vNameByteArray, hne1, hne2]
  have hNatRecEq : ∀ k, b10.okConst vNameNat.mkRec [k] ↔ InBound7 k := fun k => by
    rw [hC6 rfl (by decide) (by decide) (by decide) (by decide),
      hNatC rfl (by decide) (by decide) (by decide) (by decide)]
    have hne1 : vNameNat.mkRec ≠ vNameNat := (VName.mkStr1_ne_mkStr2 "Nat" "Nat" "rec").symm
    have hne2 : vNameNat.mkRec ≠ vNameNatZero := (VName.mkStr2_ne_of_snd_ne (by decide)).symm
    have hne3 : vNameNat.mkRec ≠ vNameNatSucc := (VName.mkStr2_ne_of_snd_ne (by decide)).symm
    simp [budKissat2, addInductBudget, VInductDecl.indNames, vNatDecl, elimUnivOfRec,
      hne1, hne2, hne3]
  have hStrIotaEq : ∀ k, b10.okDefEq (struct1IotaDfK vNameString vNameStringMk) [k] ↔
      InBound7 k := fun k => by
    rw [bud10_okDefEq_lam_le5 rfl (by intro h; injection h with _ h2; cases h2) (by decide),
      bud5_okDefEq_lam_le3 rfl (by
        rw [vByteArrayDeclKw_allDefEqs_eq]; simp only [List.mem_cons, List.not_mem_nil, or_false,
          not_or]
        exact ⟨vDefEq_dom_ne rfl rfl (vName_ne_const_forall (VName.mkStr1_ne_of_ne (by decide))),
          vDefEq_uvars_ne (by decide), vDefEq_uvars_ne (by decide)⟩)]
    dsimp only [budKissat3, addInductBudget]; rw [hStrParts.1]
    simp [elimUnivOfRec, vStringDeclKw]
  have hBAIotaEq : ∀ k, b10.okDefEq (struct1IotaDfK vNameByteArray vNameByteArrayMk) [k] ↔
      InBound7 k := fun k => by
    rw [bud10_okDefEq_lam_le5 rfl (vName_ne_const_wpMot (VName.mkStr1_ne_of_ne (by decide)))
      (by decide)]
    dsimp only [budKissat5, addInductBudget]; rw [hBAParts.1]
    simp [elimUnivOfRec, vByteArrayDeclKw]
  have hNatIotaOk : ∀ {df : VDefEq} {B : VExpr} {k : Nat},
      df.lhs = .lam (.forallE (.const vNameNat []) (.sort (.param 0))) B → df.uvars = 1 →
      df ∈ [natIotaZeroDfK, natIotaSuccDfK] → (b10.okDefEq df [k] ↔ InBound7 k) := by
    intro df B k hl hu hmem
    rw [bud10_okDefEq_lam_le5 hl (vName_ne_const_wpMot (VName.mkStr1_ne_of_ne (by decide)))
      (by omega),
      bud5_okDefEq_lam_le3 hl (by
        rw [vByteArrayDeclKw_allDefEqs_eq]; simp only [List.mem_cons, List.not_mem_nil, or_false,
          not_or]
        exact ⟨vDefEq_dom_ne hl rfl (vName_ne_const_forall (VName.mkStr1_ne_of_ne (by decide))),
          vDefEq_uvars_ne (by change df.uvars ≠ 0; omega),
          vDefEq_uvars_ne (by change df.uvars ≠ 0; omega)⟩),
      budKissat3, addInductBudget_okDefEq_not_mem (by
        rw [vStringDeclKw_allDefEqs_eq]; simp only [List.mem_cons, List.not_mem_nil, or_false,
          not_or]
        exact ⟨vDefEq_dom_ne hl rfl (vName_ne_const_forall (VName.mkStr1_ne_of_ne (by decide))),
          vDefEq_uvars_ne (by change df.uvars ≠ 0; omega),
          vDefEq_uvars_ne (by change df.uvars ≠ 0; omega)⟩)]
    dsimp only [budKissat2, addInductBudget]; rw [hNatIota]
    simp [hmem, elimUnivOfRec, vNatDecl]
  have hEqCEq : ∀ k, b10.okConst vNameEq [k] ↔ k ≤ 5 := fun k => by
    rw [hC6 rfl (by decide) (by decide) (by decide) (by decide)]
    simp [budKissat6, addInductBudget, VInductDecl.indNames, vEqDecl, okLe5]
  have hEqReflEq : ∀ k, b10.okConst vNameEqRefl [k] ↔ k ≤ 5 := fun k => by
    rw [hC6 rfl (by decide) (by decide) (by decide) (by decide)]
    simp [budKissat6, addInductBudget, VInductDecl.indNames, vEqDecl, okLe5]
  have hEqRecEq : ∀ u k, b10.okConst vNameEq.mkRec [u, k] ↔ k ≤ 5 ∧ InBound7 u := fun u k => by
    rw [hC6 rfl (by decide) (by decide) (by decide) (by decide)]
    have hne1 : vNameEq.mkRec ≠ vNameEq := (VName.mkStr1_ne_mkStr2 "Eq" "Eq" "rec").symm
    have hne2 : vNameEq.mkRec ≠ vNameEqRefl := (VName.mkStr2_ne_of_snd_ne (by decide)).symm
    simp [budKissat6, addInductBudget, VInductDecl.indNames, vEqDecl, okLe5, elimUnivOfRec,
      usIndOfRec, hne1, hne2]
  have hEqIotaEq : ∀ u k, b10.okDefEq eqIotaDfK [u, k] ↔ k ≤ 5 ∧ InBound7 u := fun u k => by
    rw [bud10_okDefEq_step7_to_10 (vDefEq_uvars_ne (by change 2 ≠ 0; decide))
      (vDefEq_uvars_ne (by change 2 ≠ 0; decide)) (vDefEq_uvars_ne (by change 2 ≠ 1; decide))
      (vDefEq_uvars_ne (by change 2 ≠ 1; decide))]
    dsimp only [budKissat6, addInductBudget]; rw [hEqIota]
    simp [okLe5, elimUnivOfRec, usIndOfRec, vEqDecl]
  have hEqKEq : ∀ u k, b10.okDefEq eqKDfK [u, k] ↔ k ≤ 5 ∧ InBound7 u := fun u k => by
    rw [bud10_okDefEq_step7_to_10 (vDefEq_uvars_ne (by change 2 ≠ 0; decide))
      (vDefEq_uvars_ne (by change 2 ≠ 0; decide)) (vDefEq_uvars_ne (by change 2 ≠ 1; decide))
      (vDefEq_uvars_ne (by change 2 ≠ 1; decide))]
    dsimp only [budKissat6, addInductBudget]; rw [hEqIota, hEqK]
    simp [okLe5, elimUnivOfRec, usIndOfRec, vEqDecl]
  have hWpRecEq : ∀ k, b10.okConst vNameNativeBinWp.mkRec [k] ↔ InBound7 k := fun k => by
    have h10 : vNameNativeBinWp.mkRec ≠ vNameKissatUnsatOk := vName_ne_of_root_w rfl rfl (by decide)
    have h9 : vNameNativeBinWp.mkRec ≠ vNameBvSolveRc := vName_ne_of_root_w rfl rfl (by decide)
    have h8 : vNameNativeBinWp.mkRec ≠ vNameEvalNativeBinRc :=
      vName_ne_of_root_w rfl rfl (by decide)
    have hne1 : vNameNativeBinWp.mkRec ≠ vNameNativeBinWp :=
      (VName.mkStr1_ne_mkStr2 "NativeBinWp" "NativeBinWp" "rec").symm
    have hne2 : vNameNativeBinWp.mkRec ≠ vNameNativeBinWpCtor :=
      (VName.mkStr2_ne_of_snd_ne (by decide)).symm
    simp [b10, budKissat10Param, budKissat9Param, budKissat8Param, budKissat7Param, budAddConst,
      budAddDefn, addInductBudget, VInductDecl.indNames, vWpDeclParam, elimUnivOfRec,
      h10, h9, h8, hne1, hne2]
  have hWpIotaEq : ∀ k, b10.okDefEq (wpIotaDfK symNat b0Nat b1Nat workCap) [k] ↔
      InBound7 k := fun k => by
    have h9 : wpIotaDfK symNat b0Nat b1Nat workCap ≠ vBvSolveDf symNat :=
      vDefEq_uvars_ne (by change 1 ≠ 0; decide)
    have h8 : wpIotaDfK symNat b0Nat b1Nat workCap ≠ vEvalBinDf ret :=
      vDefEq_uvars_ne (by change 1 ≠ 0; decide)
    simp only [b10, budKissat10Param, budKissat9Param, budKissat8Param, budKissat7Param,
      budAddConst, budAddDefn, h9, h8, ↓reduceIte]
    dsimp only [addInductBudget]; rw [hWpParts.1]
    simp [elimUnivOfRec, vWpDeclParam]
  have hWpKEq : ∀ k, b10.okDefEq (wpKDfK symNat b0Nat b1Nat workCap) [k] ↔ InBound7 k := fun k => by
    have h9 : wpKDfK symNat b0Nat b1Nat workCap ≠ vBvSolveDf symNat :=
      vDefEq_uvars_ne (by change 1 ≠ 0; decide)
    have h8 : wpKDfK symNat b0Nat b1Nat workCap ≠ vEvalBinDf ret :=
      vDefEq_uvars_ne (by change 1 ≠ 0; decide)
    simp only [b10, budKissat10Param, budKissat9Param, budKissat8Param, budKissat7Param,
      budAddConst, budAddDefn, h9, h8, ↓reduceIte]
    dsimp only [addInductBudget]; rw [hWpParts.1, hWpParts.2]
    simp [elimUnivOfRec, vWpDeclParam]
  refine
    { hB2 := by simp [InBound8]
      hokF := by rw [hC6 rfl (by decide) (by decide) (by decide) (by decide)]; exact h6.1
      hokN := by rw [hC6 rfl (by decide) (by decide) (by decide) (by decide)]; exact h6.2.1
      hokZ := by rw [hC6 rfl (by decide) (by decide) (by decide) (by decide)]; exact h6.2.2.1
      hokS := by rw [hC6 rfl (by decide) (by decide) (by decide) (by decide)]; exact h6.2.2.2.1
      hokStr := by rw [hC6 rfl (by decide) (by decide) (by decide) (by decide)]; exact h6.2.2.2.2.1
      hokSmk := by
        rw [hC6 rfl (by decide) (by decide) (by decide) (by decide)]; exact h6.2.2.2.2.2.1
      hokStrR1 := (hStrRecEq 1).mpr (by simp [InBound7])
      hokStrEta := by
        rw [bud10_okDefEq_lam_le5 rfl (by intro h; cases h) (by decide),
          bud5_okDefEq_lam_le3 rfl (by
            rw [vByteArrayDeclKw_allDefEqs_eq]; simp only [List.mem_cons, List.not_mem_nil,
              or_false, not_or]
            have hne1 : VExpr.const vNameString [] ≠ .const vNameByteArray [] :=
              fun h => VName.mkStr1_ne_of_ne (by decide) (VExpr.const.inj h).1
            have hne2 : VExpr.const vNameString [] ≠ .const vNameNat [] :=
              fun h => VName.mkStr1_ne_of_ne (by decide) (VExpr.const.inj h).1
            exact ⟨vDefEq_uvars_ne (by decide), vDefEq_dom_ne rfl rfl hne1,
              vDefEq_dom_ne rfl rfl hne2⟩)]
        have hne : struct1EtaDfK vNameString vNameStringMk ≠
            struct1IotaDfK vNameString vNameStringMk := vDefEq_uvars_ne (by decide)
        dsimp only [budKissat3, addInductBudget]
        rw [hStrParts.1, hStrParts.2.1, hStrParts.2.2.1]
        simp [hne]
      hokStrPR := by
        rw [bud10_okDefEq_lam_le5 rfl (by intro h; cases h) (by decide),
          bud5_okDefEq_lam_le3 rfl (by
            rw [vByteArrayDeclKw_allDefEqs_eq]; simp only [List.mem_cons, List.not_mem_nil,
              or_false, not_or]
            have hne1 : VExpr.const vNameNat [] ≠ .const vNameByteArray [] :=
              fun h => VName.mkStr1_ne_of_ne (by decide) (VExpr.const.inj h).1
            exact ⟨vDefEq_uvars_ne (by decide), vDefEq_dom_ne rfl rfl hne1,
              vDefEq_lhs_ne (by
                intro h
                simp only [struct1ProjRedDfK, struct1Proj0, VExpr.lam.injEq, VExpr.app.injEq,
                  VExpr.const.injEq] at h
                exact VName.mkStr2_ne_of_fst_ne (by decide) h.2.1.1.1.1)⟩)]
        have hne : struct1ProjRedDfK vNameString vNameStringMk ≠
            struct1IotaDfK vNameString vNameStringMk := vDefEq_uvars_ne (by decide)
        dsimp only [budKissat3, addInductBudget]
        rw [hStrParts.1, hStrParts.2.1, hStrParts.2.2.1, hStrParts.2.2.2]
        simp [hne]
      hokU := by
        rw [hC6 rfl (by decide) (by decide) (by decide) (by decide)]; exact h6.2.2.2.2.2.2.1
      hokDU := by
        have h1 : vUInt64DfW ≠ vBvSolveDf symNat :=
          vDefEq_lhs_ne (fun h => VName.mkStr1_ne_of_ne (by decide) (VExpr.const.inj h).1)
        have h2 : vUInt64DfW ≠ vEvalBinDf ret :=
          vDefEq_lhs_ne (fun h => VName.mkStr1_ne_of_ne (by decide) (VExpr.const.inj h).1)
        rw [bud10_okDefEq_step7_to_10 h1 h2 (vDefEq_uvars_ne (by change 0 ≠ 1; decide))
          (vDefEq_uvars_ne (by change 0 ≠ 1; decide))]
        exact h6.2.2.2.2.2.2.2.2.2.2.2
      hokBA := by
        rw [hC6 rfl (by decide) (by decide) (by decide) (by decide)]; exact h6.2.2.2.2.2.2.2.1
      hokBAmk := by
        rw [hC6 rfl (by decide) (by decide) (by decide) (by decide)]; exact h6.2.2.2.2.2.2.2.2.1
      hokBAR1 := (hBARecEq 1).mpr (by simp [InBound7])
      hokBAEta := by
        rw [bud10_okDefEq_lam_le5 rfl (by intro h; cases h) (by decide)]
        have hne : struct1EtaDfK vNameByteArray vNameByteArrayMk ≠
            struct1IotaDfK vNameByteArray vNameByteArrayMk := vDefEq_uvars_ne (by decide)
        dsimp only [budKissat5, addInductBudget]
        rw [hBAParts.1, hBAParts.2.1, hBAParts.2.2.1]
        simp [hne]
      hokBAPR := by
        rw [bud10_okDefEq_lam_le5 rfl (by intro h; cases h) (by decide)]
        have hne : struct1ProjRedDfK vNameByteArray vNameByteArrayMk ≠
            struct1IotaDfK vNameByteArray vNameByteArrayMk := vDefEq_uvars_ne (by decide)
        dsimp only [budKissat5, addInductBudget]
        rw [hBAParts.1, hBAParts.2.1, hBAParts.2.2.1, hBAParts.2.2.2]
        simp [hne]
      hokEq1 := by
        rw [hC6 rfl (by decide) (by decide) (by decide) (by decide)]; exact h6.2.2.2.2.2.2.2.2.2.1
      hokWp := by
        have h10 : vNameNativeBinWp ≠ vNameKissatUnsatOk := vName_ne_of_root_w rfl rfl (by decide)
        have h9 : vNameNativeBinWp ≠ vNameBvSolveRc := vName_ne_of_root_w rfl rfl (by decide)
        have h8 : vNameNativeBinWp ≠ vNameEvalNativeBinRc := vName_ne_of_root_w rfl rfl (by decide)
        simp [budKissat10Param, budKissat9Param, budKissat8Param, budKissat7Param, budAddConst,
          budAddDefn, addInductBudget, VInductDecl.indNames, vWpDeclParam, h10, h9, h8]
      hokWpCtor := by
        have h10 : vNameNativeBinWpCtor ≠ vNameKissatUnsatOk :=
          vName_ne_of_root_w rfl rfl (by decide)
        have h9 : vNameNativeBinWpCtor ≠ vNameBvSolveRc := vName_ne_of_root_w rfl rfl (by decide)
        have h8 : vNameNativeBinWpCtor ≠ vNameEvalNativeBinRc :=
          vName_ne_of_root_w rfl rfl (by decide)
        simp [budKissat10Param, budKissat9Param, budKissat8Param, budKissat7Param, budAddConst,
          budAddDefn, addInductBudget, VInductDecl.indNames, vWpDeclParam, h10, h9, h8]
      hokEv := by
        have h10 : vNameEvalNativeBinRc ≠ vNameKissatUnsatOk :=
          vName_ne_of_root_w rfl rfl (by decide)
        have h9 : vNameEvalNativeBinRc ≠ vNameBvSolveRc := vName_ne_of_root_w rfl rfl (by decide)
        simp [budKissat10Param, budKissat9Param, budKissat8Param, budAddConst, budAddDefn, h10, h9]
      hokDEv := by
        have hne : vEvalBinDf ret ≠ vBvSolveDf symNat :=
          vDefEq_lhs_ne (fun h => VName.mkStr1_ne_of_ne (by decide) (VExpr.const.inj h).1)
        simp [budKissat10Param, budKissat9Param, budKissat8Param, budAddConst, budAddDefn, hne]
      hokBv := by
        have h10 : vNameBvSolveRc ≠ vNameKissatUnsatOk := vName_ne_of_root_w rfl rfl (by decide)
        simp [budKissat10Param, budKissat9Param, budAddConst, budAddDefn, h10]
      hokDBv := by simp [budKissat10Param, budKissat9Param, budAddConst, budAddDefn]
      hokThm := by simp [budKissat10Param, budAddConst]
      hFRec := fun k hk => by
        rw [hC6 rfl (by decide) (by decide) (by decide) (by decide),
          hNatC rfl (by decide) (by decide) (by decide) (by decide), budKissat2,
          addInductBudget_okConst_not_mem (not_mem_decl_root rfl root_all_vNat (by decide))] at hk
        have hne : vNameFalse.mkRec ≠ vNameFalse :=
          (VName.mkStr1_ne_mkStr2 "False" "False" "rec").symm
        simp [budKissat1, addInductBudget, VInductDecl.indNames, vFalseDecl, elimUnivOfRec,
          hne] at hk
        exact hIB7to8 k hk
      hNRec := fun k hk =>
        let h7 := (hNatRecEq k).mp hk
        ⟨hIB7to8 k h7, (hNatIotaOk rfl rfl (by simp)).mpr h7,
          (hNatIotaOk rfl rfl (by simp)).mpr h7⟩
      hNIotaZ := fun k hk =>
        let h7 := (hNatIotaOk (df := natIotaZeroDfK) rfl rfl (by simp)).mp hk
        ⟨hIB7to8 k h7, (hNatRecEq k).mpr h7, (hNatIotaOk rfl rfl (by simp)).mpr h7⟩
      hNIotaS := fun k hk =>
        let h7 := (hNatIotaOk (df := natIotaSuccDfK) rfl rfl (by simp)).mp hk
        ⟨hIB7to8 k h7, (hNatRecEq k).mpr h7, (hNatIotaOk rfl rfl (by simp)).mpr h7⟩
      hStrRec := fun k hk =>
        let h7 := (hStrRecEq k).mp hk; ⟨hIB7to8 k h7, (hStrIotaEq k).mpr h7⟩
      hStrIota := fun k hk =>
        let h7 := (hStrIotaEq k).mp hk; ⟨hIB7to8 k h7, (hStrRecEq k).mpr h7⟩
      hBARec := fun k hk =>
        let h7 := (hBARecEq k).mp hk; ⟨hIB7to8 k h7, (hBAIotaEq k).mpr h7⟩
      hBAIota := fun k hk =>
        let h7 := (hBAIotaEq k).mp hk; ⟨hIB7to8 k h7, (hBARecEq k).mpr h7⟩
      hEqC := fun k hk => by
        have hle := (hEqCEq k).mp hk; simp only [InBound8]; omega
      hEqReflC := fun k hk => by
        have hle := (hEqReflEq k).mp hk
        exact ⟨by simp only [InBound8]; omega, (hEqCEq k).mpr hle⟩
      hEqRecC := fun u k hk => by
        obtain ⟨hle, h7⟩ := (hEqRecEq u k).mp hk
        exact ⟨hIB7to8 u h7, by simp only [InBound8]; omega,
          (hEqCEq k).mpr hle, (hEqReflEq k).mpr hle, (hEqKEq u k).mpr ⟨hle, h7⟩⟩
      hEqIota := fun u k hk => by
        obtain ⟨hle, h7⟩ := (hEqIotaEq u k).mp hk
        exact ⟨hIB7to8 u h7, by simp only [InBound8]; omega,
          (hEqCEq k).mpr hle, (hEqReflEq k).mpr hle, (hEqRecEq u k).mpr ⟨hle, h7⟩⟩
      hEqK := fun u k hk => by
        obtain ⟨hle, h7⟩ := (hEqKEq u k).mp hk
        exact ⟨hIB7to8 u h7, by simp only [InBound8]; omega,
          (hEqCEq k).mpr hle, (hEqReflEq k).mpr hle, (hEqRecEq u k).mpr ⟨hle, h7⟩⟩
      hWpRecC := fun k hk =>
        let h7 := (hWpRecEq k).mp hk; ⟨hIB7to8 k h7, (hWpKEq k).mpr h7⟩
      hWpIota := fun k hk =>
        let h7 := (hWpIotaEq k).mp hk; ⟨hIB7to8 k h7, (hWpRecEq k).mpr h7⟩
      hWpK := fun k hk =>
        let h7 := (hWpKEq k).mp hk; ⟨hIB7to8 k h7, (hWpRecEq k).mpr h7⟩ }

/-- Concrete `Kissat10BudOk InBound8` specialization for `budKissat10` (`bs_kissat_cic`). -/
theorem kissat10BudOk_bounded8 :
    Kissat10BudOk InBound8 budKissat10 kissatSymNat kissatUnsatProgNat kissatFuelNat
      kissatWorkCap 20 :=
  kissat10BudOk_param kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20

/-! ## 2. Zero-Hypothesis Concrete Witness (`Sort 0..8`, `<= std3`, `isForall = false`) -/

/-- **Zero-Hypothesis Concrete 10-Decl `bs_kissat` CR & Normalization Witness (`Sort 0..8`):**
unconditionally proves (**0** hypotheses, `isForall = false` compile-time verified, `<= std3`,
ZERO `→ False`!) for the full 10-declaration Kissat environment `envKissat10` (`budKissat10`,
`lkenvKissat10Mk`, `ocKissat10 ≠ False`):
`WFStd3CastB7` & consistency, `TrEnvCastB` & `EnvFreshAligned`, glued `GEnvModel`,
`DefEqsSynInvB` & `DefEqsLamInvCastB`, `CastBTypeTo13Wf`, `PiDomTransferCastBWf`,
`BetaOneSoundCastBWf`, all 5 head laws across all 6 inductives + `UInt64`, `ctx_strengthen.1` &
`StrengthenLcUninhWf` on `lkenvKissat10Mk`, plus concrete `kissat_unsat_ok` & `evalNativeBinRc`
derivations. -/
theorem wit_kissat10_crNorm_zero_hyp :
    WFStd3CastB7 budKissat10 budKissat10 envKissat10 ocKissat10 ∧
    (¬ ∃ t, HasTypeCastB InBound8 budKissat10 envKissat10 ocKissat10 0 (fun _ => 0) [] t
      (.const stdFalseName [])) ∧
    (∃ budSub8 bud8, budKissat10.LE budSub8 ∧ budKissat10.LE bud8 ∧
      TrEnvCastB InBound8 budSub8 bud8 envKissat10 ocKissat10 lkenvKissat10Mk) ∧
    EnvFreshAligned lkenvKissat10Mk envKissat10 ∧
    (∀ U, ∃ M, GEnvModel boundedHierarchy8 budKissat10 envKissat10 U (fun _ => 1) M) ∧
    DefEqsSynInvB InBound8 budKissat10 envKissat10 ∧
    DefEqsLamInvCastB InBound8 budKissat10 envKissat10 ocKissat10 ∧
    DefEqsLamInvCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) ∧
    CastBTypeTo13Wf InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) (fun _ => 1) ∧
    PiDomTransferCastBWf InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) (fun _ => 1) ∧
    BetaOneSoundCastBWf InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) (fun _ => 1) ∧
    (∀ {U Γ e A B w},
      CtxWfCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) U (fun _ => 1) Γ →
      HasTypeCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) U (fun _ => 1) Γ
        e (.forallE A B) →
      HasTypeCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) U (fun _ => 1) Γ
        e (.sort w) → False) ∧
    (∀ {U Γ e A B I ls args},
      CtxWfCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) U (fun _ => 1) Γ →
      (∃ (decl : VInductDecl) (d : Nat) (hd : d < decl.types.length),
        (decl.types[d]'hd).name = I ∧
        envKissat10.constants I = some ⟨decl.uvars, decl.indTypeExpr (decl.types[d]'hd)⟩) →
      HasTypeCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) U (fun _ => 1) Γ
        e (.forallE A B) →
      HasTypeCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) U (fun _ => 1) Γ
        e (VExpr.apps (.const I ls) args) → False) ∧
    (∀ {U Γ u' I ls args},
      CtxWfCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) U (fun _ => 1) Γ →
      (∃ (decl : VInductDecl) (d : Nat) (hd : d < decl.types.length),
        (decl.types[d]'hd).name = I ∧
        envKissat10.constants I = some ⟨decl.uvars, decl.indTypeExpr (decl.types[d]'hd)⟩) →
      HasTypeCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) U (fun _ => 1) Γ
        (.sort u') (VExpr.apps (.const I ls) args) → False) ∧
    (∀ {U Γ u1 u2 α1 α2 r1 r2},
      QuotInitialized envKissat10 →
      u1.Equiv u2 ∧
      IsDefEqCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) U (fun _ => 1) Γ
        α1 α2 (.sort u1) ∧
      IsDefEqCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) U (fun _ => 1) Γ
        r1 r2 (.forallE α1 (.forallE (α1.liftN 1 0) (.sort .zero)))) ∧
    (∀ {U Γ x} {decl : VInductDecl} {d : Nat} {hd : d < decl.types.length}
        {us1 us2 ps1 ps2 idxs1 idxs2},
      let it := decl.types[d]'hd
      CtxWfCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) U (fun _ => 1) Γ →
      envKissat10.constants it.name = some ⟨decl.uvars, decl.indTypeExpr it⟩ →
      (hP1 : ps1.length = decl.numParams) → (hI1 : idxs1.length = it.indices.length) →
      (hP2 : ps2.length = decl.numParams) → (hI2 : idxs2.length = it.indices.length) →
      HasTypeCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) U (fun _ => 1) Γ
        x (VExpr.apps (.const it.name us1) (ps1 ++ idxs1)) →
      HasTypeCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) U (fun _ => 1) Γ
        x (VExpr.apps (.const it.name us2) (ps2 ++ idxs2)) →
      VLevel.ListEquiv us1 us2 ∧
      (∀ (i : Nat) (hi : i < ps1.length),
        ∃ T, IsDefEqCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) U (fun _ => 1)
          Γ (ps1[i]'hi) (ps2[i]'(by omega)) T) ∧
      (∀ (j : Nat) (hj : j < idxs1.length),
        ∃ T, IsDefEqCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) U (fun _ => 1)
          Γ (idxs1[j]'hj) (idxs2[j]'(by omega)) T)) ∧
    (∀ {U Γ A e0 T},
      CtxWfCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) U (fun _ => 1)
        (A :: Γ) →
      HasTypeCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) U (fun _ => 1)
        (A :: Γ) (e0.liftN 1 0) T →
      ∃ T0, HasTypeCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) U (fun _ => 1)
        Γ e0 T0) ∧
    (∀ {lps : List LkName} {Δ : VLCtx} {A : VExpr} {e : LkExpr} {e' T : VExpr},
      CtxWfCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) lps.length (fun _ => 1)
        (A :: Δ.toVCtx) →
      lkExprNoLetProj e → lkExprLC e →
      TrExprS envKissat10 lkenvKissat10Mk lps (Δ.pushLam none A) e e' →
      HasTypeCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) lps.length
        (fun _ => 1) (A :: Δ.toVCtx) e' T →
      ∃ e0' T0, TrExprS envKissat10 lkenvKissat10Mk lps Δ e e0' ∧
        HasTypeCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) lps.length
          (fun _ => 1) Δ.toVCtx e0' T0 ∧
        IsDefEqCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) lps.length
          (fun _ => 1) (A :: Δ.toVCtx) e' (e0'.liftN 1 0) T) ∧
    (HasTypeCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) 0 (fun _ => 1) []
      (.const vNameKissatUnsatOk [])
      (vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20) ∧
     IsDefEqCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False) 0 (fun _ => 1) []
      (.const vNameEvalNativeBinRc []) (vEvalBinVal 20) vEvalBinTy) := by
  let hH := boundedHierarchy8
  have hcl := envKissat10_closed
  have hB := kissat10BudOk_bounded8
  have hM : ∀ U, ∃ M, GEnvModel hH budKissat10 envKissat10 U (fun _ => 1) M := fun U =>
    ⟨_, gEnvModel_kissat10Param hH budKissat10 U (fun _ => 1) (fun _ _ => Nat.le_refl 1) hB⟩
  have hSyn := defEqsSynInvB_kissat10Param hH budKissat10 hB
  have hLamOc := defEqsLamInvCastB_kissat10Param hH budKissat10 (oc := ocKissat10) hB
  have hLamF := defEqsLamInvCastB_kissat10Param hH budKissat10 (oc := fun _ _ _ _ _ _ => False) hB
  obtain ⟨_, _, _, _, _, _, _, _, hdEv, _, _, hcThm⟩ :=
    envKissat10Param_lookups kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20 hB
  have hPosThm : HasTypeCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False)
      0 (fun _ => 1) [] (.const vNameKissatUnsatOk [])
      (vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20) := by
    have h0 : HasTypeCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False)
        0 (fun _ => 1) [] (.const vNameKissatUnsatOk [])
        ((vThmTy kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20).instL []) :=
      .constDF hcThm rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hB.hokThm
    simpa [HasTypeCastB, vThmTy, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL,
      VLevel.inst, vSymExpr_instL, vBAExpr_instL, trNatLit_instL] using h0
  have hPosEv : IsDefEqCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False)
      0 (fun _ => 1) [] (.const vNameEvalNativeBinRc []) (vEvalBinVal 20) vEvalBinTy := by
    have h0 : IsDefEqCastB InBound8 budKissat10 envKissat10 (fun _ _ _ _ _ _ => False)
        0 (fun _ => 1) [] ((vEvalBinDf 20).lhs.instL []) ((vEvalBinDf 20).rhs.instL [])
        ((vEvalBinDf 20).type.instL []) :=
      .extra (ls := []) hdEv rfl (fun _ h => nomatch h) hB.hokDEv
    simpa [vEvalBinDf, vEvalBinVal, vEvalBinTy, VExpr.apps, List.foldl_cons, List.foldl_nil,
      VExpr.instL, trNatLit_instL] using h0
  refine ⟨wfStd3CastB7_kissat10, wfStd3CastB7_kissat10_consistent, trEnvCastB_kissat10Mk,
    envFreshAligned_kissat10Mk, hM, hSyn, hLamOc, hLamF,
    castBTypeTo13Wf_of_gEnvModel hH hcl (fun _ => Nat.le_refl 1) hM hSyn,
    piDomTransferCastBWf_of_gEnvModel hH hcl (fun _ => Nat.le_refl 1) hM hSyn,
    betaOneSoundCastBWf_of_gEnvModel hH hcl (fun _ => Nat.le_refl 1) hM hSyn,
    fun {U _ _ _ _ _} hwf h1 h2 =>
      pi_sort_disj_castB_wf_of_gEnvModel hH hcl (fun _ _ => Nat.le_refl 1)
        (gEnvModel_kissat10Param hH budKissat10 U (fun _ => 1) (fun _ _ => Nat.le_refl 1) hB)
        hSyn hwf h1 h2,
    fun {U _ _ _ _ _ _ _} hwf hInd hPi hI =>
      pi_ind_disj_kissat10Param hH budKissat10 U (fun _ => 1) (fun _ _ => Nat.le_refl 1)
        hB hSyn hwf hInd hPi hI,
    fun {U _ _ _ _ _} hwf hInd hI =>
      sort_ind_disj_kissat10Param hH budKissat10 U (fun _ => 1) (fun _ _ => Nat.le_refl 1)
        hB hSyn hwf hInd hI,
    fun {U _ _ _ _ _ _ _} hQ => quot_inj_kissat10Param budKissat10 U (fun _ => 1) hQ,
    fun {U _ _ _ _ _ _ _ _ _ _ _} hwf hc hP1 hI1 hP2 hI2 hx1 hx2 =>
      ind_inj_kissat10Param hH budKissat10 U (fun _ => 1) (fun _ _ => Nat.le_refl 1)
        hB hSyn hwf hc hP1 hI1 hP2 hI2 hx1 hx2,
    fun {U _ _ _ _} hwf h =>
      ctx_strengthen_castB_wf_of_gEnvModel hH budKissat10 envKissat10 U (fun _ => 1)
        hcl (fun _ _ => Nat.le_refl 1)
        (gEnvModel_kissat10Param hH budKissat10 U (fun _ => 1) (fun _ _ => Nat.le_refl 1) hB)
        hSyn hwf h,
    fun hwf hnlp hlc htr hT =>
      strengthenLcUninhWf_noLetProj_of_gEnvModel hH budKissat10 envKissat10 (fun _ => 1)
        hcl (fun _ => Nat.le_refl 1) hM hSyn hwf hnlp hlc htr hT,
    ⟨hPosThm, hPosEv⟩⟩

/-! ## 3. Regime B Unbounded Witness (`envKissat10`, `VBudget.top`, NO `Sort 8` Ceiling!) -/

/-- **Regime B Unbounded 10-Decl `bs_kissat` CR & Normalization Witness:**
over ANY `H : SemHierarchy (fun _ => True)` at `VBudget.top` (NO `Sort 8` ceiling!), unconditionally
discharges `CastBTypeTo13Wf`, `PiDomTransferCastBWf`, `BetaOneSoundCastBWf`, all 5 head laws
(`pi_sort_disj`, `pi_ind_disj`, `sort_ind_disj`, `quot_inj`, `ind_inj`), `DefEqsSynInvB`,
`DefEqsLamInvCastB` (both `ocKissat10` and `False`), AND unbounded 13-rule `envKissat10.HasType`
strengthening on `CtxWf13` (`ctx_strengthen_env_hasType_unbounded_of_gEnvModel`)! -/
theorem wit_kissat10_regimeB_unbounded (H : SemHierarchy (fun _ => True)) :
    CastBTypeTo13Wf (fun _ => True) VBudget.top envKissat10
      (fun _ _ _ _ _ _ => False) (fun _ => 1) ∧
    PiDomTransferCastBWf (fun _ => True) VBudget.top envKissat10
      (fun _ _ _ _ _ _ => False) (fun _ => 1) ∧
    BetaOneSoundCastBWf (fun _ => True) VBudget.top envKissat10
      (fun _ _ _ _ _ _ => False) (fun _ => 1) ∧
    DefEqsSynInvB (fun _ => True) VBudget.top envKissat10 ∧
    DefEqsLamInvCastB (fun _ => True) VBudget.top envKissat10 ocKissat10 ∧
    DefEqsLamInvCastB (fun _ => True) VBudget.top envKissat10 (fun _ _ _ _ _ _ => False) ∧
    (∀ {U Γ e A B w},
      CtxWfCastB (fun _ => True) VBudget.top envKissat10 (fun _ _ _ _ _ _ => False) U (fun _ => 1)
        Γ →
      HasTypeCastB (fun _ => True) VBudget.top envKissat10 (fun _ _ _ _ _ _ => False) U (fun _ => 1)
        Γ e (.forallE A B) →
      HasTypeCastB (fun _ => True) VBudget.top envKissat10 (fun _ _ _ _ _ _ => False) U (fun _ => 1)
        Γ e (.sort w) → False) ∧
    (∀ {U Γ e A B I ls args},
      CtxWfCastB (fun _ => True) VBudget.top envKissat10 (fun _ _ _ _ _ _ => False) U (fun _ => 1)
        Γ →
      (∃ (decl : VInductDecl) (d : Nat) (hd : d < decl.types.length),
        (decl.types[d]'hd).name = I ∧
        envKissat10.constants I = some ⟨decl.uvars, decl.indTypeExpr (decl.types[d]'hd)⟩) →
      HasTypeCastB (fun _ => True) VBudget.top envKissat10 (fun _ _ _ _ _ _ => False) U (fun _ => 1)
        Γ e (.forallE A B) →
      HasTypeCastB (fun _ => True) VBudget.top envKissat10 (fun _ _ _ _ _ _ => False) U (fun _ => 1)
        Γ e (VExpr.apps (.const I ls) args) → False) ∧
    (∀ {U Γ u' I ls args},
      CtxWfCastB (fun _ => True) VBudget.top envKissat10 (fun _ _ _ _ _ _ => False) U (fun _ => 1)
        Γ →
      (∃ (decl : VInductDecl) (d : Nat) (hd : d < decl.types.length),
        (decl.types[d]'hd).name = I ∧
        envKissat10.constants I = some ⟨decl.uvars, decl.indTypeExpr (decl.types[d]'hd)⟩) →
      HasTypeCastB (fun _ => True) VBudget.top envKissat10 (fun _ _ _ _ _ _ => False) U (fun _ => 1)
        Γ (.sort u') (VExpr.apps (.const I ls) args) → False) ∧
    (∀ {U Γ x} {decl : VInductDecl} {d : Nat} {hd : d < decl.types.length}
        {us1 us2 ps1 ps2 idxs1 idxs2},
      let it := decl.types[d]'hd
      CtxWfCastB (fun _ => True) VBudget.top envKissat10 (fun _ _ _ _ _ _ => False) U (fun _ => 1)
        Γ →
      envKissat10.constants it.name = some ⟨decl.uvars, decl.indTypeExpr it⟩ →
      (hP1 : ps1.length = decl.numParams) → (hI1 : idxs1.length = it.indices.length) →
      (hP2 : ps2.length = decl.numParams) → (hI2 : idxs2.length = it.indices.length) →
      HasTypeCastB (fun _ => True) VBudget.top envKissat10 (fun _ _ _ _ _ _ => False) U (fun _ => 1)
        Γ x (VExpr.apps (.const it.name us1) (ps1 ++ idxs1)) →
      HasTypeCastB (fun _ => True) VBudget.top envKissat10 (fun _ _ _ _ _ _ => False) U (fun _ => 1)
        Γ x (VExpr.apps (.const it.name us2) (ps2 ++ idxs2)) →
      VLevel.ListEquiv us1 us2 ∧
      (∀ (i : Nat) (hi : i < ps1.length),
        ∃ T, IsDefEqCastB (fun _ => True) VBudget.top envKissat10 (fun _ _ _ _ _ _ => False) U
          (fun _ => 1) Γ (ps1[i]'hi) (ps2[i]'(by omega)) T) ∧
      (∀ (j : Nat) (hj : j < idxs1.length),
        ∃ T, IsDefEqCastB (fun _ => True) VBudget.top envKissat10 (fun _ _ _ _ _ _ => False) U
          (fun _ => 1) Γ (idxs1[j]'hj) (idxs2[j]'(by omega)) T)) ∧
    (∀ {U k n Γ Γ' e0 T0},
      CtxWf13 envKissat10 U Γ → CtxWf13 envKissat10 U Γ' →
      CtxLift k n Γ Γ' →
      envKissat10.HasType U Γ' (e0.liftN n k) (T0.liftN n k) →
      envKissat10.HasType U Γ e0 T0) := by
  have hcl := envKissat10_closed
  have hB := kissat10BudOk_regimeB kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap 20
  have hMU : ∀ U, GEnvModel H VBudget.top envKissat10 U (fun _ => 1)
      (gKissat10M H VBudget.top U (fun _ => 1) kissatSymNat kissatUnsatProgNat kissatFuelNat
        kissatWorkCap 20) := fun U =>
    gEnvModel_kissat10Param H VBudget.top U (fun _ => 1) (fun _ _ => Nat.le_refl 1) hB
  have hM : ∀ U, ∃ M, GEnvModel H VBudget.top envKissat10 U (fun _ => 1) M := fun U => ⟨_, hMU U⟩
  have hSyn := defEqsSynInvB_kissat10Param H VBudget.top hB
  have hLamOc := defEqsLamInvCastB_kissat10Param H VBudget.top (oc := ocKissat10) hB
  have hLamF := defEqsLamInvCastB_kissat10Param H VBudget.top (oc := fun _ _ _ _ _ _ => False) hB
  refine ⟨castBTypeTo13Wf_of_gEnvModel H hcl (fun _ => Nat.le_refl 1) hM hSyn,
    piDomTransferCastBWf_of_gEnvModel H hcl (fun _ => Nat.le_refl 1) hM hSyn,
    betaOneSoundCastBWf_of_gEnvModel H hcl (fun _ => Nat.le_refl 1) hM hSyn,
    hSyn, hLamOc, hLamF,
    fun {U _ _ _ _ _} hwf h1 h2 =>
      pi_sort_disj_castB_wf_of_gEnvModel H hcl (fun _ _ => Nat.le_refl 1) (hMU U) hSyn hwf h1 h2,
    fun {U _ _ _ _ _ _ _} hwf hInd hPi hI =>
      pi_ind_disj_kissat10Param H VBudget.top U (fun _ => 1) (fun _ _ => Nat.le_refl 1)
        hB hSyn hwf hInd hPi hI,
    fun {U _ _ _ _ _} hwf hInd hI =>
      sort_ind_disj_kissat10Param H VBudget.top U (fun _ => 1) (fun _ _ => Nat.le_refl 1)
        hB hSyn hwf hInd hI,
    fun {U _ _ _ _ _ _ _ _ _ _ _} hwf hc hP1 hI1 hP2 hI2 hx1 hx2 =>
      ind_inj_kissat10Param H VBudget.top U (fun _ => 1) (fun _ _ => Nat.le_refl 1)
        hB hSyn hwf hc hP1 hI1 hP2 hI2 hx1 hx2,
    fun {U _ _ _ _ _ _} hwf hwf' hl h =>
      ctx_strengthen_env_hasType_unbounded_of_gEnvModel H hcl (fun _ _ => Nat.le_refl 1)
        (hMU U) hSyn hwf hwf' hl h⟩

end

/-! ## Compile-Time Zero-Hypothesis (`isForall = false`) Verification Guard -/

#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let some ci := env.find? ``wit_kissat10_crNorm_zero_hyp
    | throwError "missing witness declaration wit_kissat10_crNorm_zero_hyp"
  if ci.type.isForall then
    throwError "wit_kissat10_crNorm_zero_hyp MUST have 0 hyps (`isForall = false`), got: {ci.type}"

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 kissat10BudOk_param
#assert_std3 kissat10BudOk_bounded8
#assert_std3 wit_kissat10_crNorm_zero_hyp
#assert_std3 wit_kissat10_regimeB_unbounded

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvWitness
