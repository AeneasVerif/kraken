/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecWitness
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E3 Full-Prelude Live CIC Reduction Witness (`SingleFile/UnivMetaWhnfRecWitnessPrelude`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, `#assert_std3` on 100% of public declarations) companion **0-hypothesis** witness on
full `Cert.envPrelude` (`Eq + Quot + Nat + Bool + Prod + PUnit + False + True + id + id_rfl`)
extended with **genuine recursive `Nat.add`** (defined via `Nat.rec`) at `Sort 0..8`:
- inhabits `WFStd3CastB (fun k => k ≤ 8) budPreludeNatAdd8 budPreludeNatAdd8 envPreludeNatAdd oc`,
- inhabits `NatOpsEnvSoundCastB (fun k => k ≤ 8) budPreludeNatAdd8 envPreludeNatAdd oc`
  (non-vacuously discharging `Nat.add` for ALL `a b : Nat`, contrasting with
  `obstruct_natOps_spoofed_natAdd` in `UnivMetaWhnfRecObs`!),
- fires live 0-hypothesis `IsDefEqCastB (fun k => k ≤ 8)` reductions for EVERY CIC reduction family:
  1. `∀ a b : Nat, Nat.add (trNatLit a) (trNatLit b) ≡ trNatLit (a + b) : Nat`,
  2. `Nat.rec` iota (`zero` & `succ`),
  3. `Eq.rec` iota & K-reduction,
  4. `Quot.lift` & `Quot.ind` (at `u = 0, w = 0`),
  5. `PUnit` unit-equality (at `u = 0`),
  6. `Prod` projections (`proj_0`, `proj_1`) AND `Prod` struct-η (at `[0, 0]`)!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecWitnessPrelude

open LeanQbe.T hiding VEnv
open LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCast
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecHelpers
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecObs
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecWitness

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMetaWhnfRecWitnessPrelude leaked arch imports: {arch.toList}"

public section

/-- Genuine recursive `Nat.add := fun a b => Nat.rec.{1} (fun _ => Nat) b (fun _ ih => succ ih) a`
(contrast with `vNatAddSpoofVal` in `UnivMetaWhnfRecObs`!). -/
@[expose] def vNatAddRecVal : VExpr :=
  .lam (.const vNameNat []) (.lam (.const vNameNat [])
    (VExpr.apps (.const vNameNat.mkRec [.succ .zero])
      [.lam (.const vNameNat []) (.const vNameNat []),
       .bvar 0,
       .lam (.const vNameNat []) (.lam (.const vNameNat [])
         (.app (.const vNameNatSucc []) (.bvar 0))),
       .bvar 1]))

/-- Closed `VDefEq` unfolding `Nat.add ≡ vNatAddRecVal : Nat → Nat → Nat`. -/
@[expose] def vNatAddRecDf : VDefEq :=
  ⟨0, .const vNameNatAdd [], vNatAddRecVal, vNatAddTy⟩

/-- Full `Cert.envPrelude` extended with genuine recursive `Nat.add`. -/
@[expose] def envPreludeNatAdd : Spec.VEnv :=
  (envPrelude.addConstRaw vNameNatAdd ⟨0, vNatAddTy⟩).addDefEq vNatAddRecDf

/-- Bounded `Sort 0..8` budget for `envPreludeNatAdd`. -/
@[expose] def budPreludeNatAdd8 : VBudget :=
  { okConst := fun c us => if c = vNameNatAdd then True else budPrelude8.okConst c us
  , okDefEq := fun df us => if df = vNatAddRecDf then True else budPrelude8.okDefEq df us }

private theorem stepIndBudDefEq_wp {bud : VBudget} {decl : VInductDecl} {okI : List Nat → Prop}
    {df : VDefEq} {us : List Nat} (hnm : df ∉ decl.allDefEqs) (hok : bud.okDefEq df us) :
    (addInductBudget (InBound := fun k => k ≤ 8) bud decl okI).okDefEq df us := by
  have h1 : ¬ (df ∈ decl.iotaDefEqs ∨ df ∈ decl.kDefEq?.toList) := fun h => hnm (by
    simp only [VInductDecl.allDefEqs, List.mem_append]
    rcases h with h | h
    · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h))))
  have h2 : ¬ (df ∈ decl.structEtaDefEq?.toList ∨ df ∈ decl.projRedDefEqs ∨
      df ∈ decl.unitEqDefEq?.toList) := fun h => hnm (by
    simp only [VInductDecl.allDefEqs, List.mem_append]
    rcases h with h | h | h
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h)
  dsimp only [addInductBudget]; rw [ite_eq_right h1, ite_eq_right h2]; exact hok

private theorem prelude_defeqs_wp :
    vEqDecl.iotaDefEqs =
      [vEqDecl.mkIotaDefEq 0 0 (vEqDecl.types[0]'(by decide))
        ((vEqDecl.types[0]'(by decide)).ctors[0]'(by decide))] ∧
    vNatDecl.iotaDefEqs =
      [vNatDecl.mkIotaDefEq 0 0 (vNatDecl.types[0]'(by decide))
        ((vNatDecl.types[0]'(by decide)).ctors[0]'(by decide)),
       vNatDecl.mkIotaDefEq 0 1 (vNatDecl.types[0]'(by decide))
        ((vNatDecl.types[0]'(by decide)).ctors[1]'(by decide))] ∧
    vBoolDecl.iotaDefEqs =
      [vBoolDecl.mkIotaDefEq 0 0 (vBoolDecl.types[0]'(by decide))
        ((vBoolDecl.types[0]'(by decide)).ctors[0]'(by decide)),
       vBoolDecl.mkIotaDefEq 0 1 (vBoolDecl.types[0]'(by decide))
        ((vBoolDecl.types[0]'(by decide)).ctors[1]'(by decide))] ∧
    vProdDecl.iotaDefEqs =
      [vProdDecl.mkIotaDefEq 0 0 (vProdDecl.types[0]'(by decide))
        ((vProdDecl.types[0]'(by decide)).ctors[0]'(by decide))] ∧
    vPUnitDecl.iotaDefEqs =
      [vPUnitDecl.mkIotaDefEq 0 0 (vPUnitDecl.types[0]'(by decide))
        ((vPUnitDecl.types[0]'(by decide)).ctors[0]'(by decide))] ∧
    vFalseDecl.allDefEqs = [] ∧
    vTrueDecl.iotaDefEqs =
      [vTrueDecl.mkIotaDefEq 0 0 (vTrueDecl.types[0]'(by decide))
        ((vTrueDecl.types[0]'(by decide)).ctors[0]'(by decide))] ∧
    vProdDecl.isNonRecStruct = true ∧
    vPUnitDecl.isNonRecStruct = true ∧
    vPUnitDecl.isUnitStruct = true ∧
    vTrueDecl.isNonRecStruct = true ∧
    vTrueDecl.isUnitStruct = true := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩
  simp [VInductDecl.isNonRecStruct, VInductDecl.isRec, VInductDecl.hasIndOcc,
    VExpr.hasConst, vProdDecl]

private theorem budNat8_to_budPrelude8_of_head_wp {df : VDefEq} {us : List Nat}
    (hN : budNat8.okDefEq df us) {c : VName} {ls : List VLevel}
    (hFn : VExpr.getAppFn (stripLamsWt df.lhs) = .const c ls)
    (hRt : vNameRoot c = some "Nat".toUTF8.toList ∨ vNameRoot c = some "Eq".toUTF8.toList ∨
      vNameRoot c = some "Quot".toUTF8.toList) :
    budPrelude8.okDefEq df us := by
  obtain ⟨_, _, hBoolI, hProdI, hPUnitI, hFalseAll, hTrueI, hProdNR, hPUNR, hPUU, hTrueNR,
    hTrueU⟩ := prelude_defeqs_wp
  have hNotEqC : ∀ (c' : VName) (r : String), r ≠ "Nat" → r ≠ "Eq" → r ≠ "Quot" →
      vNameRoot c' = some r.toUTF8.toList → c' ≠ c := fun c' r h1 h2 h3 hr heq => by
    subst heq; rcases hRt with h | h | h <;> rw [h] at hr <;> injection hr with hs
    · exact h1 (String.toUTF8_toList_inj hs.symm)
    · exact h2 (String.toUTF8_toList_inj hs.symm)
    · exact h3 (String.toUTF8_toList_inj hs.symm)
  have hNotIn : ∀ (decl : VInductDecl),
      (∀ d ∈ decl.allDefEqs, VExpr.getAppFn (stripLamsWt d.lhs) ≠ .const c ls) →
      df ∉ decl.allDefEqs := fun decl hne hm => hne df hm hFn
  have h1 : budBool8.okDefEq df us :=
    stepIndBudDefEq_wp (decl := vBoolDecl) (okI := fun _ => True) (hNotIn vBoolDecl fun d hd heq =>
      by
        have hA : vBoolDecl.allDefEqs = vBoolDecl.iotaDefEqs := by
          simp [VInductDecl.allDefEqs, VInductDecl.unitEqDefEq?, VInductDecl.isUnitStruct,
            VInductDecl.structEtaDefEq?, VInductDecl.isNonRecStruct, VInductDecl.kDefEq?,
            VInductDecl.projRedDefEqs, vBoolDecl]
        rw [hA, hBoolI] at hd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl <;> (
          change VExpr.const vNameBool.mkRec _ = VExpr.const c ls at heq
          injection heq with hc _
          exact hNotEqC vNameBool.mkRec "Bool" (by decide) (by decide) (by decide) rfl hc)) hN
  have h2 : budProd8.okDefEq df us :=
    stepIndBudDefEq_wp (decl := vProdDecl) (okI := okLe6) (hNotIn vProdDecl fun d hd heq => by
      unfold VInductDecl.allDefEqs at hd; rw [hProdI] at hd
      have hProdK : vProdDecl.kDefEq? = none := rfl
      have hProdU : vProdDecl.unitEqDefEq? = none := rfl
      rw [hProdK, hProdU] at hd
      simp only [List.mem_append, List.mem_singleton, Option.toList_none, List.not_mem_nil,
        or_false] at hd
      rcases hd with ((rfl | hEta) | hProj)
      · change VExpr.const vNameProd.mkRec _ = VExpr.const c ls at heq
        injection heq with hc _
        exact hNotEqC vNameProd.mkRec "Prod" (by decide) (by decide) (by decide) rfl hc
      · unfold VInductDecl.structEtaDefEq? at hEta; rw [hProdNR] at hEta
        simp only [vProdDecl, Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Option.toList_some, List.mem_singleton] at hEta
        subst hEta; change VExpr.bvar 0 = VExpr.const c ls at heq; cases heq
      · unfold VInductDecl.projRedDefEqs at hProj; rw [hProdNR] at hProj
        simp only [vProdDecl, Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, List.mem_map,
          List.mem_range] at hProj
        obtain ⟨i, hi, rfl⟩ := hProj
        have hhi : i = 0 ∨ i = 1 := by omega
        rcases hhi with rfl | rfl <;> (
          change VExpr.const vNameProd.mkRec _ = VExpr.const c ls at heq
          injection heq with hc _
          exact hNotEqC vNameProd.mkRec "Prod" (by decide) (by decide) (by decide) rfl hc)) h1
  have h3 : budPUnit8.okDefEq df us :=
    stepIndBudDefEq_wp (decl := vPUnitDecl) (okI := okLe6) (hNotIn vPUnitDecl fun d hd heq => by
      unfold VInductDecl.allDefEqs at hd; rw [hPUnitI] at hd
      have hK : vPUnitDecl.kDefEq? = none := rfl
      have hP : vPUnitDecl.projRedDefEqs = [] := rfl
      rw [hK, hP] at hd
      simp only [List.mem_append, List.mem_singleton, Option.toList_none, List.not_mem_nil,
        or_false] at hd
      rcases hd with (rfl | hEta) | hU
      · change VExpr.const vNamePUnit.mkRec _ = VExpr.const c ls at heq
        injection heq with hc _
        exact hNotEqC vNamePUnit.mkRec "PUnit" (by decide) (by decide) (by decide) rfl hc
      · unfold VInductDecl.structEtaDefEq? at hEta; rw [hPUNR] at hEta
        simp only [vPUnitDecl, Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Option.toList_some, List.mem_singleton] at hEta
        subst hEta; change VExpr.bvar 0 = VExpr.const c ls at heq; cases heq
      · unfold VInductDecl.unitEqDefEq? at hU; rw [hPUU] at hU
        simp only [vPUnitDecl, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.toList_some,
          List.mem_singleton] at hU
        subst hU; change VExpr.bvar 1 = VExpr.const c ls at heq; cases heq) h2
  have h4 : budFalse8.okDefEq df us :=
    stepIndBudDefEq_wp (decl := vFalseDecl) (okI := fun _ => True)
      (fun hm => by rw [hFalseAll] at hm; cases hm) h3
  have h5 : budTrue8.okDefEq df us :=
    stepIndBudDefEq_wp (decl := vTrueDecl) (okI := fun _ => True) (hNotIn vTrueDecl fun d hd heq =>
      by
        unfold VInductDecl.allDefEqs at hd; rw [hTrueI] at hd
        have hP : vTrueDecl.projRedDefEqs = [] := rfl
        rw [hP] at hd
        simp only [List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hd
        rcases hd with (((rfl | hK) | hE) | hU)
        · change VExpr.const vNameTrue.mkRec _ = VExpr.const c ls at heq
          injection heq with hc _
          exact hNotEqC vNameTrue.mkRec "True" (by decide) (by decide) (by decide) rfl hc
        · simp only [VInductDecl.kDefEq?, vTrueDecl, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Option.toList_some, List.mem_singleton] at hK
          subst hK; change VExpr.const vNameTrue.mkRec _ = VExpr.const c ls at heq
          injection heq with hc _
          exact hNotEqC vNameTrue.mkRec "True" (by decide) (by decide) (by decide) rfl hc
        · unfold VInductDecl.structEtaDefEq? at hE; rw [hTrueNR] at hE
          simp only [vTrueDecl, Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Option.toList_some, List.mem_singleton] at hE
          subst hE; change VExpr.bvar 0 = VExpr.const c ls at heq; cases heq
        · unfold VInductDecl.unitEqDefEq? at hU; rw [hTrueU] at hU
          simp only [vTrueDecl, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.toList_some,
            List.mem_singleton] at hU
          subst hU; change VExpr.bvar 1 = VExpr.const c ls at heq; cases heq) h4
  have hNeId : df ≠ ⟨1, .const vNameId (VLevel.params 1), vIdVal, vIdType⟩ := fun h => by
    rw [h] at hFn; simp [stripLamsWt, VExpr.getAppFn] at hFn
    exact hNotEqC vNameId "id" (by decide) (by decide) (by decide) rfl hFn.1
  simpa [budPrelude8, budId8, hNeId] using h5

private theorem budPrelude8_nat_consts_wp :
    budPrelude8.okConst vNameNat [] ∧
    budPrelude8.okConst vNameNatZero [] ∧
    budPrelude8.okConst vNameNatSucc [] ∧
    budPrelude8.okConst vNameNat.mkRec [1] ∧
    (∀ df ∈ vNatDecl.allDefEqs, budPrelude8.okDefEq df [1]) := by
  have hKeepC : ∀ c us, vNameRoot c = some "Nat".toUTF8.toList → budNat8.okConst c us →
      budPrelude8.okConst c us := fun c us hr h => by
    have hne : ∀ s, s ≠ "Nat" → c ≠ VName.mkStr1 s := fun s hs heq => by
      subst heq; injection hr with h1; exact hs (String.toUTF8_toList_inj h1)
    have hnotR : ∀ (decl : VInductDecl) (r : String), r ≠ "Nat" →
        (∀ nm ∈ decl.allDeclaredNames, vNameRoot nm = some r.toUTF8.toList) →
        c ∉ decl.allDeclaredNames := fun decl r hneR hd hm => by
      have h1 := hd c hm; rw [hr] at h1; injection h1 with hs
      exact hneR (String.toUTF8_toList_inj hs).symm
    have hKeepInd : ∀ {bud : VBudget} {decl : VInductDecl} {okI : List Nat → Prop},
        c ∉ decl.allDeclaredNames → bud.okConst c us →
        (addInductBudget (InBound := fun k => k ≤ 8) bud decl okI).okConst c us :=
      fun {bud decl okI} hnm hok => by
        have h1 : decl.indNames.contains c = false := by
          cases h : decl.indNames.contains c with
          | false => rfl
          | true =>
            exact False.elim
              (hnm (List.mem_append_left _ (List.mem_append_left _ (List.elem_iff.mp h))))
        have h2 : (decl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c =
            false := by
          cases h : (decl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c with
          | false => rfl
          | true =>
            exact False.elim
              (hnm (List.mem_append_left _ (List.mem_append_right _ (List.elem_iff.mp h))))
        have h3 : (decl.types.map fun it => it.name.mkRec).contains c = false := by
          cases h : (decl.types.map fun it => it.name.mkRec).contains c with
          | false => rfl
          | true => exact False.elim (hnm (List.mem_append_right _ (List.elem_iff.mp h)))
        dsimp only [addInductBudget]; rw [h1, h2, h3]; exact hok
    have hBoolR : ∀ nm ∈ vBoolDecl.allDeclaredNames, vNameRoot nm = some "Bool".toUTF8.toList := by
      intro nm hnm; simp only [VInductDecl.allDeclaredNames, vBoolDecl, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hnm
      rcases hnm with rfl | rfl | rfl | rfl <;> rfl
    have hProdR : ∀ nm ∈ vProdDecl.allDeclaredNames, vNameRoot nm = some "Prod".toUTF8.toList := by
      intro nm hnm; simp only [VInductDecl.allDeclaredNames, vProdDecl, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hnm
      rcases hnm with rfl | rfl | rfl <;> rfl
    have hPUnitR : ∀ nm ∈ vPUnitDecl.allDeclaredNames,
        vNameRoot nm = some "PUnit".toUTF8.toList := by
      intro nm hnm; simp only [VInductDecl.allDeclaredNames, vPUnitDecl, List.map_cons,
        List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hnm
      rcases hnm with rfl | rfl | rfl <;> rfl
    have hFalseR : ∀ nm ∈ vFalseDecl.allDeclaredNames,
        vNameRoot nm = some "False".toUTF8.toList := by
      intro nm hnm; simp only [VInductDecl.allDeclaredNames, vFalseDecl, List.map_cons,
        List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hnm
      rcases hnm with rfl | rfl <;> rfl
    have hTrueR : ∀ nm ∈ vTrueDecl.allDeclaredNames, vNameRoot nm = some "True".toUTF8.toList := by
      intro nm hnm; simp only [VInductDecl.allDeclaredNames, vTrueDecl, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hnm
      rcases hnm with rfl | rfl | rfl <;> rfl
    have h1 : budBool8.okConst c us :=
      hKeepInd (okI := fun _ => True) (hnotR vBoolDecl "Bool" (by decide) hBoolR) h
    have h2 : budProd8.okConst c us :=
      hKeepInd (okI := okLe6) (hnotR vProdDecl "Prod" (by decide) hProdR) h1
    have h3 : budPUnit8.okConst c us :=
      hKeepInd (okI := okLe6) (hnotR vPUnitDecl "PUnit" (by decide) hPUnitR) h2
    have h4 : budFalse8.okConst c us :=
      hKeepInd (okI := fun _ => True) (hnotR vFalseDecl "False" (by decide) hFalseR) h3
    have h5 : budTrue8.okConst c us :=
      hKeepInd (okI := fun _ => True) (hnotR vTrueDecl "True" (by decide) hTrueR) h4
    have hneId : c ≠ vNameId := hne "id" (by decide)
    have hneIdRfl : c ≠ vNameIdRfl := hne "id_rfl" (by decide)
    have h6 : budId8.okConst c us := by simp [budId8, hneId, h5]
    simp [budPrelude8, hneIdRfl, h6]
  have hKeepD : ∀ df, df ∈ vNatDecl.allDefEqs → budPrelude8.okDefEq df [1] := fun df hdf => by
    have hAllEq : vNatDecl.allDefEqs = vNatDecl.iotaDefEqs := by
      simp [VInductDecl.allDefEqs, VInductDecl.unitEqDefEq?, VInductDecl.isUnitStruct,
        VInductDecl.structEtaDefEq?, VInductDecl.isNonRecStruct, VInductDecl.kDefEq?,
        VInductDecl.projRedDefEqs, vNatDecl]
    rw [hAllEq] at hdf
    have hN : budNat8.okDefEq df [1] := by
      dsimp only [budNat8, addInductBudget]
      rw [ite_eq_left (Or.inl hdf)]; exact ⟨trivial, by decide⟩
    have hFn : VExpr.getAppFn (stripLamsWt df.lhs) = .const vNameNat.mkRec [.param 0] := by
      rw [prelude_defeqs_wp.2.1] at hdf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hdf
      rcases hdf with rfl | rfl <;> rfl
    exact budNat8_to_budPrelude8_of_head_wp hN hFn (Or.inl rfl)
  refine ⟨hKeepC vNameNat [] rfl
      (by simp [budNat8, addInductBudget, VInductDecl.indNames, vNatDecl]),
    hKeepC vNameNatZero [] rfl
      (by simp [budNat8, addInductBudget, VInductDecl.indNames, vNatDecl]),
    hKeepC vNameNatSucc [] rfl
      (by simp [budNat8, addInductBudget, VInductDecl.indNames, vNatDecl]),
    hKeepC vNameNat.mkRec [1] rfl ?_, hKeepD⟩
  dsimp only [budNat8, addInductBudget]
  have h1 : vNatDecl.indNames.contains vNameNat.mkRec = false := by
    have hne : vNameNat.mkRec ≠ vNameNat := VName.mkStr2_ne_mkStr1 "Nat" "rec" "Nat"
    simp [VInductDecl.indNames, vNatDecl, hne]
  have h2 : (vNatDecl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains
      vNameNat.mkRec = false := by
    have hne1 : vNameNat.mkRec ≠ vNameNatZero := VName.mkStr2_ne_of_snd_ne (by decide)
    have hne2 : vNameNat.mkRec ≠ vNameNatSucc := VName.mkStr2_ne_of_snd_ne (by decide)
    simp [vNatDecl, hne1, hne2]
  have h3 : (vNatDecl.types.map fun it => it.name.mkRec).contains vNameNat.mkRec = true := by
    simp [vNatDecl]
  rw [h1, h2, h3]; exact ⟨trivial, by decide⟩

private theorem envPrelude_le_wp :
    envEq.LE envPrelude ∧ envQuot.LE envPrelude ∧ envNat.LE envPrelude ∧
    envProd.LE envPrelude ∧ envPUnit.LE envPrelude := by
  have hIdRfl : envId.LE envPrelude := nv_id_rfl_addDecl.le
  have hTrue : envTrue.LE envPrelude := VEnv.le_trans nv_id_addDecl.le hIdRfl
  have hFalse : envFalse.LE envPrelude :=
    VEnv.le_trans (VInductDecl.le_addInduct vTrueDecl_wf) hTrue
  have hPUnit : envPUnit.LE envPrelude :=
    VEnv.le_trans (VInductDecl.le_addInduct vFalseDecl_wf) hFalse
  have hProd : envProd.LE envPrelude :=
    VEnv.le_trans (VInductDecl.le_addInduct vPUnitDecl_wf) hPUnit
  have hBool : envBool.LE envPrelude :=
    VEnv.le_trans (VInductDecl.le_addInduct vProdDecl_wf) hProd
  have hNat : envNat.LE envPrelude := VEnv.le_trans (VInductDecl.le_addInduct vBoolDecl_wf) hBool
  have hQuot : envQuot.LE envPrelude := VEnv.le_trans (VInductDecl.le_addInduct vNatDecl_wf) hNat
  have hEq : envEq.LE envPrelude := VEnv.le_trans (VEnv.le_addQuot nv_quot_precond) hQuot
  exact ⟨hEq, hQuot, hNat, hProd, hPUnit⟩

private theorem addInduct_const_none_root_wp {env : Spec.VEnv} {decl : VInductDecl} {k : VName}
    {sd : String} (h0 : env.constants k = none)
    (hk : vNameRoot k = some "Nat".toUTF8.toList)
    (hd : ∀ nm ∈ decl.allDeclaredNames, vNameRoot nm = some sd.toUTF8.toList)
    (hne : "Nat" ≠ sd) : (decl.addInduct env).constants k = none := by
  have hneOf : ∀ nm ∈ decl.allDeclaredNames, k ≠ nm := fun nm hnm heq => by
    subst heq; have h1 := hd k hnm; rw [hk] at h1; injection h1 with hs
    exact hne (String.toUTF8_toList_inj hs)
  exact addInduct_const_none_wt h0
    (fun it hit => hneOf _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨it, hit, rfl⟩))))
    (fun it hit c hc => hneOf _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨it, hit, List.mem_map.mpr ⟨c, hc, rfl⟩⟩))))
    (fun it hit => hneOf _ (List.mem_append_right _ (List.mem_map.mpr ⟨it, hit, rfl⟩)))

private theorem envPrelude_natOp_none_core_wp {s : String}
    (hs : s ≠ "zero" ∧ s ≠ "succ" ∧ s ≠ "rec") :
    envPrelude.constants (VName.mkStr2 "Nat" s) = none := by
  have hR : vNameRoot (VName.mkStr2 "Nat" s) = some "Nat".toUTF8.toList := rfl
  have hNat : envNat.constants (VName.mkStr2 "Nat" s) = none := envNat_natOp_none_wt hs
  have hBoolR : ∀ nm ∈ vBoolDecl.allDeclaredNames, vNameRoot nm = some "Bool".toUTF8.toList := by
    intro nm hnm; simp only [VInductDecl.allDeclaredNames, vBoolDecl, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hnm
    rcases hnm with rfl | rfl | rfl | rfl <;> rfl
  have hProdR : ∀ nm ∈ vProdDecl.allDeclaredNames, vNameRoot nm = some "Prod".toUTF8.toList := by
    intro nm hnm; simp only [VInductDecl.allDeclaredNames, vProdDecl, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hnm
    rcases hnm with rfl | rfl | rfl <;> rfl
  have hPUnitR : ∀ nm ∈ vPUnitDecl.allDeclaredNames,
      vNameRoot nm = some "PUnit".toUTF8.toList := by
    intro nm hnm; simp only [VInductDecl.allDeclaredNames, vPUnitDecl, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hnm
    rcases hnm with rfl | rfl | rfl <;> rfl
  have hFalseR : ∀ nm ∈ vFalseDecl.allDeclaredNames,
      vNameRoot nm = some "False".toUTF8.toList := by
    intro nm hnm; simp only [VInductDecl.allDeclaredNames, vFalseDecl, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hnm
    rcases hnm with rfl | rfl <;> rfl
  have hTrueR : ∀ nm ∈ vTrueDecl.allDeclaredNames, vNameRoot nm = some "True".toUTF8.toList := by
    intro nm hnm; simp only [VInductDecl.allDeclaredNames, vTrueDecl, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hnm
    rcases hnm with rfl | rfl | rfl <;> rfl
  have hTrue : envTrue.constants (VName.mkStr2 "Nat" s) = none :=
    addInduct_const_none_root_wp
      (addInduct_const_none_root_wp
        (addInduct_const_none_root_wp
          (addInduct_const_none_root_wp
            (addInduct_const_none_root_wp hNat hR hBoolR (by decide))
            hR hProdR (by decide))
          hR hPUnitR (by decide))
        hR hFalseR (by decide))
      hR hTrueR (by decide)
  have hneId : VName.mkStr2 "Nat" s ≠ vNameId := VName.mkStr2_ne_mkStr1 "Nat" s "id"
  have hneIdRfl : VName.mkStr2 "Nat" s ≠ vNameIdRfl := VName.mkStr2_ne_mkStr1 "Nat" s "id_rfl"
  simp [envPrelude, envId, VEnv.addDefEq, VEnv.addConstRaw, hneId, hneIdRfl, hTrue]

private theorem envPrelude_natAdd_fresh_wp : envPrelude.constants vNameNatAdd = none :=
  envPrelude_natOp_none_core_wp ⟨by decide, by decide, by decide⟩

private theorem envPreludeNatAdd_wf_wp :
    WFStd3B (fun k => k ≤ 8) budPreludeNatAdd8 envPreludeNatAdd := by
  obtain ⟨_, _, hNatLe, _, _⟩ := envPrelude_le_wp
  obtain ⟨_, _, _, _, _, _, _, hN0, _, hNS0, hNRec0⟩ := envNat_consts_lookup_wt
  obtain ⟨_, hNatRecT, _, _, _⟩ := vEq_nat_recTypes_wt
  have hN := hNatLe.1 _ _ hN0
  have hNS := hNatLe.1 _ _ hNS0
  have hNRec := hNatLe.1 _ _ hNRec0
  obtain ⟨hOkN, _, hOkS, hOkRec, _⟩ := budPrelude8_nat_consts_wp
  have hNT : ∀ Γ, HasTypeB (fun k => k ≤ 8) budPrelude8 envPrelude 0 (fun _ => 0) Γ
      (.const vNameNat []) (.sort (.succ .zero)) := fun Γ =>
    .constDF hN rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hOkN
  have hNST : ∀ Γ, HasTypeB (fun k => k ≤ 8) budPrelude8 envPrelude 0 (fun _ => 0) Γ
      (.const vNameNatSucc []) (.forallE (.const vNameNat []) (.const vNameNat [])) := fun Γ =>
    .constDF hNS rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hOkS
  have hRecT' : ∀ Γ, HasTypeB (fun k => k ≤ 8) budPrelude8 envPrelude 0 (fun _ => 0) Γ
      (.const vNameNat.mkRec [.succ .zero])
      (.forallE (.forallE (.const vNameNat []) (.sort (.succ .zero)))
        (.forallE (.app (.bvar 0) (.const vNameNatZero []))
          (.forallE (.forallE (.const vNameNat []) (.forallE (.app (.bvar 2) (.bvar 0))
              (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1)))))
            (.forallE (.const vNameNat []) (.app (.bvar 3) (.bvar 0)))))) := fun Γ => by
    have h : HasTypeB (fun k => k ≤ 8) budPrelude8 envPrelude 0 (fun _ => 0) Γ
        (.const vNameNat.mkRec [.succ .zero])
        ((vNatDecl.recTypeExpr 0 (vNatDecl.types[0]'(by decide))).instL [.succ .zero]) :=
      .constDF hNRec rfl rfl
        (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
        (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
        (VLevel.listEquiv_refl _) hOkRec
    rw [hNatRecT] at h; exact h
  have hValB : HasTypeB (fun k => k ≤ 8) budPrelude8 envPrelude 0 (fun _ => 0) []
      vNatAddRecVal vNatAddTy := by
    refine .lamDF (by decide) (hNT _) (.lamDF (by decide) (hNT _) ?_)
    let Γ2 : List VExpr := [.const vNameNat [], .const vNameNat []]
    let m : VExpr := .lam (.const vNameNat []) (.const vNameNat [])
    have hmT : HasTypeB (fun k => k ≤ 8) budPrelude8 envPrelude 0 (fun _ => 0) Γ2 m
        (.forallE (.const vNameNat []) (.sort (.succ .zero))) :=
      .lamDF (by decide) (hNT _) (hNT _)
    have hBetaM : ∀ Γ (x : VExpr),
        HasTypeB (fun k => k ≤ 8) budPrelude8 envPrelude 0 (fun _ => 0) Γ x (.const vNameNat []) →
        IsDefEqB (fun k => k ≤ 8) budPrelude8 envPrelude 0 (fun _ => 0) Γ
          (.app m x) (.const vNameNat []) (.sort (.succ .zero)) := fun Γ x hx =>
      .beta (by decide) (hNT _) (hNT _) hx
    have hZ0 : HasTypeB (fun k => k ≤ 8) budPrelude8 envPrelude 0 (fun _ => 0) Γ2
        (.const vNameNatZero []) (.const vNameNat []) :=
      .constDF (hNatLe.1 _ _ envNat_consts_lookup_wt.2.2.2.2.2.2.2.2.1) rfl rfl
        (fun _ h => nomatch h) (fun _ h => nomatch h) .nil budPrelude8_nat_consts_wp.2.1
    have hMn0 : HasTypeB (fun k => k ≤ 8) budPrelude8 envPrelude 0 (fun _ => 0) Γ2
        (.bvar 0) (.app m (.const vNameNatZero [])) :=
      .defeq (by decide) (.symm (hBetaM Γ2 _ hZ0)) (.bvar .zero)
    have hStepT : HasTypeB (fun k => k ≤ 8) budPrelude8 envPrelude 0 (fun _ => 0) Γ2
        (.lam (.const vNameNat []) (.lam (.const vNameNat [])
          (.app (.const vNameNatSucc []) (.bvar 0))))
        (.forallE (.const vNameNat []) (.forallE (.app m (.bvar 0))
          (.app m (.app (.const vNameNatSucc []) (.bvar 1))))) := by
      have hStepRaw : HasTypeB (fun k => k ≤ 8) budPrelude8 envPrelude 0 (fun _ => 0) Γ2
          (.lam (.const vNameNat []) (.lam (.const vNameNat [])
            (.app (.const vNameNatSucc []) (.bvar 0))))
          (.forallE (.const vNameNat []) (.forallE (.const vNameNat []) (.const vNameNat []))) :=
        .lamDF (by decide) (hNT _) (.lamDF (by decide) (hNT _) (.appDF (hNST _) (.bvar .zero)))
      have hPiEq : IsDefEqB (fun k => k ≤ 8) budPrelude8 envPrelude 0 (fun _ => 0) Γ2
          (.forallE (.const vNameNat []) (.forallE (.const vNameNat []) (.const vNameNat [])))
          (.forallE (.const vNameNat []) (.forallE (.app m (.bvar 0))
            (.app m (.app (.const vNameNatSucc []) (.bvar 1)))))
          (.sort (.imax (.succ .zero) (.imax (.succ .zero) (.succ .zero)))) :=
        .forallEDF (by decide) (by decide) (hNT _)
          (.forallEDF (by decide) (by decide) (.symm (hBetaM _ _ (.bvar .zero)))
            (.symm (hBetaM _ _ (.appDF (hNST _) (.bvar (.succ .zero))))))
      exact .defeq (by decide) hPiEq hStepRaw
    exact .defeq (by decide) (hBetaM Γ2 (.bvar 1) (.bvar (.succ .zero)))
      (.appDF (.appDF (.appDF (.appDF (hRecT' Γ2) hmT) hMn0) hStepT) (.bvar (.succ .zero)))
  have hHooks : RespectsStdHooks (.defn vNameNatAdd 0 vNatAddTy vNatAddRecVal) :=
    ⟨fun hm => by simp [declDeclaredNames] at hm
                  exact False.elim (VName.mkStr2_ne_mkStr1 "Nat" "add" "Eq" hm.symm),
     fun hm => by simp [declDeclaredNames] at hm
                  exact False.elim (VName.mkStr2_ne_mkStr1 "Nat" "add" "Iff" hm.symm),
     fun hm => by simp [declDeclaredNames] at hm
                  exact False.elim (VName.mkStr2_ne_mkStr1 "Nat" "add" "Nonempty" hm.symm),
     fun hm => by simp [declDeclaredNames] at hm
                  exact False.elim (VName.mkStr2_ne_mkStr1 "Nat" "add" "Quot" hm.symm),
     fun hm => by simp [declDeclaredNames] at hm
                  exact False.elim (VName.mkStr2_ne_of_fst_ne (by decide) hm.symm),
     fun hm => by simp [declDeclaredNames] at hm
                  exact False.elim (VName.mkStr2_ne_mkStr1 "Nat" "add" "False" hm.symm)⟩
  have hAddB : AddDeclB (fun k => k ≤ 8) budPrelude8 envPrelude
      (.defn vNameNatAdd 0 vNatAddTy vNatAddRecVal) budPreludeNatAdd8 envPreludeNatAdd :=
    .defn envPrelude_natAdd_fresh_wp hHooks (VExpr.wf_of_wfBool (by decide))
      (VExpr.wf_of_wfBool (by decide))
      (by simp [vNatAddTy, VExpr.hasConst, hN])
      (by simp [vNatAddRecVal, VExpr.hasConst, VExpr.apps, hN, hNS, hNRec])
      (fun c us hne h => by simpa [budPreludeNatAdd8, hne] using h)
      (fun df us hne h => by
        have hne' : df ≠ vNatAddRecDf := by simpa [vNatAddRecDf, VLevel.params] using hne
        simpa [budPreludeNatAdd8, hne'] using h)
      (fun us hlen _ => by
        have hnil := List.eq_nil_of_length_eq_zero hlen; subst hnil; simpa using hValB)
  exact .decl nv_prelude_wfStd3B8 hAddB

private theorem envPreludeNatAdd_natOp_none_wp {s : String}
    (hs : s ≠ "zero" ∧ s ≠ "succ" ∧ s ≠ "rec" ∧ s ≠ "add") :
    envPreludeNatAdd.constants (VName.mkStr2 "Nat" s) = none := by
  have hPre := envPrelude_natOp_none_core_wp ⟨hs.1, hs.2.1, hs.2.2.1⟩
  have hneAdd : VName.mkStr2 "Nat" s ≠ vNameNatAdd := VName.mkStr2_ne_of_snd_ne hs.2.2.2
  simp [envPreludeNatAdd, VEnv.addDefEq, VEnv.addConstRaw, hneAdd, hPre]

private theorem envPreludeNatAdd_add_sound_wp {oc}
    (hwfC : WFStd3CastB (fun k => k ≤ 8) budPreludeNatAdd8 budPreludeNatAdd8 envPreludeNatAdd oc)
    (a b : Nat) :
    IsDefEqCastB (fun k => k ≤ 8) budPreludeNatAdd8 envPreludeNatAdd oc 0 (fun _ => 0) []
      (.app (.app (.const vNameNatAdd []) (trNatLit a)) (trNatLit b))
      (trNatLit (a + b)) (.const vNameNat []) := by
  have hcl := hwfC.closed
  have hcur := @hwfC.curIdx_lt
  have hPreLe : envPrelude.LE envPreludeNatAdd :=
    ⟨(VEnv.le_addConstRaw envPrelude_natAdd_fresh_wp).1, fun _ h => Or.inl h⟩
  have hNLe := VEnv.le_trans envPrelude_le_wp.2.2.1 hPreLe
  have hBudC : ∀ c us, budPrelude8.okConst c us → budPreludeNatAdd8.okConst c us := fun c us h => by
    by_cases hc : c = vNameNatAdd
    · subst hc; simp [budPreludeNatAdd8]
    · simp [budPreludeNatAdd8, hc, h]
  have hBudD : ∀ df us, budPrelude8.okDefEq df us → budPreludeNatAdd8.okDefEq df us :=
    fun df us h => by
    by_cases hd : df = vNatAddRecDf
    · subst hd; simp [budPreludeNatAdd8]
    · simp [budPreludeNatAdd8, hd, h]
  obtain ⟨hOkN, hOkZ, hOkS, hOkRec, hOkNatD⟩ := budPrelude8_nat_consts_wp
  obtain ⟨_, _, _, _, _, _, _, hN0, hNZ0, hNS0, hNRec0⟩ := envNat_consts_lookup_wt
  obtain ⟨_, hNatRecT, _, _, _⟩ := vEq_nat_recTypes_wt
  have hNT : ∀ Γ, HasTypeCastB (fun k => k ≤ 8) budPreludeNatAdd8 envPreludeNatAdd oc 0
      (fun _ => 0) Γ (.const vNameNat []) (.sort (.succ .zero)) := fun Γ =>
    .constDF (hNLe.1 _ _ hN0) rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
      (hBudC _ _ hOkN)
  have hZT : ∀ Γ, HasTypeCastB (fun k => k ≤ 8) budPreludeNatAdd8 envPreludeNatAdd oc 0
      (fun _ => 0) Γ (trNatLit 0) (.const vNameNat []) := fun Γ =>
    .constDF (hNLe.1 _ _ hNZ0) rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
      (hBudC _ _ hOkZ)
  have hST : ∀ Γ, HasTypeCastB (fun k => k ≤ 8) budPreludeNatAdd8 envPreludeNatAdd oc 0
      (fun _ => 0) Γ (.const vNameNatSucc [])
      (.forallE (.const vNameNat []) (.const vNameNat [])) := fun Γ =>
    .constDF (hNLe.1 _ _ hNS0) rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
      (hBudC _ _ hOkS)
  have hLitT : ∀ Γ (n : Nat), HasTypeCastB (fun k => k ≤ 8) budPreludeNatAdd8 envPreludeNatAdd oc 0
      (fun _ => 0) Γ (trNatLit n) (.const vNameNat []) := fun Γ n => by
    induction n with
    | zero => exact hZT Γ
    | succ k ih => exact .appDF (hST Γ) ih
  have hRec1 : ∀ Γ, HasTypeCastB (fun k => k ≤ 8) budPreludeNatAdd8 envPreludeNatAdd oc 0
      (fun _ => 0) Γ (.const vNameNat.mkRec [.succ .zero])
      (.forallE (.forallE (.const vNameNat []) (.sort (.succ .zero)))
        (.forallE (.app (.bvar 0) (.const vNameNatZero []))
          (.forallE (.forallE (.const vNameNat []) (.forallE (.app (.bvar 2) (.bvar 0))
              (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1)))))
            (.forallE (.const vNameNat []) (.app (.bvar 3) (.bvar 0)))))) := fun Γ => by
    have h : HasTypeCastB (fun k => k ≤ 8) budPreludeNatAdd8 envPreludeNatAdd oc 0 (fun _ => 0) Γ
        (.const vNameNat.mkRec [.succ .zero])
        ((vNatDecl.recTypeExpr 0 (vNatDecl.types[0]'(by decide))).instL [.succ .zero]) :=
      .constDF (hNLe.1 _ _ hNRec0) rfl rfl
        (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
        (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
        (VLevel.listEquiv_refl _) (hBudC _ _ hOkRec)
    rw [hNatRecT] at h; exact h
  let m : VExpr := .lam (.const vNameNat []) (.const vNameNat [])
  let s : VExpr := .lam (.const vNameNat []) (.lam (.const vNameNat [])
    (.app (.const vNameNatSucc []) (.bvar 0)))
  have hBetaM : ∀ Γ (x : VExpr),
      HasTypeCastB (fun k => k ≤ 8) budPreludeNatAdd8 envPreludeNatAdd oc 0 (fun _ => 0) Γ
        x (.const vNameNat []) →
      IsDefEqCastB (fun k => k ≤ 8) budPreludeNatAdd8 envPreludeNatAdd oc 0 (fun _ => 0) Γ
        (.app m x) (.const vNameNat []) (.sort (.succ .zero)) := fun Γ x hx =>
    .beta (by decide) (hNT _) (hNT _) hx
  have hmT : ∀ Γ, HasTypeCastB (fun k => k ≤ 8) budPreludeNatAdd8 envPreludeNatAdd oc 0
      (fun _ => 0) Γ m (.forallE (.const vNameNat []) (.sort (.succ .zero))) := fun Γ =>
    .lamDF (by decide) (hNT _) (hNT _)
  have hStepT : ∀ Γ, HasTypeCastB (fun k => k ≤ 8) budPreludeNatAdd8 envPreludeNatAdd oc 0
      (fun _ => 0) Γ s
      (.forallE (.const vNameNat []) (.forallE (.app m (.bvar 0))
        (.app m (.app (.const vNameNatSucc []) (.bvar 1))))) := fun Γ => by
    have hRaw : HasTypeCastB (fun k => k ≤ 8) budPreludeNatAdd8 envPreludeNatAdd oc 0
        (fun _ => 0) Γ s
        (.forallE (.const vNameNat []) (.forallE (.const vNameNat []) (.const vNameNat []))) :=
      .lamDF (by decide) (hNT _) (.lamDF (by decide) (hNT _) (.appDF (hST _) (.bvar .zero)))
    have hPiEq : IsDefEqCastB (fun k => k ≤ 8) budPreludeNatAdd8 envPreludeNatAdd oc 0
        (fun _ => 0) Γ
        (.forallE (.const vNameNat []) (.forallE (.const vNameNat []) (.const vNameNat [])))
        (.forallE (.const vNameNat []) (.forallE (.app m (.bvar 0))
          (.app m (.app (.const vNameNatSucc []) (.bvar 1)))))
        (.sort (.imax (.succ .zero) (.imax (.succ .zero) (.succ .zero)))) :=
      .forallEDF (by decide) (by decide) (hNT _)
        (.forallEDF (by decide) (by decide) (.symm (hBetaM _ _ (.bvar .zero)))
          (.symm (hBetaM _ _ (.appDF (hST _) (.bvar (.succ .zero))))))
    exact .defeq (by decide) hPiEq hRaw
  have hMn0 : HasTypeCastB (fun k => k ≤ 8) budPreludeNatAdd8 envPreludeNatAdd oc 0
      (fun _ => 0) [] (trNatLit b) (.app m (.const vNameNatZero [])) :=
    .defeq (by decide) (.symm (hBetaM [] _ (hZT []))) (hLitT [] b)
  have hInstLit : ∀ (n : Nat) (e : VExpr) (j : Nat), (trNatLit n).inst e j = trNatLit n :=
    fun n e j => by
      induction n generalizing j with
      | zero => rfl
      | succ p ihp => simp [trNatLit, vNatSucc, VExpr.inst, ihp]
  have hLiftLit : ∀ (n k j : Nat), (trNatLit n).liftN k j = trNatLit n := fun n k j => by
    induction n generalizing j with
    | zero => rfl
    | succ p ihp => simp [trNatLit, vNatSucc, VExpr.liftN, ihp]
  have hUnfold : IsDefEqCastB (fun k => k ≤ 8) budPreludeNatAdd8 envPreludeNatAdd oc 0
      (fun _ => 0) [] (.app (.app (.const vNameNatAdd []) (trNatLit a)) (trNatLit b))
      (VExpr.apps (.const vNameNat.mkRec [.succ .zero]) [m, trNatLit b, s, trNatLit a])
      (.const vNameNat []) := by
    have hEx : IsDefEqCastB (fun k => k ≤ 8) budPreludeNatAdd8 envPreludeNatAdd oc 0
        (fun _ => 0) [] (.const vNameNatAdd []) vNatAddRecVal vNatAddTy :=
      .extra (df := vNatAddRecDf) (ls := []) (Or.inr rfl) rfl
        (fun _ h => nomatch h) (by simp [budPreludeNatAdd8])
    have hApp := IsDefEqCastB.appDF (.appDF hEx (hLitT [] a)) (hLitT [] b)
    have hBodyB : HasTypeCastB (fun k => k ≤ 8) budPreludeNatAdd8 envPreludeNatAdd oc 0
        (fun _ => 0) [.const vNameNat [], .const vNameNat []]
        (VExpr.apps (.const vNameNat.mkRec [.succ .zero]) [m, .bvar 0, s, .bvar 1])
        (.const vNameNat []) := by
      have hMn0' : HasTypeCastB (fun k => k ≤ 8) budPreludeNatAdd8 envPreludeNatAdd oc 0
          (fun _ => 0) [.const vNameNat [], .const vNameNat []]
          (.bvar 0) (.app m (.const vNameNatZero [])) :=
        .defeq (by decide) (.symm (hBetaM _ _ (hZT _))) (.bvar .zero)
      exact .defeq (by decide) (hBetaM _ _ (.bvar (.succ .zero)))
        (.appDF (.appDF (.appDF (.appDF (hRec1 _) (hmT _)) hMn0')
          (hStepT _)) (.bvar (.succ .zero)))
    have hB1 : IsDefEqCastB (fun k => k ≤ 8) budPreludeNatAdd8 envPreludeNatAdd oc 0
        (fun _ => 0) [] (.app vNatAddRecVal (trNatLit a))
        (.lam (.const vNameNat []) (VExpr.apps (.const vNameNat.mkRec [.succ .zero])
          [m, .bvar 0, s, trNatLit a]))
        (.forallE (.const vNameNat []) (.const vNameNat [])) := by
      have h := IsDefEqCastB.beta (by decide) (hNT []) (.lamDF (by decide) (hNT _) hBodyB)
        (hLitT [] a)
      simpa [vNatAddRecVal, VExpr.apps, VExpr.inst, VExpr.liftN, m, s, hLiftLit] using h
    have hB2 : IsDefEqCastB (fun k => k ≤ 8) budPreludeNatAdd8 envPreludeNatAdd oc 0
        (fun _ => 0) [] (.app (.lam (.const vNameNat [])
          (VExpr.apps (.const vNameNat.mkRec [.succ .zero]) [m, .bvar 0, s, trNatLit a]))
          (trNatLit b))
        (VExpr.apps (.const vNameNat.mkRec [.succ .zero]) [m, trNatLit b, s, trNatLit a])
        (.const vNameNat []) := by
      have hInstT : HasTypeCastB (fun k => k ≤ 8) budPreludeNatAdd8 envPreludeNatAdd oc 0
          (fun _ => 0) [.const vNameNat []]
          (VExpr.apps (.const vNameNat.mkRec [.succ .zero]) [m, .bvar 0, s, trNatLit a])
          (.const vNameNat []) := by
        have hMn0' : HasTypeCastB (fun k => k ≤ 8) budPreludeNatAdd8 envPreludeNatAdd oc 0
            (fun _ => 0) [.const vNameNat []] (.bvar 0) (.app m (.const vNameNatZero [])) :=
          .defeq (by decide) (.symm (hBetaM _ _ (hZT _))) (.bvar .zero)
        exact .defeq (by decide) (hBetaM _ _ (hLitT _ a))
          (by simpa [VExpr.apps, VExpr.inst, VExpr.liftN, m, s, hInstLit, hLiftLit] using
                IsDefEqCastB.appDF (.appDF (.appDF (.appDF (hRec1 _) (hmT _)) hMn0') (hStepT _))
                  (hLitT _ a))
      simpa [VExpr.apps, VExpr.inst, VExpr.liftN, m, s, hInstLit, hLiftLit] using
        IsDefEqCastB.beta (by decide) (hNT []) hInstT (hLitT [] b)
    exact .trans hApp (.trans (.appDF hB1 (hLitT [] b)) hB2)
  have hRecEval : ∀ n : Nat,
      IsDefEqCastB (fun k => k ≤ 8) budPreludeNatAdd8 envPreludeNatAdd oc 0 (fun _ => 0) []
        (VExpr.apps (.const vNameNat.mkRec [.succ .zero]) [m, trNatLit b, s, trNatLit n])
        (trNatLit (n + b)) (.const vNameNat []) := by
    let tele3 : List VExpr :=
      [.forallE (.const vNameNat []) (.sort (.succ .zero)),
       .app (.bvar 0) (.const vNameNatZero []),
       .forallE (.const vNameNat []) (.forallE (.app (.bvar 2) (.bvar 0))
         (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 1))))]
    have hM_T : HasTypeCastB (fun k => k ≤ 8) budPreludeNatAdd8 envPreludeNatAdd oc 0 (fun _ => 0)
        [] (.forallE (.const vNameNat []) (.sort (.succ .zero)))
        (.sort (.imax (.succ .zero) (.succ (.succ .zero)))) :=
      .forallEDF (by decide) (by decide) (hNT _)
        (.sortDF trivial trivial (fun _ => rfl) (by decide))
    have hVT3 : VTelescopeCastB (fun k => k ≤ 8) budPreludeNatAdd8 envPreludeNatAdd oc 0
        (fun _ => 0) [] tele3 :=
      .cons (by decide) hM_T
        (.cons (by decide) (.appDF (A := .const vNameNat []) (B := .sort (.succ .zero))
            (.bvar .zero) (hZT _))
          (.cons (by decide) (.forallEDF (by decide) (by decide) (hNT _)
            (.forallEDF (by decide) (by decide)
              (.appDF (A := .const vNameNat []) (B := .sort (.succ .zero))
                (.bvar (.succ (.succ .zero))) (.bvar .zero))
              (.appDF (A := .const vNameNat []) (B := .sort (.succ .zero))
                (.bvar (.succ (.succ (.succ .zero))))
                (.appDF (hST _) (.bvar (.succ .zero)))))) .nil))
    have hTT3 : TeleTypedCastB (fun k => k ≤ 8) budPreludeNatAdd8 envPreludeNatAdd oc 0
        (fun _ => 0) [] tele3 [m, trNatLit b, s] :=
      .cons (hmT []) (.cons hMn0 (.cons (hStepT []) .nil))
    intro n; induction n with
    | zero =>
      let df0 := vNatDecl.mkIotaDefEq 0 0 (vNatDecl.types[0]'(by decide))
        ((vNatDecl.types[0]'(by decide)).ctors[0]'(by decide))
      have hMem0 : df0 ∈ vNatDecl.allDefEqs := by
        simp only [VInductDecl.allDefEqs, List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (mkIotaDefEq_mem_iotaDefEqs
          (decl := vNatDecl) (d := 0) (ci := 0) (by decide) (by decide)))))
      have hEx0 := IsDefEqCastB.extra (InBound := fun k => k ≤ 8) (bud := budPreludeNatAdd8)
        (env := envPreludeNatAdd) (oneCtor := oc) (U := 0) (v := fun _ => 0) (Γ := [])
        (df := df0) (ls := [.succ .zero])
        (hNLe.2 _ ((addInduct_defeqs_iff vNatDecl envQuot df0).mpr (Or.inr hMem0)))
        rfl (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
        (hBudD _ _ (hOkNatD df0 hMem0))
      have hS0 : df0.lhs.instL [.succ .zero] = VExpr.lams tele3
            (VExpr.apps (.const vNameNat.mkRec [.succ .zero])
              [.bvar 2, .bvar 1, .bvar 0, .const vNameNatZero []]) ∧
          df0.rhs.instL [.succ .zero] = VExpr.lams tele3 (.bvar 1) ∧
          df0.type.instL [.succ .zero] = VExpr.foralls tele3
            (.app (.bvar 2) (.const vNameNatZero [])) := by
        refine ⟨?_, ?_, ?_⟩ <;>
          simp [df0, tele3, vNatDecl, VInductDecl.mkIotaDefEq, VInductDecl.recUvars,
            VInductDecl.mkRecCall, VInductDecl.elimLevel, VInductDecl.motiveTele,
            VInductDecl.motiveBase, VInductDecl.minorTele, VInductDecl.allCtors,
            VInductDecl.allCtors.go, VInductDecl.minorBase, VInductDecl.recFieldsOf,
            VInductDecl.recFieldsOf.go, VInductDecl.hasIndOcc, VInductDecl.parseRecField,
            VInductDecl.parseRecFieldAux, VInductDecl.parseValidIndApp, VInductDecl.findIndIdx,
            VInductDecl.findIndIdx.go, VInductDecl.indNames, VInductDecl.shiftRec,
            VInductDecl.indLvlsInRec, VInductDecl.indLvls, VInductDecl.numParams,
            VInductDecl.ihBase, VExpr.hasConst, VExpr.getAppFn, VExpr.getAppArgs,
            VExpr.getAppArgsAcc, VExpr.foralls, VExpr.lams, VExpr.apps, VExpr.bvars,
            VExpr.liftN, VExpr.instL, VLevel.params, VLevel.inst]
      rw [hS0.1, hS0.2.1, hS0.2.2] at hEx0
      have hApp0 := isDefEqCastB_apps_of_teleTyped hTT3 hEx0
      have hBL := isDefEqCastB_beta_lams_tele hcl hcur hVT3
        (.appDF (.appDF (.appDF (.appDF (hRec1 _) (.bvar (.succ (.succ .zero))))
          (.bvar (.succ .zero))) (.bvar .zero)) (hZT _)) hTT3
      have hBR := isDefEqCastB_beta_lams_tele hcl hcur hVT3 (.bvar (.succ .zero)) hTT3
      have hStep : IsDefEqCastB (fun k => k ≤ 8) budPreludeNatAdd8 envPreludeNatAdd oc 0
          (fun _ => 0) [] (VExpr.apps (.const vNameNat.mkRec [.succ .zero])
            [m, trNatLit b, s, trNatLit 0]) (trNatLit b) (.app m (trNatLit 0)) := by
        simpa [VExpr.instList, VExpr.inst, VExpr.liftN, VExpr.apps, trNatLit, vNatZero, m, s,
          hInstLit, hLiftLit] using IsDefEqCastB.trans (.symm hBL) (.trans hApp0 hBR)
      simpa [Nat.zero_add] using IsDefEqCastB.defeq (by decide) (hBetaM [] _ (hZT [])) hStep
    | succ k ih =>
      let df1 := vNatDecl.mkIotaDefEq 0 1 (vNatDecl.types[0]'(by decide))
        ((vNatDecl.types[0]'(by decide)).ctors[1]'(by decide))
      have hMem1 : df1 ∈ vNatDecl.allDefEqs := by
        simp only [VInductDecl.allDefEqs, List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (mkIotaDefEq_mem_iotaDefEqs
          (decl := vNatDecl) (d := 0) (ci := 1) (by decide) (by decide)))))
      have hEx1 := IsDefEqCastB.extra (InBound := fun k => k ≤ 8) (bud := budPreludeNatAdd8)
        (env := envPreludeNatAdd) (oneCtor := oc) (U := 0) (v := fun _ => 0) (Γ := [])
        (df := df1) (ls := [.succ .zero])
        (hNLe.2 _ ((addInduct_defeqs_iff vNatDecl envQuot df1).mpr (Or.inr hMem1)))
        rfl (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
        (hBudD _ _ (hOkNatD df1 hMem1))
      let tele4 : List VExpr := tele3 ++ [.const vNameNat []]
      have hS1 : df1.lhs.instL [.succ .zero] = VExpr.lams tele4
            (VExpr.apps (.const vNameNat.mkRec [.succ .zero])
              [.bvar 3, .bvar 2, .bvar 1, .app (.const vNameNatSucc []) (.bvar 0)]) ∧
          df1.rhs.instL [.succ .zero] = VExpr.lams tele4
            (.app (.app (.bvar 1) (.bvar 0))
              (VExpr.apps (.const vNameNat.mkRec [.succ .zero])
                [.bvar 3, .bvar 2, .bvar 1, .bvar 0])) ∧
          df1.type.instL [.succ .zero] = VExpr.foralls tele4
            (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 0))) := by
        refine ⟨?_, ?_, ?_⟩ <;>
          simp [df1, tele4, tele3, vNatDecl, VInductDecl.mkIotaDefEq, VInductDecl.recUvars,
            VInductDecl.mkRecCall, VInductDecl.elimLevel, VInductDecl.motiveTele,
            VInductDecl.motiveBase, VInductDecl.minorTele, VInductDecl.allCtors,
            VInductDecl.allCtors.go, VInductDecl.minorBase, VInductDecl.recFieldsOf,
            VInductDecl.recFieldsOf.go, VInductDecl.hasIndOcc, VInductDecl.parseRecField,
            VInductDecl.parseRecFieldAux, VInductDecl.parseValidIndApp, VInductDecl.findIndIdx,
            VInductDecl.findIndIdx.go, VInductDecl.indNames, VInductDecl.shiftRec,
            VInductDecl.indLvlsInRec, VInductDecl.indLvls, VInductDecl.numParams,
            VInductDecl.ihBase, VExpr.hasConst, VExpr.getAppFn, VExpr.getAppArgs,
            VExpr.getAppArgsAcc, VExpr.foralls, VExpr.lams, VExpr.apps, VExpr.bvars,
            VExpr.liftN, VExpr.instL, VLevel.params, VLevel.inst]
      rw [hS1.1, hS1.2.1, hS1.2.2] at hEx1
      have hVT4 : VTelescopeCastB (fun k => k ≤ 8) budPreludeNatAdd8 envPreludeNatAdd oc 0
          (fun _ => 0) [] tele4 :=
        .cons (by decide) hM_T
          (.cons (by decide) (.appDF (A := .const vNameNat []) (B := .sort (.succ .zero))
              (.bvar .zero) (hZT _))
            (.cons (by decide) (.forallEDF (by decide) (by decide) (hNT _)
              (.forallEDF (by decide) (by decide)
                (.appDF (A := .const vNameNat []) (B := .sort (.succ .zero))
                  (.bvar (.succ (.succ .zero))) (.bvar .zero))
                (.appDF (A := .const vNameNat []) (B := .sort (.succ .zero))
                  (.bvar (.succ (.succ (.succ .zero))))
                  (.appDF (hST _) (.bvar (.succ .zero))))))
              (.cons (by decide) (hNT _) .nil)))
      have hTT4 : TeleTypedCastB (fun k => k ≤ 8) budPreludeNatAdd8 envPreludeNatAdd oc 0
          (fun _ => 0) [] tele4 [m, trNatLit b, s, trNatLit k] :=
        .cons (hmT []) (.cons hMn0 (.cons (hStepT []) (.cons (hLitT [] k) .nil)))
      have hApp1 := isDefEqCastB_apps_of_teleTyped hTT4 hEx1
      have hBLBody : HasTypeCastB (fun k => k ≤ 8) budPreludeNatAdd8 envPreludeNatAdd oc 0
          (fun _ => 0) (tele4.reverse ++ [])
          (VExpr.apps (.const vNameNat.mkRec [.succ .zero])
            [.bvar 3, .bvar 2, .bvar 1, .app (.const vNameNatSucc []) (.bvar 0)])
          (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 0))) := by
        simp only [tele4, tele3, List.cons_append, List.nil_append, List.reverse_cons,
          List.reverse_nil, List.append_nil]
        exact .appDF (.appDF (.appDF (.appDF (hRec1 _)
          (.bvar (.succ (.succ (.succ .zero))))) (.bvar (.succ (.succ .zero))))
          (.bvar (.succ .zero))) (.appDF (hST _) (.bvar .zero))
      have hBL := isDefEqCastB_beta_lams_tele hcl hcur hVT4 hBLBody hTT4
      have hRecB : HasTypeCastB (fun k => k ≤ 8) budPreludeNatAdd8 envPreludeNatAdd oc 0
          (fun _ => 0) (tele4.reverse ++ [])
          (VExpr.apps (.const vNameNat.mkRec [.succ .zero]) [.bvar 3, .bvar 2, .bvar 1, .bvar 0])
          (.app (.bvar 3) (.bvar 0)) := by
        simp only [tele4, tele3, List.cons_append, List.nil_append, List.reverse_cons,
          List.reverse_nil, List.append_nil]
        exact .appDF (.appDF (.appDF (.appDF (hRec1 _) (.bvar (.succ (.succ (.succ .zero)))))
          (.bvar (.succ (.succ .zero)))) (.bvar (.succ .zero))) (.bvar .zero)
      have hBRBody : HasTypeCastB (fun k => k ≤ 8) budPreludeNatAdd8 envPreludeNatAdd oc 0
          (fun _ => 0) (tele4.reverse ++ [])
          (.app (.app (.bvar 1) (.bvar 0))
            (VExpr.apps (.const vNameNat.mkRec [.succ .zero]) [.bvar 3, .bvar 2, .bvar 1, .bvar 0]))
          (.app (.bvar 3) (.app (.const vNameNatSucc []) (.bvar 0))) := by
        have hS1' : HasTypeCastB (fun k => k ≤ 8) budPreludeNatAdd8 envPreludeNatAdd oc 0
            (fun _ => 0) (tele4.reverse ++ []) (.app (.bvar 1) (.bvar 0))
            (.forallE (.app (.bvar 3) (.bvar 0))
              (.app (.bvar 4) (.app (.const vNameNatSucc []) (.bvar 1)))) := by
          simp only [tele4, tele3, List.cons_append, List.nil_append, List.reverse_cons,
            List.reverse_nil, List.append_nil]
          exact .appDF (A := .const vNameNat [])
            (B := .forallE (.app (.bvar 4) (.bvar 0))
              (.app (.bvar 5) (.app (.const vNameNatSucc []) (.bvar 1))))
            (.bvar (.succ .zero)) (.bvar .zero)
        exact .appDF hS1' hRecB
      have hBR := isDefEqCastB_beta_lams_tele hcl hcur hVT4 hBRBody hTT4
      have hStep1 : IsDefEqCastB (fun k => k ≤ 8) budPreludeNatAdd8 envPreludeNatAdd oc 0
          (fun _ => 0) []
          (VExpr.apps (.const vNameNat.mkRec [.succ .zero]) [m, trNatLit b, s, trNatLit (k + 1)])
          (.app (.app s (trNatLit k))
            (VExpr.apps (.const vNameNat.mkRec [.succ .zero]) [m, trNatLit b, s, trNatLit k]))
          (.const vNameNat []) := by
        have h' : IsDefEqCastB (fun k => k ≤ 8) budPreludeNatAdd8 envPreludeNatAdd oc 0
            (fun _ => 0) []
            (VExpr.apps (.const vNameNat.mkRec [.succ .zero])
              [m, trNatLit b, s, .app (.const vNameNatSucc []) (trNatLit k)])
            (.app (.app s (trNatLit k))
              (VExpr.apps (.const vNameNat.mkRec [.succ .zero]) [m, trNatLit b, s, trNatLit k]))
            (.app m (.app (.const vNameNatSucc []) (trNatLit k))) := by
          simpa [VExpr.instList, VExpr.inst, VExpr.liftN, VExpr.apps, m, s, hInstLit, hLiftLit]
            using IsDefEqCastB.trans (.symm hBL) (.trans hApp1 hBR)
        exact .defeq (by decide) (hBetaM [] _ (.appDF (hST []) (hLitT [] k))) h'
      have hStep2 : IsDefEqCastB (fun k => k ≤ 8) budPreludeNatAdd8 envPreludeNatAdd oc 0
          (fun _ => 0) []
          (.app (.app s (trNatLit k))
            (VExpr.apps (.const vNameNat.mkRec [.succ .zero]) [m, trNatLit b, s, trNatLit k]))
          (.app (.const vNameNatSucc [])
            (VExpr.apps (.const vNameNat.mkRec [.succ .zero]) [m, trNatLit b, s, trNatLit k]))
          (.const vNameNat []) := by
        have hRecK : HasTypeCastB (fun k => k ≤ 8) budPreludeNatAdd8 envPreludeNatAdd oc 0
            (fun _ => 0) []
            (VExpr.apps (.const vNameNat.mkRec [.succ .zero]) [m, trNatLit b, s, trNatLit k])
            (.const vNameNat []) := .trans ih (.symm ih)
        have hS1' : IsDefEqCastB (fun k => k ≤ 8) budPreludeNatAdd8 envPreludeNatAdd oc 0
            (fun _ => 0) [] (.app s (trNatLit k))
            (.lam (.const vNameNat []) (.app (.const vNameNatSucc []) (.bvar 0)))
            (.forallE (.const vNameNat []) (.const vNameNat [])) := by
          simpa [s, VExpr.inst] using IsDefEqCastB.beta (by decide) (hNT [])
            (.lamDF (by decide) (hNT _) (.appDF (hST _) (.bvar .zero))) (hLitT [] k)
        have hS2' : IsDefEqCastB (fun k => k ≤ 8) budPreludeNatAdd8 envPreludeNatAdd oc 0
            (fun _ => 0) []
            (.app (.lam (.const vNameNat []) (.app (.const vNameNatSucc []) (.bvar 0)))
              (VExpr.apps (.const vNameNat.mkRec [.succ .zero]) [m, trNatLit b, s, trNatLit k]))
            (.app (.const vNameNatSucc [])
              (VExpr.apps (.const vNameNat.mkRec [.succ .zero]) [m, trNatLit b, s, trNatLit k]))
            (.const vNameNat []) := by
          simpa [VExpr.inst, VExpr.liftN_zero] using IsDefEqCastB.beta (by decide) (hNT [])
            (.appDF (hST _) (.bvar .zero)) hRecK
        exact .trans (.appDF hS1' hRecK) hS2'
      simpa [Nat.succ_add, trNatLit, vNatSucc] using
        IsDefEqCastB.trans hStep1 (.trans hStep2 (.appDF (hST []) ih))
  exact .trans hUnfold (hRecEval a)

private theorem budPrelude8_prod_punit_ok_wp :
    (∀ df ∈ vProdDecl.projRedDefEqs ++ vProdDecl.structEtaDefEq?.toList,
      budPrelude8.okDefEq df [0, 0]) ∧
    (∀ df, vPUnitDecl.unitEqDefEq? = some df → budPrelude8.okDefEq df [0]) := by
  obtain ⟨_, _, _, hProdI, hPUnitI, hFalseAll, hTrueI, hProdNR, hPUNR, hPUU, hTrueNR, hTrueU⟩ :=
    prelude_defeqs_wp
  refine ⟨fun df hdf => ?_, fun df hu => ?_⟩
  · have hUv2 : df.uvars = 2 := by
      simp only [List.mem_append] at hdf
      rcases hdf with hProj | hEta
      · unfold VInductDecl.projRedDefEqs at hProj; rw [hProdNR] at hProj
        simp only [vProdDecl, Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, List.mem_map,
          List.mem_range] at hProj
        obtain ⟨_, _, rfl⟩ := hProj; rfl
      · unfold VInductDecl.structEtaDefEq? at hEta; rw [hProdNR] at hEta
        simp only [vProdDecl, Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Option.toList_some, List.mem_singleton] at hEta
        subst hEta; rfl
    have hP0 : budProd8.okDefEq df [0, 0] := by
      have hMem : df ∈ vProdDecl.structEtaDefEq?.toList ∨ df ∈ vProdDecl.projRedDefEqs ∨
          df ∈ vProdDecl.unitEqDefEq?.toList := by
        simp only [List.mem_append] at hdf; rcases hdf with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
      have hNotI : ¬ (df ∈ vProdDecl.iotaDefEqs ∨ df ∈ vProdDecl.kDefEq?.toList) := by
        rintro (hI | hK)
        · rw [hProdI] at hI; simp only [List.mem_singleton] at hI; subst hI
          change 3 = 2 at hUv2; omega
        · simp [VInductDecl.kDefEq?, vProdDecl] at hK
      dsimp only [budProd8, addInductBudget]
      rw [ite_eq_right hNotI, ite_eq_left hMem]; intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl <;> decide
    have h1 : budPUnit8.okDefEq df [0, 0] := stepIndBudDefEq_wp (decl := vPUnitDecl) (okI := okLe6)
      (fun hm => by
      have hne : df.uvars ≠ 2 ∨ df.lhs ≠ df.lhs := Or.inl (by
        unfold VInductDecl.allDefEqs at hm; rw [hPUnitI] at hm
        have hK : vPUnitDecl.kDefEq? = none := rfl
        have hP : vPUnitDecl.projRedDefEqs = [] := rfl
        rw [hK, hP] at hm
        simp only [List.mem_append, List.mem_singleton, Option.toList_none, List.not_mem_nil,
          or_false] at hm
        rcases hm with (rfl | hEta) | hU
        · -- PUnit iota has `uvars = 2`, distinguish via `stripLamsWt df.lhs`!
          exfalso
          simp only [List.mem_append] at hdf
          rcases hdf with hProj | hEta'
          · unfold VInductDecl.projRedDefEqs at hProj; rw [hProdNR] at hProj
            simp only [vProdDecl, Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, List.mem_map,
              List.mem_range] at hProj
            obtain ⟨i, hi, heq⟩ := hProj
            have h1' := congrArg (fun d => VExpr.getAppFn (stripLamsWt d.lhs)) heq
            have hhi : i = 0 ∨ i = 1 := by omega
            rcases hhi with rfl | rfl <;> (
              change VExpr.const vNameProd.mkRec _ = VExpr.const vNamePUnit.mkRec _ at h1'
              injection h1' with hc _; exact VName.mkStr2_ne_of_fst_ne (by decide) hc)
          · unfold VInductDecl.structEtaDefEq? at hEta'; rw [hProdNR] at hEta'
            simp only [vProdDecl, Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              Option.toList_some, List.mem_singleton] at hEta'
            have h1' := congrArg (fun d => stripLamsWt d.lhs) hEta'
            change VExpr.app _ _ = VExpr.bvar 0 at h1'; cases h1'
        · unfold VInductDecl.structEtaDefEq? at hEta; rw [hPUNR] at hEta
          simp only [vPUnitDecl, Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Option.toList_some, List.mem_singleton] at hEta
          subst hEta; decide
        · unfold VInductDecl.unitEqDefEq? at hU; rw [hPUU] at hU
          simp only [vPUnitDecl, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Option.toList_some, List.mem_singleton] at hU
          subst hU; decide)
      rcases hne with h | h; exact h hUv2; exact h rfl) hP0
    have h2 : budFalse8.okDefEq df [0, 0] := stepIndBudDefEq_wp (decl := vFalseDecl)
      (okI := fun _ => True) (fun hm => by rw [hFalseAll] at hm; cases hm) h1
    have h3 : budTrue8.okDefEq df [0, 0] := stepIndBudDefEq_wp (decl := vTrueDecl)
      (okI := fun _ => True) (fun hm => by
      have : df.uvars ≠ 2 := by
        unfold VInductDecl.allDefEqs at hm; rw [hTrueI] at hm
        have hP : vTrueDecl.projRedDefEqs = [] := rfl
        rw [hP] at hm
        simp only [List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hm
        rcases hm with (((rfl | hK) | hE) | hU)
        · change 1 ≠ 2; decide
        · simp only [VInductDecl.kDefEq?, vTrueDecl, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Option.toList_some, List.mem_singleton] at hK
          subst hK; decide
        · unfold VInductDecl.structEtaDefEq? at hE; rw [hTrueNR] at hE
          simp only [vTrueDecl, Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Option.toList_some, List.mem_singleton] at hE
          subst hE; decide
        · unfold VInductDecl.unitEqDefEq? at hU; rw [hTrueU] at hU
          simp only [vTrueDecl, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.toList_some,
            List.mem_singleton] at hU
          subst hU; decide
      exact this hUv2) h2
    have hNeId : df ≠ ⟨1, .const vNameId (VLevel.params 1), vIdVal, vIdType⟩ := fun h => by
      have h1 := congrArg VDefEq.uvars h; rw [hUv2] at h1; cases h1
    simpa [budPrelude8, budId8, hNeId] using h3
  · have hPU0 : budPUnit8.okDefEq df [0] := by
      have hNotI : ¬ (df ∈ vPUnitDecl.iotaDefEqs ∨ df ∈ vPUnitDecl.kDefEq?.toList) := by
        rintro (hI | hK)
        · rw [hPUnitI] at hI; simp only [List.mem_singleton] at hI; subst hI
          unfold VInductDecl.unitEqDefEq? at hu; rw [hPUU] at hu
          simp only [vPUnitDecl, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Option.some.injEq] at hu
          have := congrArg VDefEq.uvars hu; change 1 = 2 at this; omega
        · simp [VInductDecl.kDefEq?, vPUnitDecl] at hK
      dsimp only [budPUnit8, addInductBudget]
      rw [ite_eq_right hNotI, ite_eq_left (Or.inr (Or.inr (by simp [hu])))]
      intro u hu'; simp only [List.mem_singleton] at hu'; subst hu'; decide
    have h1 : budFalse8.okDefEq df [0] := stepIndBudDefEq_wp (decl := vFalseDecl)
      (okI := fun _ => True) (fun hm => by rw [hFalseAll] at hm; cases hm) hPU0
    have h2 : budTrue8.okDefEq df [0] := stepIndBudDefEq_wp (decl := vTrueDecl)
      (okI := fun _ => True) (fun hm => by
      have hu' := hu; unfold VInductDecl.unitEqDefEq? at hu'; rw [hPUU] at hu'
      simp only [vPUnitDecl, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Option.some.injEq] at hu'
      have hUv1 : df.uvars = 1 := by rw [← hu']
      have hL : stripLamsWt df.lhs = .bvar 1 := by rw [← hu']; rfl
      unfold VInductDecl.allDefEqs at hm; rw [hTrueI] at hm
      have hP : vTrueDecl.projRedDefEqs = [] := rfl
      rw [hP] at hm
      simp only [List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hm
      rcases hm with (((rfl | hK) | hE) | hU)
      · change VExpr.app _ _ = VExpr.bvar 1 at hL; cases hL
      · simp only [VInductDecl.kDefEq?, vTrueDecl, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Option.toList_some, List.mem_singleton] at hK
        subst hK; change VExpr.app _ _ = VExpr.bvar 1 at hL; cases hL
      · unfold VInductDecl.structEtaDefEq? at hE; rw [hTrueNR] at hE
        simp only [vTrueDecl, Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Option.toList_some, List.mem_singleton] at hE
        subst hE; change 0 = 1 at hUv1; omega
      · unfold VInductDecl.unitEqDefEq? at hU; rw [hTrueU] at hU
        simp only [vTrueDecl, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.toList_some,
          List.mem_singleton] at hU
        subst hU; change 0 = 1 at hUv1; omega) h1
    have hNeId : df ≠ ⟨1, .const vNameId (VLevel.params 1), vIdVal, vIdType⟩ := fun h => by
      have hu' := hu; unfold VInductDecl.unitEqDefEq? at hu'; rw [hPUU] at hu'
      simp only [vPUnitDecl, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Option.some.injEq] at hu'
      rw [h] at hu'; have h2' := congrArg VDefEq.lhs hu'; simp [VExpr.lams] at h2'
    simpa [budPrelude8, budId8, hNeId] using h2

/-- **Zero-Hypothesis Full-CIC Reduction Witness on `Cert.envPrelude` + Genuine Recursive `Nat.add`
(`nv_prelude_full_cic_reductions_zero_hyp`):**
At `Sort 0..8` (`0` `OmegaInaccessible`, `0` hypotheses), inhabits:
1. `WFStd3CastB (fun k => k ≤ 8) budPreludeNatAdd8 budPreludeNatAdd8 envPreludeNatAdd oc`,
2. `NatOpsEnvSoundCastB (fun k => k ≤ 8) budPreludeNatAdd8 envPreludeNatAdd oc` (with genuine
   recursive `Nat.add`, NOT vacuous!),
3. Live `IsDefEqCastB` arithmetic for ALL `a b : Nat`:
   `Nat.add (trNatLit a) (trNatLit b) ≡ trNatLit (a + b) : Nat`,
4. Live `IsDefEqCastB` firing of EVERY pure CIC reduction family:
   - `Nat.rec` iota (`zero` & `succ`),
   - `Eq.rec` iota & K-reduction,
   - `Quot.lift` & `Quot.ind` (at `u = 0, w = 0`),
   - `PUnit` unit-equality (at `u = 0`),
   - `Prod` projections (`proj_0`, `proj_1`) AND `Prod` struct-η (at `[0, 0]`)! -/
theorem nv_prelude_full_cic_reductions_zero_hyp :
    ∃ oc,
      WFStd3CastB (fun k => k ≤ 8) budPreludeNatAdd8 budPreludeNatAdd8 envPreludeNatAdd oc ∧
      NatOpsEnvSoundCastB (fun k => k ≤ 8) budPreludeNatAdd8 envPreludeNatAdd oc ∧
      (∀ a b : Nat, IsDefEqCastB (fun k => k ≤ 8) budPreludeNatAdd8 envPreludeNatAdd oc 0
          (fun _ => 0) [] (.app (.app (.const vNameNatAdd []) (trNatLit a)) (trNatLit b))
          (trNatLit (a + b)) (.const vNameNat [])) ∧
      (∀ df ∈ vNatDecl.iotaDefEqs, IsDefEqCastB (fun k => k ≤ 8) budPreludeNatAdd8
          envPreludeNatAdd oc 0 (fun _ => 0) [] (df.lhs.instL [.succ .zero])
          (df.rhs.instL [.succ .zero]) (df.type.instL [.succ .zero])) ∧
      (∀ df ∈ vEqDecl.iotaDefEqs ++ vEqDecl.kDefEq?.toList, IsDefEqCastB (fun k => k ≤ 8)
          budPreludeNatAdd8 envPreludeNatAdd oc 0 (fun _ => 0) []
          (df.lhs.instL [.zero, .zero]) (df.rhs.instL [.zero, .zero])
          (df.type.instL [.zero, .zero])) ∧
      IsDefEqCastB (fun k => k ≤ 8) budPreludeNatAdd8 envPreludeNatAdd oc 0 (fun _ => 0) []
        (vQuotLiftDefEq.lhs.instL [.zero, .zero]) (vQuotLiftDefEq.rhs.instL [.zero, .zero])
        (vQuotLiftDefEq.type.instL [.zero, .zero]) ∧
      IsDefEqCastB (fun k => k ≤ 8) budPreludeNatAdd8 envPreludeNatAdd oc 0 (fun _ => 0) []
        (vQuotIndDefEq.lhs.instL [.zero]) (vQuotIndDefEq.rhs.instL [.zero])
        (vQuotIndDefEq.type.instL [.zero]) ∧
      (∃ df, vPUnitDecl.unitEqDefEq? = some df ∧
        IsDefEqCastB (fun k => k ≤ 8) budPreludeNatAdd8 envPreludeNatAdd oc 0 (fun _ => 0) []
          (df.lhs.instL [.zero]) (df.rhs.instL [.zero]) (df.type.instL [.zero])) ∧
      (vProdDecl.projRedDefEqs.length = 2 ∧
        ∀ df ∈ vProdDecl.projRedDefEqs, IsDefEqCastB (fun k => k ≤ 8) budPreludeNatAdd8
          envPreludeNatAdd oc 0 (fun _ => 0) [] (df.lhs.instL [.zero, .zero])
          (df.rhs.instL [.zero, .zero]) (df.type.instL [.zero, .zero])) ∧
      (∃ df, vProdDecl.structEtaDefEq? = some df ∧
        IsDefEqCastB (fun k => k ≤ 8) budPreludeNatAdd8 envPreludeNatAdd oc 0 (fun _ => 0) []
          (df.lhs.instL [.zero, .zero]) (df.rhs.instL [.zero, .zero])
          (df.type.instL [.zero, .zero])) := by
  obtain ⟨oc, hwfC⟩ := wfStd3B_to_wfStd3CastB envPreludeNatAdd_wf_wp
  have hPreLe : envPrelude.LE envPreludeNatAdd :=
    ⟨(VEnv.le_addConstRaw envPrelude_natAdd_fresh_wp).1, fun _ h => Or.inl h⟩
  obtain ⟨hEqLe0, hQLe0, hNLe0, hPrLe0, hPuLe0⟩ := envPrelude_le_wp
  have hEqLe := VEnv.le_trans hEqLe0 hPreLe
  have hQLe := VEnv.le_trans hQLe0 hPreLe
  have hNLe := VEnv.le_trans hNLe0 hPreLe
  have hPrLe := VEnv.le_trans hPrLe0 hPreLe
  have hPuLe := VEnv.le_trans hPuLe0 hPreLe
  have hBudD : ∀ df us, budPrelude8.okDefEq df us → budPreludeNatAdd8.okDefEq df us :=
    fun df us h => by
    by_cases hd : df = vNatAddRecDf
    · subst hd; simp [budPreludeNatAdd8]
    · simp [budPreludeNatAdd8, hd, h]
  have hNatAddSound := envPreludeNatAdd_add_sound_wp hwfC
  obtain ⟨hEqI, hNatI, _, _, _, _, _, hProdNR, _, hPUU, _, _⟩ := prelude_defeqs_wp
  have hNatOps : NatOpsEnvSoundCastB (fun k => k ≤ 8) budPreludeNatAdd8 envPreludeNatAdd oc := by
    refine ⟨fun {op fnm} a b hM hNe _ => ?_, fun {op fnm} _ _ hM hNe _ => ?_⟩
    · rcases hM with (⟨rfl, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
          ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact hNatAddSound a b
      all_goals
        exact False.elim
          (hNe (envPreludeNatAdd_natOp_none_wp ⟨by decide, by decide, by decide, by decide⟩))
    · rcases hM with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        exact False.elim
          (hNe (envPreludeNatAdd_natOp_none_wp ⟨by decide, by decide, by decide, by decide⟩))
  obtain ⟨hOkProdD, hOkPUnit⟩ := budPrelude8_prod_punit_ok_wp
  refine ⟨oc, hwfC, hNatOps, hNatAddSound, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Nat.rec iota (zero & succ)
    intro df hdf
    have hall : df ∈ vNatDecl.allDefEqs := by
      simp only [VInductDecl.allDefEqs, List.mem_append]
      exact Or.inl (Or.inl (Or.inl (Or.inl hdf)))
    have huv : df.uvars = 1 := by
      rw [hNatI] at hdf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hdf
      rcases hdf with rfl | rfl <;> rfl
    exact .extra (hNLe.2 _ ((addInduct_defeqs_iff vNatDecl envQuot df).mpr (Or.inr hall)))
      (by simp [huv])
      (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
      (hBudD _ _ (budPrelude8_nat_consts_wp.2.2.2.2 df hall))
  · -- Eq.rec iota & K-reduction
    intro df hdf
    have hEqCases : df = vEqDecl.mkIotaDefEq 0 0 (vEqDecl.types[0]'(by decide))
          ((vEqDecl.types[0]'(by decide)).ctors[0]'(by decide)) ∨
        vEqDecl.kDefEq? = some df := by
      simp only [List.mem_append, hEqI, List.mem_singleton, Option.mem_toList] at hdf
      exact hdf
    have huv2 : df.uvars = 2 := by
      rcases hEqCases with rfl | hK
      · rfl
      · simp only [VInductDecl.kDefEq?, vEqDecl, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Option.some.injEq] at hK; subst hK; rfl
    have hOkEq : budNat8.okDefEq df [0, 0] := by
      have h0 : budEq8.okDefEq df [0, 0] := by
        dsimp only [budEq8, addInductBudget]
        rw [ite_eq_left (List.mem_append.mp hdf)]
        exact ⟨fun u hu => by simp [usIndOfRec, vEqDecl] at hu; subst hu; decide, by decide⟩
      have hN1 : df ≠ vQuotLiftDefEq ∧ df ≠ vQuotIndDefEq := by
        refine ⟨fun h => ?_, fun h => ?_⟩
        · have h1 := congrArg (fun d => VExpr.getAppFn (stripLamsWt d.lhs)) h
          rcases hEqCases with rfl | hK
          · change VExpr.const vNameEq.mkRec _ = VExpr.const vNameQuotLift _ at h1
            injection h1 with hc _; exact VName.mkStr2_ne_of_fst_ne (by decide) hc
          · simp only [VInductDecl.kDefEq?, vEqDecl, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              Option.some.injEq] at hK; subst hK
            change VExpr.const vNameEq.mkRec _ = VExpr.const vNameQuotLift _ at h1
            injection h1 with hc _; exact VName.mkStr2_ne_of_fst_ne (by decide) hc
        · have h1 := congrArg VDefEq.uvars h; simp [vQuotIndDefEq] at h1; omega
      have hQ0 : budQuot8.okDefEq df [0, 0] := by
        dsimp only [budQuot8]; rw [ite_eq_right (by rintro (h | h); exact hN1.1 h; exact hN1.2 h)]
        exact h0
      exact stepIndBudDefEq_wp (decl := vNatDecl) (fun hm => by
        have hAllN : vNatDecl.allDefEqs = vNatDecl.iotaDefEqs := by
          simp [VInductDecl.allDefEqs, VInductDecl.unitEqDefEq?, VInductDecl.isUnitStruct,
            VInductDecl.structEtaDefEq?, VInductDecl.isNonRecStruct, VInductDecl.kDefEq?,
            VInductDecl.projRedDefEqs, vNatDecl]
        rw [hAllN, hNatI] at hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl <;> (change 1 = 2 at huv2; omega)) hQ0
    have hFnEq : VExpr.getAppFn (stripLamsWt df.lhs) = .const vNameEq.mkRec [.param 0, .param 1] :=
      by
        rcases hEqCases with rfl | hK
        · rfl
        · simp only [VInductDecl.kDefEq?, vEqDecl, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Option.some.injEq] at hK; subst hK; rfl
    have hall : df ∈ vEqDecl.allDefEqs := by
      simp only [VInductDecl.allDefEqs, List.mem_append]
      rcases List.mem_append.mp hdf with h | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    exact .extra (hEqLe.2 _ ((addInduct_defeqs_iff vEqDecl VEnv.empty df).mpr (Or.inr hall)))
      (by simp [huv2])
      (fun l hl => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
                      rcases hl with rfl | rfl <;> trivial)
      (hBudD _ _ (budNat8_to_budPrelude8_of_head_wp hOkEq hFnEq (Or.inr (Or.inl rfl))))
  · -- Quot.lift
    have hOkQL : budNat8.okDefEq vQuotLiftDefEq [0, 0] :=
      stepIndBudDefEq_wp (decl := vNatDecl) (fun hm => by
        have hAllN : vNatDecl.allDefEqs = vNatDecl.iotaDefEqs := by
          simp [VInductDecl.allDefEqs, VInductDecl.unitEqDefEq?, VInductDecl.isUnitStruct,
            VInductDecl.structEtaDefEq?, VInductDecl.isNonRecStruct, VInductDecl.kDefEq?,
            VInductDecl.projRedDefEqs, vNatDecl]
        rw [hAllN, hNatI] at hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h | h <;> have h1 := congrArg VDefEq.uvars h <;> (change 2 = 1 at h1; omega))
        (by simp [budQuot8])
    exact .extra (hQLe.2 _ (Or.inr List.mem_cons_self)) rfl
      (fun l hl => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
                      rcases hl with rfl | rfl <;> trivial)
      (hBudD _ _ (budNat8_to_budPrelude8_of_head_wp hOkQL rfl (Or.inr (Or.inr rfl))))
  · -- Quot.ind
    have hOkQI : budNat8.okDefEq vQuotIndDefEq [0] :=
      stepIndBudDefEq_wp (decl := vNatDecl) (fun hm => by
        have hAllN : vNatDecl.allDefEqs = vNatDecl.iotaDefEqs := by
          simp [VInductDecl.allDefEqs, VInductDecl.unitEqDefEq?, VInductDecl.isUnitStruct,
            VInductDecl.structEtaDefEq?, VInductDecl.isNonRecStruct, VInductDecl.kDefEq?,
            VInductDecl.projRedDefEqs, vNatDecl]
        rw [hAllN, hNatI] at hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h | h <;> have h1 := congrArg (fun d => VExpr.getAppFn (stripLamsWt d.lhs)) h
        · change VExpr.const vNameQuotInd _ = VExpr.const vNameNat.mkRec _ at h1
          injection h1 with hc _; exact VName.mkStr2_ne_of_fst_ne (by decide) hc
        · change VExpr.const vNameQuotInd _ = VExpr.const vNameNat.mkRec _ at h1
          injection h1 with hc _; exact VName.mkStr2_ne_of_fst_ne (by decide) hc)
        (by simp [budQuot8])
    exact .extra (hQLe.2 _ (Or.inr (List.mem_cons_of_mem _ List.mem_cons_self))) rfl
      (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
      (hBudD _ _ (budNat8_to_budPrelude8_of_head_wp hOkQI rfl (Or.inr (Or.inr rfl))))
  · -- PUnit unit-equality
    cases hu : vPUnitDecl.unitEqDefEq? with
    | none => cases hu
    | some df =>
      have hall : df ∈ vPUnitDecl.allDefEqs := by simp [VInductDecl.allDefEqs, hu]
      have huv1 : df.uvars = 1 := by
        have hu' := hu; unfold VInductDecl.unitEqDefEq? at hu'; rw [hPUU] at hu'
        simp only [vPUnitDecl, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Option.some.injEq] at hu'; subst hu'; rfl
      exact ⟨df, rfl, .extra
        (hPuLe.2 _ ((addInduct_defeqs_iff vPUnitDecl envProd df).mpr (Or.inr hall)))
        (by simp [huv1])
        (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; trivial)
        (hBudD _ _ (hOkPUnit df hu))⟩
  · -- Prod projections (proj_0 & proj_1)
    refine ⟨by unfold VInductDecl.projRedDefEqs; rw [hProdNR]; simp [vProdDecl], fun df hdf => ?_⟩
    have hall : df ∈ vProdDecl.allDefEqs := by
      simp only [VInductDecl.allDefEqs, List.mem_append]; exact Or.inl (Or.inr hdf)
    have huv2 : df.uvars = 2 := by
      have hdf' := hdf
      unfold VInductDecl.projRedDefEqs at hdf'; rw [hProdNR] at hdf'
      simp only [vProdDecl, Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, List.mem_map,
        List.mem_range] at hdf'
      obtain ⟨_, _, rfl⟩ := hdf'; rfl
    exact .extra (hPrLe.2 _ ((addInduct_defeqs_iff vProdDecl envBool df).mpr (Or.inr hall)))
      (by simp [huv2])
      (fun l hl => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
                      rcases hl with rfl | rfl <;> trivial)
      (hBudD _ _ (hOkProdD df (List.mem_append_left _ hdf)))
  · -- Prod struct-η
    cases he : vProdDecl.structEtaDefEq? with
    | none => cases he
    | some df =>
      have hall : df ∈ vProdDecl.allDefEqs := by simp [VInductDecl.allDefEqs, he]
      have huv2 : df.uvars = 2 := by
        have he' := he; unfold VInductDecl.structEtaDefEq? at he'; rw [hProdNR] at he'
        simp only [vProdDecl, Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Option.some.injEq] at he'; subst he'; rfl
      exact ⟨df, rfl, .extra
        (hPrLe.2 _ ((addInduct_defeqs_iff vProdDecl envBool df).mpr (Or.inr hall)))
        (by simp [huv2])
        (fun l hl => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
                        rcases hl with rfl | rfl <;> trivial)
        (hBudD _ _ (hOkProdD df (List.mem_append_right _ (by simp [he]))))⟩

end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 vNatAddRecVal
#assert_std3 vNatAddRecDf
#assert_std3 envPreludeNatAdd
#assert_std3 budPreludeNatAdd8
#assert_std3 nv_prelude_full_cic_reductions_zero_hyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecWitnessPrelude
