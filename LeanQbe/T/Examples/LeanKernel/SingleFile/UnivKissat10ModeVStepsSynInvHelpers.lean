/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsGEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Concrete 10-Decl Mode-V `bs_kissat` Prefix `DefEqsSynInvB` & `DefEqsLamInvCastB`
(`SingleFile/UnivKissat10ModeVStepsSynInvHelpers`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`) full syntactic inversion
(`DefEqsSynInvB InBound8`) and cast-lifted `lam`-inversion (`DefEqsLamInvCastB InBound8`) across
ALL 11 prefixes `k = 0..10` of `bs_kissat` (`ret = 0`, `envKissat0..envKissat9ModeV`) and
`bs_kissat_cic` / Mode-V faithful (`ret = 20`, `envKissat0..envKissat10`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsSynInvHelpers

open scoped LeanQbe.T.FC LeanQbe.T.BvHom
open LeanQbe.T hiding VEnv
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormEnc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormGlue
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormCastBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvTrEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelNat
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelStruct
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModelWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvModel
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvSynInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissatGEnvWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsGEnv

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivKissat10ModeVStepsSynInvHelpers leaked arch imports: {arch.toList}"

private theorem hB0 {InBound : Nat → Prop} (H : SemHierarchy InBound) (v : Nat → Nat) :
    InBound (VLevel.zero.eval v) := H.inBound_zero

private theorem hB1 {InBound : Nat → Prop} (H : SemHierarchy InBound) (v : Nat → Nat) :
    InBound ((VLevel.succ .zero).eval v) := H.inBound_one

private theorem ibImax {InBound : Nat → Prop} (H : SemHierarchy InBound) {a b : Nat}
    (ha : InBound a) (hb : InBound b) : InBound (if b = 0 then 0 else max a b) := by
  by_cases h0 : b = 0
  · simp [h0, H.inBound_zero]
  · simp only [h0, ↓reduceIte]
    by_cases hle : a ≤ b
    · rw [Nat.max_eq_right hle]; exact hb
    · rw [Nat.max_eq_left (Nat.le_of_not_ge hle)]; exact ha

private theorem na_lt0 (m : Nat) : ¬ (m + 1 < 0) := by omega
private theorem na_lt1 (m : Nat) : ¬ (m + 2 < 1) := by omega
private theorem na_lt2 (m : Nat) : ¬ (m + 3 < 2) := by omega
private theorem na_lt3 (m : Nat) : ¬ (m + 4 < 3) := by omega
private theorem na_lt4 (m : Nat) : ¬ (m + 5 < 4) := by omega
private theorem na_lt5 (m : Nat) : ¬ (m + 6 < 5) := by omega
private theorem na_eq0 (m : Nat) : ¬ (m + 1 = 0) := by omega
private theorem na_eq1 (m : Nat) : ¬ (m + 2 = 1) := by omega
private theorem na_eq2 (m : Nat) : ¬ (m + 3 = 2) := by omega
private theorem na_eq3 (m : Nat) : ¬ (m + 4 = 3) := by omega
private theorem na_eq4 (m : Nat) : ¬ (m + 5 = 4) := by omega
private theorem na_eq5 (m : Nat) : ¬ (m + 6 = 5) := by omega
private theorem na_sub1 (m : Nat) : m + 1 - 1 = m := by omega
private theorem na_sub2 (m : Nat) : m + 2 - 1 = m + 1 := by omega
private theorem na_sub3 (m : Nat) : m + 3 - 1 = m + 2 := by omega
private theorem na_sub4 (m : Nat) : m + 4 - 1 = m + 3 := by omega
private theorem na_sub5 (m : Nat) : m + 5 - 1 = m + 4 := by omega

public section

/-! ## 2. Parametric Helpers (`Struct1`, `Eq`, `NativeBinWp`, `evalNativeBinRc`, `bvSolveRc`) -/

theorem kp_lam_struct1 (H : SemHierarchy InBound8) {bud : VBudget} {env : Spec.VEnv}
    {tyNm ctorNm : VName} (hE : GStruct1Env bud env tyNm ctorNm) :
    (∀ (k : Nat), InBound8 (k + 1) → bud.okConst tyNm.mkRec [k] →
      let df := struct1IotaDfK tyNm ctorNm
      let v0 : Nat → Nat := fun i => ([k] : List Nat).getD i 0
      (∀ A b, df.lhs = .lam A b → ∃ u B, u.WF df.uvars ∧ InBound8 (u.eval v0) ∧
        df.type = .forallE A B ∧ HasTypeB InBound8 bud env df.uvars v0 [] A (.sort u) ∧
        HasTypeB InBound8 bud env df.uvars v0 [A] b B) ∧
      (∀ A b, df.rhs = .lam A b → ∃ u B, u.WF df.uvars ∧ InBound8 (u.eval v0) ∧
        df.type = .forallE A B ∧ HasTypeB InBound8 bud env df.uvars v0 [] A (.sort u) ∧
        HasTypeB InBound8 bud env df.uvars v0 [A] b B)) ∧
    (let df := struct1EtaDfK tyNm ctorNm
     let v0 : Nat → Nat := fun i => ([] : List Nat).getD i 0
     (∀ A b, df.lhs = .lam A b → ∃ u B, u.WF df.uvars ∧ InBound8 (u.eval v0) ∧
       df.type = .forallE A B ∧ HasTypeB InBound8 bud env df.uvars v0 [] A (.sort u) ∧
       HasTypeB InBound8 bud env df.uvars v0 [A] b B) ∧
     (∀ A b, df.rhs = .lam A b → ∃ u B, u.WF df.uvars ∧ InBound8 (u.eval v0) ∧
       df.type = .forallE A B ∧ HasTypeB InBound8 bud env df.uvars v0 [] A (.sort u) ∧
       HasTypeB InBound8 bud env df.uvars v0 [A] b B)) ∧
    (let df := struct1ProjRedDfK tyNm ctorNm
     let v0 : Nat → Nat := fun i => ([] : List Nat).getD i 0
     (∀ A b, df.lhs = .lam A b → ∃ u B, u.WF df.uvars ∧ InBound8 (u.eval v0) ∧
       df.type = .forallE A B ∧ HasTypeB InBound8 bud env df.uvars v0 [] A (.sort u) ∧
       HasTypeB InBound8 bud env df.uvars v0 [A] b B) ∧
     (∀ A b, df.rhs = .lam A b → ∃ u B, u.WF df.uvars ∧ InBound8 (u.eval v0) ∧
       df.type = .forallE A B ∧ HasTypeB InBound8 bud env df.uvars v0 [] A (.sort u) ∧
       HasTypeB InBound8 bud env df.uvars v0 [A] b B)) := by
  have hNTy : ∀ U v Γ, HasTypeB InBound8 bud env U v Γ (.const vNameNat []) (.sort (.succ .zero)) :=
    fun _ _ _ => .constDF hE.hcN rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hE.hokN
  have hTTy : ∀ U v Γ, HasTypeB InBound8 bud env U v Γ (.const tyNm []) (.sort (.succ .zero)) :=
    fun _ _ _ => .constDF hE.hcT rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hE.hokT
  have hCTy : ∀ U v Γ, HasTypeB InBound8 bud env U v Γ (.const ctorNm [])
      (.forallE (.const vNameNat []) (.const tyNm [])) :=
    fun _ _ _ => .constDF hE.hcC rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hE.hokC
  refine ⟨fun k hBkS hokR => ?_, ⟨fun A b h => ?_, fun A b h => ?_⟩,
    ⟨fun A b h => ?_, fun A b h => ?_⟩⟩
  · let v0 : Nat → Nat := fun i => ([k] : List Nat).getD i 0
    have hv0 : v0 0 = k := rfl
    have hBk : InBound8 k := H.inBound_down (Nat.le_succ k) hBkS
    let motA : VExpr := .forallE (.const tyNm []) (.sort (.param 0))
    let minA : VExpr := .forallE (.const vNameNat [])
      (.app (.bvar 1) (.app (.const ctorNm []) (.bvar 0)))
    have hMot : HasTypeB InBound8 bud env 1 v0 [] motA
        (.sort (.imax (.succ .zero) (.succ (.param 0)))) :=
      .forallEDF H.inBound_one (by simpa [VLevel.eval, hv0] using hBkS) (hTTy _ _ _)
        (.sortDF Nat.zero_lt_one Nat.zero_lt_one (VLevel.equiv_refl _)
          (by simpa [VLevel.eval, hv0] using hBkS))
    have hMotU : InBound8 ((VLevel.imax (.succ .zero) (.succ (.param 0))).eval v0) := by
      simp only [VLevel.eval, hv0]; exact ibImax H H.inBound_one hBkS
    have hMin : HasTypeB InBound8 bud env 1 v0 [motA] minA
        (.sort (.imax (.succ .zero) (.param 0))) := by
      have hm1 : HasTypeB InBound8 bud env 1 v0 [.const vNameNat [], motA] (.bvar 1) motA := by
        simpa [HasTypeB, motA, VExpr.liftN] using
          (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := 1) (v := v0)
            (.succ (.zero (Γ := []) (A := motA))))
      have hn0 : HasTypeB InBound8 bud env 1 v0 [.const vNameNat [], motA] (.bvar 0)
          (.const vNameNat []) := by
        simpa [HasTypeB, VExpr.liftN] using
          (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := 1) (v := v0)
            (.zero (Γ := [motA]) (A := .const vNameNat [])))
      have hc0 : HasTypeB InBound8 bud env 1 v0 [.const vNameNat [], motA]
          (.app (.const ctorNm []) (.bvar 0)) (.const tyNm []) := by
        simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF (hCTy _ _ _) hn0
      exact .forallEDF H.inBound_one hBk (hNTy _ _ _)
        (by simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hm1 hc0)
    have hMinU : InBound8 ((VLevel.imax (.succ .zero) (.param 0)).eval v0) := by
      simp only [VLevel.eval, hv0]; exact ibImax H H.inBound_one hBk
    have hG3m : HasTypeB InBound8 bud env 1 v0 [.const vNameNat [], minA, motA] (.bvar 2) motA := by
      simpa [HasTypeB, motA, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := 1) (v := v0)
          (.succ (.succ (.zero (Γ := []) (A := motA)))))
    have hG3f : HasTypeB InBound8 bud env 1 v0 [.const vNameNat [], minA, motA] (.bvar 1)
        (.forallE (.const vNameNat []) (.app (.bvar 3) (.app (.const ctorNm []) (.bvar 0)))) := by
      simpa [HasTypeB, minA, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := 1) (v := v0)
          (.succ (.zero (Γ := [motA]) (A := minA))))
    have hG3n : HasTypeB InBound8 bud env 1 v0 [.const vNameNat [], minA, motA] (.bvar 0)
        (.const vNameNat []) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := 1) (v := v0)
          (.zero (Γ := [minA, motA]) (A := .const vNameNat [])))
    have hG3c : HasTypeB InBound8 bud env 1 v0 [.const vNameNat [], minA, motA]
        (.app (.const ctorNm []) (.bvar 0)) (.const tyNm []) := by
      simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF (hCTy _ _ _) hG3n
    have hRTy : HasTypeB InBound8 bud env 1 v0 [.const vNameNat [], minA, motA]
        (.const tyNm.mkRec [.param 0]) (struct1RecTyK tyNm ctorNm) := by
      have h0 : HasTypeB InBound8 bud env 1 v0 [.const vNameNat [], minA, motA]
          (.const tyNm.mkRec [.param 0]) ((struct1RecTyK tyNm ctorNm).instL [.param 0]) :=
        .constDF hE.hcR rfl rfl (fun l hl => by simp at hl; subst hl; exact Nat.zero_lt_one)
          (fun l hl => by simp at hl; subst hl; exact Nat.zero_lt_one)
          (.cons (VLevel.equiv_refl _) .nil) (by simpa [VLevel.eval, hv0] using hokR)
      simpa [HasTypeB, struct1RecTyK, VExpr.instL, VLevel.inst] using h0
    refine ⟨fun A b h => ?_, fun A b h => ?_⟩
    · injection h with hA hb; subst hA; subst hb
      have h1 := IsDefEqB.appDF hRTy hG3m
      simp only [VExpr.inst, VExpr.liftN, ↓reduceIte] at h1
      have h2 := IsDefEqB.appDF h1 hG3f
      simp only [VExpr.inst] at h2
      have h3 := IsDefEqB.appDF h2 hG3c
      simp only [VExpr.inst] at h3
      exact ⟨.imax (.succ .zero) (.succ (.param 0)), _, ⟨trivial, Nat.zero_lt_one⟩, hMotU, rfl,
        hMot, .lamDF hMinU hMin (.lamDF (u := .succ .zero) H.inBound_one (hNTy _ _ _) h3)⟩
    · injection h with hA hb; subst hA; subst hb
      have hfn := IsDefEqB.appDF hG3f hG3n
      simp only [VExpr.inst, VExpr.liftN, ↓reduceIte] at hfn
      exact ⟨.imax (.succ .zero) (.succ (.param 0)), _, ⟨trivial, Nat.zero_lt_one⟩, hMotU, rfl,
        hMot, .lamDF hMinU hMin (.lamDF (u := .succ .zero) H.inBound_one (hNTy _ _ _) hfn)⟩
  · injection h with hA hb; subst hA; subst hb
    let v0 : Nat → Nat := fun i => ([] : List Nat).getD i 0
    have hx : HasTypeB InBound8 bud env 0 v0 [.const tyNm []] (.bvar 0) (.const tyNm []) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := 0) (v := v0)
          (.zero (Γ := []) (A := .const tyNm [])))
    exact ⟨.succ .zero, .const tyNm [], trivial, H.inBound_one, rfl, hTTy _ _ _, hx⟩
  · injection h with hA hb; subst hA; subst hb
    let v0 : Nat → Nat := fun i => ([] : List Nat).getD i 0
    have hx : HasTypeB InBound8 bud env 0 v0 [.const tyNm []] (.bvar 0) (.const tyNm []) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := 0) (v := v0)
          (.zero (Γ := []) (A := .const tyNm [])))
    have hp := struct1_proj0_congr H bud env 0 v0 tyNm ctorNm hE hx
    exact ⟨.succ .zero, .const tyNm [], trivial, H.inBound_one, rfl, hTTy _ _ _,
      by simpa [HasTypeB, struct1EtaDfK, v0, VExpr.inst] using IsDefEqB.appDF (hCTy _ _ _) hp⟩
  · injection h with hA hb; subst hA; subst hb
    let v0 : Nat → Nat := fun i => ([] : List Nat).getD i 0
    have hx : HasTypeB InBound8 bud env 0 v0 [.const vNameNat []]
        (.bvar 0) (.const vNameNat []) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := 0) (v := v0)
          (.zero (Γ := []) (A := .const vNameNat [])))
    have hc : HasTypeB InBound8 bud env 0 v0 [.const vNameNat []]
        (.app (.const ctorNm []) (.bvar 0)) (.const tyNm []) := by
      simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF (hCTy _ _ _) hx
    exact ⟨.succ .zero, .const vNameNat [], trivial, H.inBound_one, rfl, hNTy _ _ _,
      struct1_proj0_congr H bud env 0 v0 tyNm ctorNm hE hc⟩
  · injection h with hA hb; subst hA; subst hb
    let v0 : Nat → Nat := fun i => ([] : List Nat).getD i 0
    have hx : HasTypeB InBound8 bud env 0 v0 [.const vNameNat []]
        (.bvar 0) (.const vNameNat []) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := 0) (v := v0)
          (.zero (Γ := []) (A := .const vNameNat [])))
    exact ⟨.succ .zero, .const vNameNat [], trivial, H.inBound_one, rfl, hNTy _ _ _, hx⟩

theorem kp_tyEq_struct1 (H : SemHierarchy InBound8) {bud : VBudget} {env : Spec.VEnv}
    {tyNm ctorNm : VName} (hE : GStruct1Env bud env tyNm ctorNm) {U : Nat} {v : Nat → Nat}
    {l1 l2 : VLevel} (hw1 : l1.WF U) (hw2 : l2.WF U) (hle : l1.Equiv l2)
    (hBlS : InBound8 (l1.eval v + 1)) :
    ∃ u, InBound8 (u.eval v) ∧
      IsDefEqB InBound8 bud env U v []
        ((struct1RecTyK tyNm ctorNm).instL [l1]) ((struct1RecTyK tyNm ctorNm).instL [l2])
        (.sort u) := by
  have hBl : InBound8 (l1.eval v) := H.inBound_down (Nat.le_succ _) hBlS
  have hNTy : ∀ Γ, HasTypeB InBound8 bud env U v Γ (.const vNameNat []) (.sort (.succ .zero)) :=
    fun _ => .constDF hE.hcN rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hE.hokN
  have hTTy : ∀ Γ, HasTypeB InBound8 bud env U v Γ (.const tyNm []) (.sort (.succ .zero)) :=
    fun _ => .constDF hE.hcT rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hE.hokT
  have hCTy : ∀ Γ, HasTypeB InBound8 bud env U v Γ (.const ctorNm [])
      (.forallE (.const vNameNat []) (.const tyNm [])) :=
    fun _ => .constDF hE.hcC rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hE.hokC
  let mot1 : VExpr := .forallE (.const tyNm []) (.sort l1)
  let mot2 : VExpr := .forallE (.const tyNm []) (.sort l2)
  let min1 : VExpr := .forallE (.const vNameNat [])
    (.app (.bvar 1) (.app (.const ctorNm []) (.bvar 0)))
  have hMot : IsDefEqB InBound8 bud env U v [] mot1 mot2
      (.sort (.imax (.succ .zero) (.succ l1))) :=
    .forallEDF H.inBound_one hBlS (hTTy []) (.sortDF hw1 hw2 hle hBlS)
  have hMotU : InBound8 ((VLevel.imax (.succ .zero) (.succ l1)).eval v) :=
    inBound_imax H H.inBound_one (show InBound8 ((VLevel.succ l1).eval v) from hBlS)
  have hMin : IsDefEqB InBound8 bud env U v [mot1] min1 min1 (.sort (.imax (.succ .zero) l1)) := by
    have hm1 : HasTypeB InBound8 bud env U v [.const vNameNat [], mot1] (.bvar 1) mot1 := by
      simpa [HasTypeB, mot1, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := U) (v := v)
          (.succ (.zero (Γ := []) (A := mot1))))
    have hn0 : HasTypeB InBound8 bud env U v [.const vNameNat [], mot1] (.bvar 0)
        (.const vNameNat []) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := U) (v := v)
          (.zero (Γ := [mot1]) (A := .const vNameNat [])))
    have hc0 : HasTypeB InBound8 bud env U v [.const vNameNat [], mot1]
        (.app (.const ctorNm []) (.bvar 0)) (.const tyNm []) := by
      simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF (hCTy _) hn0
    exact .forallEDF H.inBound_one hBl (hNTy _)
      (by simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hm1 hc0)
  have hMinU : InBound8 ((VLevel.imax (.succ .zero) l1).eval v) := inBound_imax H H.inBound_one hBl
  have hBody : IsDefEqB InBound8 bud env U v [min1, mot1]
      (.forallE (.const tyNm []) (.app (.bvar 2) (.bvar 0)))
      (.forallE (.const tyNm []) (.app (.bvar 2) (.bvar 0)))
      (.sort (.imax (.succ .zero) l1)) := by
    have hm2 : HasTypeB InBound8 bud env U v [.const tyNm [], min1, mot1] (.bvar 2) mot1 := by
      simpa [HasTypeB, mot1, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := U) (v := v)
          (.succ (.succ (.zero (Γ := []) (A := mot1)))))
    have ht0 : HasTypeB InBound8 bud env U v [.const tyNm [], min1, mot1] (.bvar 0)
        (.const tyNm []) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := U) (v := v)
          (.zero (Γ := [min1, mot1]) (A := .const tyNm [])))
    exact .forallEDF H.inBound_one hBl (hTTy _)
      (by simpa [HasTypeB, VExpr.inst] using IsDefEqB.appDF hm2 ht0)
  refine ⟨_, inBound_imax H hMotU (inBound_imax H hMinU hMinU), ?_⟩
  simpa [struct1RecTyK, VExpr.instL, VLevel.inst] using
    IsDefEqB.forallEDF hMotU (inBound_imax H hMinU hMinU) hMot
      (.forallEDF hMinU hMinU hMin hBody)

theorem kp_lam_eq (H : SemHierarchy InBound8) {bud : VBudget} {env : Spec.VEnv}
    (hEqE : GEqEnv env) {u0 k0 : Nat} (hBuS : InBound8 (u0 + 1)) (hBkS : InBound8 (k0 + 1))
    (hokEq : bud.okConst vNameEq [k0]) (hokRefl : bud.okConst vNameEqRefl [k0])
    (hokRec : bud.okConst vNameEq.mkRec [u0, k0]) :
    let v0 : Nat → Nat := fun i => ([u0, k0] : List Nat).getD i 0
    (let df := eqIotaDfK
     (∀ A b, df.lhs = .lam A b → ∃ u B, u.WF df.uvars ∧ InBound8 (u.eval v0) ∧
       df.type = .forallE A B ∧ HasTypeB InBound8 bud env df.uvars v0 [] A (.sort u) ∧
       HasTypeB InBound8 bud env df.uvars v0 [A] b B) ∧
     (∀ A b, df.rhs = .lam A b → ∃ u B, u.WF df.uvars ∧ InBound8 (u.eval v0) ∧
       df.type = .forallE A B ∧ HasTypeB InBound8 bud env df.uvars v0 [] A (.sort u) ∧
       HasTypeB InBound8 bud env df.uvars v0 [A] b B)) ∧
    (let df := eqKDfK
     (∀ A b, df.lhs = .lam A b → ∃ u B, u.WF df.uvars ∧ InBound8 (u.eval v0) ∧
       df.type = .forallE A B ∧ HasTypeB InBound8 bud env df.uvars v0 [] A (.sort u) ∧
       HasTypeB InBound8 bud env df.uvars v0 [A] b B) ∧
     (∀ A b, df.rhs = .lam A b → ∃ u B, u.WF df.uvars ∧ InBound8 (u.eval v0) ∧
       df.type = .forallE A B ∧ HasTypeB InBound8 bud env df.uvars v0 [] A (.sort u) ∧
       HasTypeB InBound8 bud env df.uvars v0 [A] b B)) := by
  let v0 : Nat → Nat := fun i => ([u0, k0] : List Nat).getD i 0
  have hv0 : v0 0 = u0 := rfl
  have hv1 : v0 1 = k0 := rfl
  have hBu : InBound8 u0 := H.inBound_down (Nat.le_succ u0) hBuS
  have hBk : InBound8 k0 := H.inBound_down (Nat.le_succ k0) hBkS
  have hEqC : ∀ Γ, HasTypeB InBound8 bud env 2 v0 Γ (.const vNameEq [.param 1])
      (.forallE (.sort (.param 1)) (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))) :=
    fun Γ => by
      have h0 : HasTypeB InBound8 bud env 2 v0 Γ (.const vNameEq [.param 1])
          (eqIndTyK.instL [.param 1]) :=
        .constDF hEqE.hcEq rfl rfl (fun l hl => by simp at hl; subst hl; exact Nat.one_lt_two)
          (fun l hl => by simp at hl; subst hl; exact Nat.one_lt_two)
          (.cons (VLevel.equiv_refl _) .nil) (by simpa [VLevel.eval, hv1] using hokEq)
      simpa [HasTypeB, eqIndTyK, VExpr.instL, VLevel.inst] using h0
  have hReflC : ∀ Γ, HasTypeB InBound8 bud env 2 v0 Γ (.const vNameEqRefl [.param 1])
      (.forallE (.sort (.param 1)) (.forallE (.bvar 0)
        (VExpr.apps (.const vNameEq [.param 1]) [.bvar 1, .bvar 0, .bvar 0]))) := fun Γ => by
    have h0 : HasTypeB InBound8 bud env 2 v0 Γ (.const vNameEqRefl [.param 1])
        (eqReflTyK.instL [.param 1]) :=
      .constDF hEqE.hcRefl rfl rfl (fun l hl => by simp at hl; subst hl; exact Nat.one_lt_two)
        (fun l hl => by simp at hl; subst hl; exact Nat.one_lt_two)
        (.cons (VLevel.equiv_refl _) .nil) (by simpa [VLevel.eval, hv1] using hokRefl)
    simpa [HasTypeB, eqReflTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL,
      VLevel.inst] using h0
  have hRecC : ∀ Γ, HasTypeB InBound8 bud env 2 v0 Γ
      (.const vNameEq.mkRec [.param 0, .param 1]) eqRecTyK := fun Γ => by
    have h0 : HasTypeB InBound8 bud env 2 v0 Γ (.const vNameEq.mkRec [.param 0, .param 1])
        (eqRecTyK.instL [.param 0, .param 1]) :=
      .constDF hEqE.hcRec rfl rfl
        (fun l hl => by
          simp at hl; rcases hl with rfl | rfl; exact Nat.zero_lt_two; exact Nat.one_lt_two)
        (fun l hl => by
          simp at hl; rcases hl with rfl | rfl; exact Nat.zero_lt_two; exact Nat.one_lt_two)
        (.cons (VLevel.equiv_refl _) (.cons (VLevel.equiv_refl _) .nil))
        (by simpa [VLevel.eval, hv0, hv1] using hokRec)
    simpa [HasTypeB, eqRecTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL,
      VLevel.inst] using h0
  have hMkEq : ∀ {Γ eA ea eb},
      HasTypeB InBound8 bud env 2 v0 Γ eA (.sort (.param 1)) →
      HasTypeB InBound8 bud env 2 v0 Γ ea eA → HasTypeB InBound8 bud env 2 v0 Γ eb eA →
      HasTypeB InBound8 bud env 2 v0 Γ (VExpr.apps (.const vNameEq [.param 1]) [eA, ea, eb])
        (.sort .zero) := fun {Γ eA ea eb} hA ha hb => by
    have h1 := IsDefEqB.appDF (hEqC Γ) hA
    simp only [VExpr.inst, Nat.lt_irrefl, Nat.zero_add, VExpr.liftN_zero, ↓reduceIte] at h1
    have h2 := IsDefEqB.appDF h1 ha
    simp only [VExpr.inst, VExpr.inst_liftN] at h2
    have h3 := IsDefEqB.appDF h2 hb
    simpa [HasTypeB, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst] using h3
  have hMkRefl : ∀ {Γ eA ea},
      HasTypeB InBound8 bud env 2 v0 Γ eA (.sort (.param 1)) →
      HasTypeB InBound8 bud env 2 v0 Γ ea eA →
      HasTypeB InBound8 bud env 2 v0 Γ (VExpr.apps (.const vNameEqRefl [.param 1]) [eA, ea])
        (VExpr.apps (.const vNameEq [.param 1]) [eA, ea, ea]) := fun {Γ eA ea} hA ha => by
    have h1 := IsDefEqB.appDF (hReflC Γ) hA
    simp only [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst, Nat.lt_irrefl,
      Nat.reduceLT, Nat.zero_add, VExpr.liftN_zero, ↓reduceIte] at h1
    have h2 := IsDefEqB.appDF h1 ha
    simpa [HasTypeB, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst, Nat.zero_add,
      Nat.reduceAdd, VExpr.liftN_zero, VExpr.inst_liftN] using h2
  have hMkRec : ∀ {Γ} {iA ia im imin ib : Nat} {eh : VExpr},
      HasTypeB InBound8 bud env 2 v0 Γ (.bvar iA) (.sort (.param 1)) →
      HasTypeB InBound8 bud env 2 v0 Γ (.bvar ia) (.bvar iA) →
      HasTypeB InBound8 bud env 2 v0 Γ (.bvar im)
        (.forallE (.bvar iA)
          (.forallE (VExpr.apps (.const vNameEq [.param 1])
              [.bvar (iA + 1), .bvar (ia + 1), .bvar 0])
            (.sort (.param 0)))) →
      HasTypeB InBound8 bud env 2 v0 Γ (.bvar imin)
        (.app (.app (.bvar im) (.bvar ia))
          (VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar iA, .bvar ia])) →
      HasTypeB InBound8 bud env 2 v0 Γ (.bvar ib) (.bvar iA) →
      HasTypeB InBound8 bud env 2 v0 Γ eh
        (VExpr.apps (.const vNameEq [.param 1]) [.bvar iA, .bvar ia, .bvar ib]) →
      HasTypeB InBound8 bud env 2 v0 Γ
        (VExpr.apps (.const vNameEq.mkRec [.param 0, .param 1])
          [.bvar iA, .bvar ia, .bvar im, .bvar imin, .bvar ib, eh])
        (.app (.app (.bvar im) (.bvar ib)) eh) :=
      fun {Γ iA ia im imin ib eh} hA ha hm hmin hb hh => by
    have h1 := IsDefEqB.appDF (hRecC Γ) hA
    simp only [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst, VExpr.liftN,
      Nat.zero_le, Nat.lt_irrefl, Nat.reduceLT, Nat.reduceAdd, Nat.add_zero, ↓reduceIte] at h1
    have h2 := IsDefEqB.appDF h1 ha
    simp only [VExpr.inst, VExpr.liftN, Nat.zero_le, Nat.lt_irrefl, Nat.reduceLT,
      Nat.reduceAdd, na_lt0, na_lt1, na_lt2, na_lt3, na_eq0, na_eq1, na_eq2, na_eq3,
      na_sub1, ↓reduceIte] at h2
    have h3 := IsDefEqB.appDF h2 hm
    simp only [VExpr.inst, VExpr.liftN, Nat.zero_le, Nat.lt_irrefl, Nat.reduceLT,
      Nat.reduceAdd, Nat.add_zero, na_lt0, na_lt1, na_lt2, na_eq0, na_eq1, na_eq2,
      na_sub1, ↓reduceIte] at h3
    have h4 := IsDefEqB.appDF h3 hmin
    simp only [VExpr.inst, Nat.reduceLT, Nat.reduceAdd, na_lt0, na_lt1, na_lt2,
      na_eq0, na_eq1, na_eq2, na_sub1, ↓reduceIte] at h4
    have h5 := IsDefEqB.appDF h4 hb
    simp only [VExpr.inst, VExpr.liftN, Nat.zero_le, Nat.lt_irrefl, Nat.reduceLT,
      Nat.reduceAdd, Nat.add_zero, na_lt0, na_lt1, na_eq0, na_eq1, na_sub1, ↓reduceIte] at h5
    have h6 := IsDefEqB.appDF h5 hh
    simpa [HasTypeB, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst, VExpr.liftN,
      VExpr.liftN_zero, Nat.zero_le, Nat.lt_irrefl, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub,
      Nat.reduceAdd, Nat.add_zero, na_lt0, na_eq0, na_sub1, ↓reduceIte] using h6
  let A0 : VExpr := .sort (.param 1)
  let a0 : VExpr := .bvar 0
  let motA : VExpr := .forallE (.bvar 1)
    (.forallE (VExpr.apps (.const vNameEq [.param 1]) [.bvar 2, .bvar 1, .bvar 0])
      (.sort (.param 0)))
  let minA : VExpr := .app (.app (.bvar 0) (.bvar 1))
    (VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 2, .bvar 1])
  let hA_ty : HasTypeB InBound8 bud env 2 v0 [] A0 (.sort (.succ (.param 1))) :=
    .sortDF Nat.one_lt_two Nat.one_lt_two (VLevel.equiv_refl _)
      (by simpa [VLevel.eval, hv1] using hBkS)
  have ha_ty : HasTypeB InBound8 bud env 2 v0 [A0] a0 (.sort (.param 1)) := by
    simpa [HasTypeB, A0, a0, VExpr.liftN] using
      (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := 2) (v := v0)
        (.zero (Γ := []) (A := A0)))
  have hMot_ty : HasTypeB InBound8 bud env 2 v0 [a0, A0] motA
      (.sort (.imax (.param 1) (.imax .zero (.succ (.param 0))))) := by
    have hA1 : HasTypeB InBound8 bud env 2 v0 [a0, A0] (.bvar 1) (.sort (.param 1)) := by
      simpa [HasTypeB, A0, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := 2) (v := v0)
          (.succ (.zero (Γ := []) (A := A0))))
    have hA2 : HasTypeB InBound8 bud env 2 v0 [.bvar 1, a0, A0] (.bvar 2) (.sort (.param 1)) := by
      simpa [HasTypeB, A0, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := 2) (v := v0)
          (.succ (.succ (.zero (Γ := []) (A := A0)))))
    have ha1 : HasTypeB InBound8 bud env 2 v0 [.bvar 1, a0, A0] (.bvar 1) (.bvar 2) := by
      simpa [HasTypeB, a0, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := 2) (v := v0)
          (.succ (.zero (Γ := [A0]) (A := a0))))
    have hb0 : HasTypeB InBound8 bud env 2 v0 [.bvar 1, a0, A0] (.bvar 0) (.bvar 2) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := 2) (v := v0)
          (.zero (Γ := [a0, A0]) (A := .bvar 1)))
    exact .forallEDF hBk (ibImax H H.inBound_zero hBuS) hA1
      (.forallEDF H.inBound_zero (by simpa [VLevel.eval, hv0] using hBuS) (hMkEq hA2 ha1 hb0)
        (.sortDF Nat.zero_lt_two Nat.zero_lt_two (VLevel.equiv_refl _)
          (by simpa [VLevel.eval, hv0] using hBuS)))
  have hMotU : InBound8 ((VLevel.imax (.param 1) (.imax .zero (.succ (.param 0)))).eval v0) := by
    simp only [VLevel.eval, hv0, hv1]; exact ibImax H hBk (ibImax H H.inBound_zero hBuS)
  have hMin_ty : HasTypeB InBound8 bud env 2 v0 [motA, a0, A0] minA (.sort (.param 0)) := by
    have hA2 : HasTypeB InBound8 bud env 2 v0 [motA, a0, A0] (.bvar 2) (.sort (.param 1)) := by
      simpa [HasTypeB, A0, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := 2) (v := v0)
          (.succ (.succ (.zero (Γ := []) (A := A0)))))
    have ha1 : HasTypeB InBound8 bud env 2 v0 [motA, a0, A0] (.bvar 1) (.bvar 2) := by
      simpa [HasTypeB, a0, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := 2) (v := v0)
          (.succ (.zero (Γ := [A0]) (A := a0))))
    have hm0 : HasTypeB InBound8 bud env 2 v0 [motA, a0, A0] (.bvar 0)
        (.forallE (.bvar 2)
          (.forallE (VExpr.apps (.const vNameEq [.param 1]) [.bvar 3, .bvar 2, .bvar 0])
            (.sort (.param 0)))) := by
      simpa [HasTypeB, motA, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := 2) (v := v0)
          (.zero (Γ := [a0, A0]) (A := motA)))
    have h1 := IsDefEqB.appDF hm0 ha1
    simp only [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst, VExpr.liftN,
      ↓reduceIte] at h1
    simpa [HasTypeB, minA, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst] using
      IsDefEqB.appDF h1 (hMkRefl hA2 ha1)
  have hG4A : HasTypeB InBound8 bud env 2 v0 [minA, motA, a0, A0] (.bvar 3)
      (.sort (.param 1)) := by
    simpa [HasTypeB, A0, VExpr.liftN] using
      (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := 2) (v := v0)
        (.succ (.succ (.succ (.zero (Γ := []) (A := A0))))))
  have hG4a : HasTypeB InBound8 bud env 2 v0 [minA, motA, a0, A0] (.bvar 2) (.bvar 3) := by
    simpa [HasTypeB, a0, VExpr.liftN] using
      (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := 2) (v := v0)
        (.succ (.succ (.zero (Γ := [A0]) (A := a0)))))
  have hG4m : HasTypeB InBound8 bud env 2 v0 [minA, motA, a0, A0] (.bvar 1)
      (.forallE (.bvar 3)
        (.forallE (VExpr.apps (.const vNameEq [.param 1]) [.bvar 4, .bvar 3, .bvar 0])
          (.sort (.param 0)))) := by
    simpa [HasTypeB, motA, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN] using
      (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := 2) (v := v0)
        (.succ (.zero (Γ := [a0, A0]) (A := motA))))
  have hG4min : HasTypeB InBound8 bud env 2 v0 [minA, motA, a0, A0] (.bvar 0)
      (.app (.app (.bvar 1) (.bvar 2))
        (VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 3, .bvar 2])) := by
    simpa [HasTypeB, minA, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN] using
      (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := 2) (v := v0)
        (.zero (Γ := [motA, a0, A0]) (A := minA)))
  let eqAA : VExpr := VExpr.apps (.const vNameEq [.param 1]) [.bvar 3, .bvar 2, .bvar 2]
  have hEqAA_ty : HasTypeB InBound8 bud env 2 v0 [minA, motA, a0, A0] eqAA (.sort .zero) :=
    hMkEq hG4A hG4a hG4a
  have hG5A : HasTypeB InBound8 bud env 2 v0 [eqAA, minA, motA, a0, A0] (.bvar 4)
      (.sort (.param 1)) := by
    simpa [HasTypeB, A0, VExpr.liftN] using
      (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := 2) (v := v0)
        (.succ (.succ (.succ (.succ (.zero (Γ := []) (A := A0)))))))
  have hG5a : HasTypeB InBound8 bud env 2 v0 [eqAA, minA, motA, a0, A0] (.bvar 3) (.bvar 4) := by
    simpa [HasTypeB, a0, VExpr.liftN] using
      (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := 2) (v := v0)
        (.succ (.succ (.succ (.zero (Γ := [A0]) (A := a0))))))
  have hG5m : HasTypeB InBound8 bud env 2 v0 [eqAA, minA, motA, a0, A0] (.bvar 2)
      (.forallE (.bvar 4)
        (.forallE (VExpr.apps (.const vNameEq [.param 1]) [.bvar 5, .bvar 4, .bvar 0])
          (.sort (.param 0)))) := by
    simpa [HasTypeB, motA, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN] using
      (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := 2) (v := v0)
        (.succ (.succ (.zero (Γ := [a0, A0]) (A := motA)))))
  have hG5min : HasTypeB InBound8 bud env 2 v0 [eqAA, minA, motA, a0, A0] (.bvar 1)
      (.app (.app (.bvar 2) (.bvar 3))
        (VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 4, .bvar 3])) := by
    simpa [HasTypeB, minA, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN] using
      (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := 2) (v := v0)
        (.succ (.zero (Γ := [motA, a0, A0]) (A := minA))))
  have hG5h : HasTypeB InBound8 bud env 2 v0 [eqAA, minA, motA, a0, A0] (.bvar 0)
      (VExpr.apps (.const vNameEq [.param 1]) [.bvar 4, .bvar 3, .bvar 3]) := by
    simpa [HasTypeB, eqAA, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN] using
      (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := 2) (v := v0)
        (.zero (Γ := [minA, motA, a0, A0]) (A := eqAA)))
  refine ⟨⟨fun A b h => ?_, fun A b h => ?_⟩, ⟨fun A b h => ?_, fun A b h => ?_⟩⟩
  · injection h with hA hb; subst hA; subst hb
    exact ⟨.succ (.param 1), _, Nat.one_lt_two, by simpa [VLevel.eval, hv1] using hBkS, rfl, hA_ty,
      .lamDF (u := .param 1) hBk ha_ty (.lamDF hMotU hMot_ty (.lamDF (u := .param 0) hBu hMin_ty
        (hMkRec hG4A hG4a hG4m hG4min hG4a (hMkRefl hG4A hG4a))))⟩
  · injection h with hA hb; subst hA; subst hb
    exact ⟨.succ (.param 1), _, Nat.one_lt_two, by simpa [VLevel.eval, hv1] using hBkS, rfl, hA_ty,
      .lamDF (u := .param 1) hBk ha_ty
        (.lamDF hMotU hMot_ty (.lamDF (u := .param 0) hBu hMin_ty hG4min))⟩
  · injection h with hA hb; subst hA; subst hb
    exact ⟨.succ (.param 1), _, Nat.one_lt_two, by simpa [VLevel.eval, hv1] using hBkS, rfl, hA_ty,
      .lamDF (u := .param 1) hBk ha_ty (.lamDF hMotU hMot_ty (.lamDF (u := .param 0) hBu hMin_ty
        (.lamDF (u := .zero) H.inBound_zero hEqAA_ty (hMkRec hG5A hG5a hG5m hG5min hG5a hG5h))))⟩
  · injection h with hA hb; subst hA; subst hb
    have hMa := IsDefEqB.appDF hG5m hG5a
    simp only [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst, VExpr.liftN, ↓reduceIte]
      at hMa
    have hPI : IsDefEqB InBound8 bud env 2 v0 [eqAA, minA, motA, a0, A0]
        (VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 4, .bvar 3]) (.bvar 0)
        (VExpr.apps (.const vNameEq [.param 1]) [.bvar 4, .bvar 3, .bvar 3]) :=
      .proofIrrel (hMkEq hG5A hG5a hG5a) (hMkRefl hG5A hG5a) hG5h
    have hTyEq : IsDefEqB InBound8 bud env 2 v0 [eqAA, minA, motA, a0, A0]
        (.app (.app (.bvar 2) (.bvar 3))
          (VExpr.apps (.const vNameEqRefl [.param 1]) [.bvar 4, .bvar 3]))
        (.app (.app (.bvar 2) (.bvar 3)) (.bvar 0)) (.sort (.param 0)) := by
      simpa [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst] using
        IsDefEqB.appDF hMa hPI
    exact ⟨.succ (.param 1), _, Nat.one_lt_two, by simpa [VLevel.eval, hv1] using hBkS, rfl, hA_ty,
      .lamDF (u := .param 1) hBk ha_ty (.lamDF hMotU hMot_ty (.lamDF (u := .param 0) hBu hMin_ty
        (.lamDF (u := .zero) H.inBound_zero hEqAA_ty (.defeq (u := .param 0) hBu hTyEq hG5min))))⟩

theorem kp_tyEq_eqRec (H : SemHierarchy InBound8) {bud : VBudget} {env : Spec.VEnv}
    (hEqE : GEqEnv env) {U : Nat} {v : Nat → Nat} {u1 u2 l1 l2 : VLevel}
    (hwu1 : u1.WF U) (hwu2 : u2.WF U) (hwl1 : l1.WF U) (hwl2 : l2.WF U)
    (hue : u1.Equiv u2) (hle : l1.Equiv l2)
    (hBuS : InBound8 (u1.eval v + 1)) (hBlS : InBound8 (l1.eval v + 1))
    (hokEq : bud.okConst vNameEq [l1.eval v]) (hokRefl : bud.okConst vNameEqRefl [l1.eval v]) :
    ∃ u, InBound8 (u.eval v) ∧
      IsDefEqB InBound8 bud env U v [] (eqRecTyK.instL [u1, l1]) (eqRecTyK.instL [u2, l2])
        (.sort u) := by
  have hBu : InBound8 (u1.eval v) := H.inBound_down (Nat.le_succ _) hBuS
  have hBl : InBound8 (l1.eval v) := H.inBound_down (Nat.le_succ _) hBlS
  have hEqDF : ∀ Γ, IsDefEqB InBound8 bud env U v Γ (.const vNameEq [l1]) (.const vNameEq [l2])
      (.forallE (.sort l1) (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))) := fun Γ => by
    have h0 : IsDefEqB InBound8 bud env U v Γ (.const vNameEq [l1]) (.const vNameEq [l2])
        (eqIndTyK.instL [l1]) :=
      .constDF hEqE.hcEq rfl rfl (fun _ h => by simp at h; exact h ▸ hwl1)
        (fun _ h => by simp at h; exact h ▸ hwl2) (.cons hle .nil) (by simpa using hokEq)
    simpa [eqIndTyK, VExpr.instL, VLevel.inst] using h0
  have hReflDF : ∀ Γ, IsDefEqB InBound8 bud env U v Γ
      (.const vNameEqRefl [l1]) (.const vNameEqRefl [l2])
      (.forallE (.sort l1) (.forallE (.bvar 0)
        (VExpr.apps (.const vNameEq [l1]) [.bvar 1, .bvar 0, .bvar 0]))) := fun Γ => by
    have h0 : IsDefEqB InBound8 bud env U v Γ
        (.const vNameEqRefl [l1]) (.const vNameEqRefl [l2]) (eqReflTyK.instL [l1]) :=
      .constDF hEqE.hcRefl rfl rfl (fun _ h => by simp at h; exact h ▸ hwl1)
        (fun _ h => by simp at h; exact h ▸ hwl2) (.cons hle .nil) (by simpa using hokRefl)
    simpa [eqReflTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL, VLevel.inst]
      using h0
  have hMkEqDF : ∀ {Γ eA ea eb},
      HasTypeB InBound8 bud env U v Γ eA (.sort l1) →
      HasTypeB InBound8 bud env U v Γ ea eA → HasTypeB InBound8 bud env U v Γ eb eA →
      IsDefEqB InBound8 bud env U v Γ (VExpr.apps (.const vNameEq [l1]) [eA, ea, eb])
        (VExpr.apps (.const vNameEq [l2]) [eA, ea, eb]) (.sort .zero) :=
      fun {Γ eA ea eb} hA ha hb => by
    have h1 := IsDefEqB.appDF (hEqDF Γ) hA
    simp only [VExpr.inst, Nat.lt_irrefl, Nat.zero_add, VExpr.liftN_zero, ↓reduceIte] at h1
    have h2 := IsDefEqB.appDF h1 ha
    simp only [VExpr.inst, VExpr.inst_liftN] at h2
    simpa [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst] using IsDefEqB.appDF h2 hb
  have hMkReflDF : ∀ {Γ eA ea},
      HasTypeB InBound8 bud env U v Γ eA (.sort l1) → HasTypeB InBound8 bud env U v Γ ea eA →
      IsDefEqB InBound8 bud env U v Γ (VExpr.apps (.const vNameEqRefl [l1]) [eA, ea])
        (VExpr.apps (.const vNameEqRefl [l2]) [eA, ea])
        (VExpr.apps (.const vNameEq [l1]) [eA, ea, ea]) := fun {Γ eA ea} hA ha => by
    have h1 := IsDefEqB.appDF (hReflDF Γ) hA
    simp only [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst, Nat.lt_irrefl,
      Nat.reduceLT, Nat.zero_add, VExpr.liftN_zero, ↓reduceIte] at h1
    simpa [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst, Nat.zero_add,
      Nat.reduceAdd, VExpr.liftN_zero, VExpr.inst_liftN] using IsDefEqB.appDF h1 ha
  let mot1 : VExpr := .forallE (.bvar 1)
    (.forallE (VExpr.apps (.const vNameEq [l1]) [.bvar 2, .bvar 1, .bvar 0]) (.sort u1))
  let mot2 : VExpr := .forallE (.bvar 1)
    (.forallE (VExpr.apps (.const vNameEq [l2]) [.bvar 2, .bvar 1, .bvar 0]) (.sort u2))
  let min1 : VExpr := .app (.app (.bvar 0) (.bvar 1))
    (VExpr.apps (.const vNameEqRefl [l1]) [.bvar 2, .bvar 1])
  let min2 : VExpr := .app (.app (.bvar 0) (.bvar 1))
    (VExpr.apps (.const vNameEqRefl [l2]) [.bvar 2, .bvar 1])
  have hA_df : IsDefEqB InBound8 bud env U v [] (.sort l1) (.sort l2) (.sort (.succ l1)) :=
    .sortDF hwl1 hwl2 hle hBlS
  have ha_df : HasTypeB InBound8 bud env U v [.sort l1] (.bvar 0) (.sort l1) := by
    simpa [HasTypeB, VExpr.liftN] using
      (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := U) (v := v)
        (.zero (Γ := []) (A := .sort l1)))
  have hMot_df : IsDefEqB InBound8 bud env U v [.bvar 0, .sort l1] mot1 mot2
      (.sort (.imax l1 (.imax .zero (.succ u1)))) := by
    have hA1 : HasTypeB InBound8 bud env U v [.bvar 0, .sort l1] (.bvar 1) (.sort l1) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := U) (v := v)
          (.succ (.zero (Γ := []) (A := .sort l1))))
    have hA2 : HasTypeB InBound8 bud env U v [.bvar 1, .bvar 0, .sort l1] (.bvar 2) (.sort l1) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := U) (v := v)
          (.succ (.succ (.zero (Γ := []) (A := .sort l1)))))
    have ha1 : HasTypeB InBound8 bud env U v [.bvar 1, .bvar 0, .sort l1] (.bvar 1) (.bvar 2) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := U) (v := v)
          (.succ (.zero (Γ := [.sort l1]) (A := .bvar 0))))
    have hb0 : HasTypeB InBound8 bud env U v [.bvar 1, .bvar 0, .sort l1] (.bvar 0) (.bvar 2) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := U) (v := v)
          (.zero (Γ := [.bvar 0, .sort l1]) (A := .bvar 1)))
    exact .forallEDF hBl (ibImax H H.inBound_zero hBuS) hA1
      (.forallEDF H.inBound_zero hBuS (hMkEqDF hA2 ha1 hb0) (.sortDF hwu1 hwu2 hue hBuS))
  have hMotU : InBound8 ((VLevel.imax l1 (.imax .zero (.succ u1))).eval v) :=
    ibImax H hBl (ibImax H H.inBound_zero hBuS)
  have hMin_df : IsDefEqB InBound8 bud env U v [mot1, .bvar 0, .sort l1] min1 min2 (.sort u1) := by
    have hA2 : HasTypeB InBound8 bud env U v [mot1, .bvar 0, .sort l1] (.bvar 2) (.sort l1) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := U) (v := v)
          (.succ (.succ (.zero (Γ := []) (A := .sort l1)))))
    have ha1 : HasTypeB InBound8 bud env U v [mot1, .bvar 0, .sort l1] (.bvar 1) (.bvar 2) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := U) (v := v)
          (.succ (.zero (Γ := [.sort l1]) (A := .bvar 0))))
    have hm0 : HasTypeB InBound8 bud env U v [mot1, .bvar 0, .sort l1] (.bvar 0)
        (.forallE (.bvar 2)
          (.forallE (VExpr.apps (.const vNameEq [l1]) [.bvar 3, .bvar 2, .bvar 0])
            (.sort u1))) := by
      simpa [HasTypeB, mot1, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := U) (v := v)
          (.zero (Γ := [.bvar 0, .sort l1]) (A := mot1)))
    have h1 := IsDefEqB.appDF hm0 ha1
    simp only [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst, VExpr.liftN, ↓reduceIte]
      at h1
    simpa [min1, min2, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst] using
      IsDefEqB.appDF h1 (hMkReflDF hA2 ha1)
  have hTail : IsDefEqB InBound8 bud env U v [min1, mot1, .bvar 0, .sort l1]
      (.forallE (.bvar 3)
        (.forallE (VExpr.apps (.const vNameEq [l1]) [.bvar 4, .bvar 3, .bvar 0])
          (.app (.app (.bvar 3) (.bvar 1)) (.bvar 0))))
      (.forallE (.bvar 3)
        (.forallE (VExpr.apps (.const vNameEq [l2]) [.bvar 4, .bvar 3, .bvar 0])
          (.app (.app (.bvar 3) (.bvar 1)) (.bvar 0))))
      (.sort (.imax l1 (.imax .zero u1))) := by
    have hA3 : HasTypeB InBound8 bud env U v [min1, mot1, .bvar 0, .sort l1]
        (.bvar 3) (.sort l1) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := U) (v := v)
          (.succ (.succ (.succ (.zero (Γ := []) (A := .sort l1))))))
    let Γ5 := .bvar 3 :: min1 :: mot1 :: .bvar 0 :: [.sort l1]
    have hA4 : HasTypeB InBound8 bud env U v Γ5 (.bvar 4) (.sort l1) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := U) (v := v)
          (.succ (.succ (.succ (.succ (.zero (Γ := []) (A := .sort l1)))))))
    have ha3 : HasTypeB InBound8 bud env U v Γ5 (.bvar 3) (.bvar 4) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := U) (v := v)
          (.succ (.succ (.succ (.zero (Γ := [.sort l1]) (A := .bvar 0))))))
    have hb0 : HasTypeB InBound8 bud env U v Γ5 (.bvar 0) (.bvar 4) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := U) (v := v)
          (.zero (Γ := [min1, mot1, .bvar 0, .sort l1]) (A := .bvar 3)))
    let eq5 := VExpr.apps (.const vNameEq [l1]) [.bvar 4, .bvar 3, .bvar 0]
    let Γ6 := eq5 :: Γ5
    have hm3 : HasTypeB InBound8 bud env U v Γ6 (.bvar 3)
        (.forallE (.bvar 5)
          (.forallE (VExpr.apps (.const vNameEq [l1]) [.bvar 6, .bvar 5, .bvar 0])
            (.sort u1))) := by
      have h0 : HasTypeB InBound8 bud env U v Γ6 (.bvar 3)
          ((((mot1.liftN 1 0).liftN 1 0).liftN 1 0).liftN 1 0) :=
        IsDefEqB.bvar (.succ (.succ (.succ .zero)))
      simpa [HasTypeB, mot1, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN] using h0
    have hb1 : HasTypeB InBound8 bud env U v Γ6 (.bvar 1) (.bvar 5) := by
      simpa [HasTypeB, Γ6, Γ5, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := U) (v := v)
          (.succ (.zero (Γ := [min1, mot1, .bvar 0, .sort l1]) (A := .bvar 3))))
    have hh0 : HasTypeB InBound8 bud env U v Γ6 (.bvar 0)
        (VExpr.apps (.const vNameEq [l1]) [.bvar 5, .bvar 4, .bvar 1]) := by
      have h0 : HasTypeB InBound8 bud env U v Γ6 (.bvar 0) (eq5.liftN 1 0) :=
        IsDefEqB.bvar .zero
      simpa [HasTypeB, eq5, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN] using h0
    have h1 := IsDefEqB.appDF hm3 hb1
    simp only [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst, VExpr.liftN,
      ↓reduceIte] at h1
    have h2 : HasTypeB InBound8 bud env U v Γ6 (.app (.app (.bvar 3) (.bvar 1)) (.bvar 0))
        (.sort u1) := by
      simpa [HasTypeB, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst] using
        IsDefEqB.appDF h1 hh0
    exact .forallEDF hBl (inBound_imax H (hB0 H v) hBu) hA3
      (.forallEDF (hB0 H v) hBu (hMkEqDF hA4 ha3 hb0) h2)
  have hT0 := inBound_imax H hBl (inBound_imax H (hB0 H v) hBu)
  have hT1 := inBound_imax H hBu hT0
  have hT2 := inBound_imax H hMotU hT1
  have hT3 := inBound_imax H hBl hT2
  refine ⟨_, inBound_imax H (show InBound8 ((VLevel.succ l1).eval v) from hBlS) hT3, ?_⟩
  simpa [eqRecTyK, mot1, mot2, min1, min2, VExpr.apps, List.foldl_cons, List.foldl_nil,
    VExpr.instL, VLevel.inst] using
    IsDefEqB.forallEDF hBlS hT3 hA_df
      (.forallEDF hBl hT2 ha_df (.forallEDF hMotU hT1 hMot_df (.forallEDF hBu hT0 hMin_df hTail)))

theorem kp_hasTypeB_natToU64 (H : SemHierarchy InBound8) {bud : VBudget} {env : Spec.VEnv}
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {e : VExpr}
    (hWpE : GWpEnv bud env kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap)
    (h : HasTypeB InBound8 bud env U v Γ e (.const vNameNat [])) :
    HasTypeB InBound8 bud env U v Γ e (.const vNameUInt64W []) :=
  .defeq (u := .succ .zero) H.inBound_one
    (IsDefEqB.symm (.extra (ls := []) hWpE.hdU rfl (fun _ hm => nomatch hm) hWpE.hokDU)) h

theorem kp_hasTypeB_vSymExpr {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    (hWpE : GWpEnv bud env kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap)
    (Γ : List VExpr) (n : Nat) :
    HasTypeB InBound8 bud env U v Γ (vSymExpr n) (.const vNameString []) := by
  have hC : HasTypeB InBound8 bud env U v Γ (.const vNameStringMk [])
      (.forallE (.const vNameNat []) (.const vNameString [])) :=
    .constDF hWpE.hStr.hcC rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hWpE.hStr.hokC
  simpa [HasTypeB, vSymExpr, VExpr.inst] using
    IsDefEqB.appDF hC (hasTypeB_trNatLit bud env U v hWpE Γ n)

theorem kp_hasTypeB_vBAExpr {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    (hWpE : GWpEnv bud env kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap)
    (Γ : List VExpr) (n : Nat) :
    HasTypeB InBound8 bud env U v Γ (vBAExpr n) (.const vNameByteArray []) := by
  have hC : HasTypeB InBound8 bud env U v Γ (.const vNameByteArrayMk [])
      (.forallE (.const vNameNat []) (.const vNameByteArray [])) :=
    .constDF hWpE.hBA.hcC rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hWpE.hBA.hokC
  simpa [HasTypeB, vBAExpr, VExpr.inst] using
    IsDefEqB.appDF hC (hasTypeB_trNatLit bud env U v hWpE Γ n)

theorem kp_hasTypeB_wpApp {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    {Γ : List VExpr} {es eb0 eb1 ew : VExpr}
    (hWpE : GWpEnv bud env kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap)
    (hs : HasTypeB InBound8 bud env U v Γ es (.const vNameString []))
    (hb0 : HasTypeB InBound8 bud env U v Γ eb0 (.const vNameByteArray []))
    (hb1 : HasTypeB InBound8 bud env U v Γ eb1 (.const vNameByteArray []))
    (hw : HasTypeB InBound8 bud env U v Γ ew (.const vNameUInt64W [])) :
    HasTypeB InBound8 bud env U v Γ (VExpr.apps (.const vNameNativeBinWp []) [es, eb0, eb1, ew])
      (.sort .zero) := by
  have hWp : HasTypeB InBound8 bud env U v Γ (.const vNameNativeBinWp []) wpIndTyK :=
    .constDF hWpE.hcWp rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hWpE.hokWp
  have h1 := IsDefEqB.appDF hWp hs
  have h2 := IsDefEqB.appDF h1 hb0
  have h3 := IsDefEqB.appDF h2 hb1
  simpa [HasTypeB, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst] using
    IsDefEqB.appDF h3 hw

theorem kp_lam_wp (H : SemHierarchy InBound8) {bud : VBudget} {env : Spec.VEnv}
    (hWpE : GWpEnv bud env kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap)
    {k : Nat} (hBkS : InBound8 (k + 1)) (hokRec : bud.okConst vNameNativeBinWp.mkRec [k]) :
    let v0 : Nat → Nat := fun i => ([k] : List Nat).getD i 0
    (let df := wpIotaDfK kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap
     (∀ A b, df.lhs = .lam A b → ∃ u B, u.WF df.uvars ∧ InBound8 (u.eval v0) ∧
       df.type = .forallE A B ∧ HasTypeB InBound8 bud env df.uvars v0 [] A (.sort u) ∧
       HasTypeB InBound8 bud env df.uvars v0 [A] b B) ∧
     (∀ A b, df.rhs = .lam A b → ∃ u B, u.WF df.uvars ∧ InBound8 (u.eval v0) ∧
       df.type = .forallE A B ∧ HasTypeB InBound8 bud env df.uvars v0 [] A (.sort u) ∧
       HasTypeB InBound8 bud env df.uvars v0 [A] b B)) ∧
    (let df := wpKDfK kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap
     (∀ A b, df.lhs = .lam A b → ∃ u B, u.WF df.uvars ∧ InBound8 (u.eval v0) ∧
       df.type = .forallE A B ∧ HasTypeB InBound8 bud env df.uvars v0 [] A (.sort u) ∧
       HasTypeB InBound8 bud env df.uvars v0 [A] b B) ∧
     (∀ A b, df.rhs = .lam A b → ∃ u B, u.WF df.uvars ∧ InBound8 (u.eval v0) ∧
       df.type = .forallE A B ∧ HasTypeB InBound8 bud env df.uvars v0 [] A (.sort u) ∧
       HasTypeB InBound8 bud env df.uvars v0 [A] b B)) := by
  let v0 : Nat → Nat := fun i => ([k] : List Nat).getD i 0
  have hv0 : v0 0 = k := rfl
  have hBk : InBound8 k := H.inBound_down (Nat.le_succ k) hBkS
  have hStr : ∀ Γ, HasTypeB InBound8 bud env 1 v0 Γ (.const vNameString []) (.sort (.succ .zero)) :=
    fun _ => .constDF hWpE.hStr.hcT rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
      hWpE.hStr.hokT
  have hBA : ∀ Γ, HasTypeB InBound8 bud env 1 v0 Γ
      (.const vNameByteArray []) (.sort (.succ .zero)) :=
    fun _ => .constDF hWpE.hBA.hcT rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
      hWpE.hBA.hokT
  have hU64 : ∀ Γ, HasTypeB InBound8 bud env 1 v0 Γ
      (.const vNameUInt64W []) (.sort (.succ .zero)) :=
    fun _ => .constDF hWpE.hcU rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hWpE.hokU
  have hCtor : ∀ Γ, HasTypeB InBound8 bud env 1 v0 Γ (.const vNameNativeBinWpCtor [])
      (wpCtorTyK kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap) := fun Γ => by
    simpa [HasTypeB, wpCtorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL,
      vSymExpr_instL, vBAExpr_instL, trNatLit_instL] using
      (IsDefEqB.constDF (InBound := InBound8) (bud := bud) (env := env) (U := 1) (v := v0)
        (Γ := Γ) (ls1 := []) (ls2 := []) hWpE.hcCtor rfl rfl
        (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hWpE.hokCtor)
  have hRecC : ∀ Γ, HasTypeB InBound8 bud env 1 v0 Γ (.const vNameNativeBinWp.mkRec [.param 0])
      (wpRecTyK kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap) := fun Γ => by
    have h0 : HasTypeB InBound8 bud env 1 v0 Γ (.const vNameNativeBinWp.mkRec [.param 0])
        ((wpRecTyK kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap).instL [.param 0]) :=
      .constDF hWpE.hcRec rfl rfl (fun l hl => by simp at hl; subst hl; exact Nat.zero_lt_one)
        (fun l hl => by simp at hl; subst hl; exact Nat.zero_lt_one)
        (.cons (VLevel.equiv_refl _) .nil) (by simpa [VLevel.eval, hv0] using hokRec)
    simpa [HasTypeB, wpRecTyK, wpMotTyK, wpMinorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil,
      VExpr.instL, VLevel.inst, vSymExpr_instL, vBAExpr_instL, trNatLit_instL] using h0
  have hWpA_ty : ∀ Γ, HasTypeB InBound8 bud env 1 v0 Γ
      (wpCtorTyK kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap) (.sort .zero) :=
    fun Γ => kp_hasTypeB_wpApp hWpE (kp_hasTypeB_vSymExpr hWpE Γ kissatSymNat)
      (kp_hasTypeB_vBAExpr hWpE Γ kissatUnsatProgNat)
      (kp_hasTypeB_vBAExpr hWpE Γ kissatFuelNat)
      (kp_hasTypeB_natToU64 H hWpE (hasTypeB_trNatLit bud env 1 v0 hWpE Γ kissatWorkCap))
  have hMot : HasTypeB InBound8 bud env 1 v0 [] wpMotTyK
      (.sort (.imax (.succ .zero) (.imax (.succ .zero) (.imax (.succ .zero)
        (.imax (.succ .zero) (.imax .zero (.succ (.param 0)))))))) := by
    let Γ4 : List VExpr := [.const vNameUInt64W [], .const vNameByteArray [],
      .const vNameByteArray [], .const vNameString []]
    have hb3 : HasTypeB InBound8 bud env 1 v0 Γ4 (.bvar 3) (.const vNameString []) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := 1) (v := v0)
          (.succ (.succ (.succ (.zero (Γ := []) (A := .const vNameString []))))))
    have hb2 : HasTypeB InBound8 bud env 1 v0 Γ4 (.bvar 2) (.const vNameByteArray []) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := 1) (v := v0)
          (.succ (.succ (.zero (Γ := [.const vNameString []]) (A := .const vNameByteArray [])))))
    have hb1 : HasTypeB InBound8 bud env 1 v0 Γ4 (.bvar 1) (.const vNameByteArray []) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := 1) (v := v0)
          (.succ (.zero (Γ := [.const vNameByteArray [], .const vNameString []])
            (A := .const vNameByteArray []))))
    have hb0 : HasTypeB InBound8 bud env 1 v0 Γ4 (.bvar 0) (.const vNameUInt64W []) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := 1) (v := v0)
          (.zero (Γ := [.const vNameByteArray [], .const vNameByteArray [], .const vNameString []])
            (A := .const vNameUInt64W [])))
    have hI0 : InBound8 ((VLevel.imax .zero (.succ (.param 0))).eval v0) := by
      simp only [VLevel.eval, hv0]; exact ibImax H H.inBound_zero hBkS
    have hI1 : InBound8 ((VLevel.imax (.succ .zero) (.imax .zero (.succ (.param 0)))).eval v0) :=
      ibImax H H.inBound_one hI0
    have hI2 : InBound8 ((VLevel.imax (.succ .zero)
        (.imax (.succ .zero) (.imax .zero (.succ (.param 0))))).eval v0) :=
      ibImax H H.inBound_one hI1
    have hI3 : InBound8 ((VLevel.imax (.succ .zero) (.imax (.succ .zero)
        (.imax (.succ .zero) (.imax .zero (.succ (.param 0)))))).eval v0) :=
      ibImax H H.inBound_one hI2
    exact .forallEDF H.inBound_one hI3 (hStr _)
      (.forallEDF H.inBound_one hI2 (hBA _)
        (.forallEDF H.inBound_one hI1 (hBA _)
          (.forallEDF H.inBound_one hI0 (hU64 _)
            (.forallEDF H.inBound_zero (by simpa [VLevel.eval, hv0] using hBkS)
              (kp_hasTypeB_wpApp hWpE hb3 hb2 hb1 hb0)
              (.sortDF Nat.zero_lt_one Nat.zero_lt_one (VLevel.equiv_refl _)
                (by simpa [VLevel.eval, hv0] using hBkS))))))
  have hMotU : InBound8 ((VLevel.imax (.succ .zero) (.imax (.succ .zero) (.imax (.succ .zero)
      (.imax (.succ .zero) (.imax .zero (.succ (.param 0))))))).eval v0) := by
    simp only [VLevel.eval, hv0]
    exact ibImax H H.inBound_one (ibImax H H.inBound_one
      (ibImax H H.inBound_one (ibImax H H.inBound_one (ibImax H H.inBound_zero hBkS))))
  have hMotApp : ∀ {Γ im ep},
      HasTypeB InBound8 bud env 1 v0 Γ (.bvar im) wpMotTyK →
      HasTypeB InBound8 bud env 1 v0 Γ ep
        (wpCtorTyK kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap) →
      HasTypeB InBound8 bud env 1 v0 Γ
        (VExpr.apps (.bvar im) [vSymExpr kissatSymNat, vBAExpr kissatUnsatProgNat,
          vBAExpr kissatFuelNat, trNatLit kissatWorkCap, ep]) (.sort (.param 0)) :=
      fun {Γ im ep} hm hp => by
    have h1 := IsDefEqB.appDF hm (kp_hasTypeB_vSymExpr hWpE Γ kissatSymNat)
    simp only [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst, Nat.lt_irrefl,
      Nat.reduceLT, Nat.reduceAdd, vSymExpr_liftN, ↓reduceIte] at h1
    have h2 := IsDefEqB.appDF h1 (kp_hasTypeB_vBAExpr hWpE Γ kissatUnsatProgNat)
    simp only [VExpr.inst, Nat.lt_irrefl, Nat.reduceLT, Nat.reduceAdd,
      vSymExpr_inst, vBAExpr_liftN, ↓reduceIte] at h2
    have h3 := IsDefEqB.appDF h2 (kp_hasTypeB_vBAExpr hWpE Γ kissatFuelNat)
    simp only [VExpr.inst, Nat.lt_irrefl, Nat.reduceLT, Nat.reduceAdd,
      vSymExpr_inst, vBAExpr_inst, vBAExpr_liftN, ↓reduceIte] at h3
    have h4 := IsDefEqB.appDF h3
      (kp_hasTypeB_natToU64 H hWpE (hasTypeB_trNatLit bud env 1 v0 hWpE Γ kissatWorkCap))
    simp only [VExpr.inst, Nat.lt_irrefl, vSymExpr_inst, vBAExpr_inst, trNatLit_liftN,
      ↓reduceIte] at h4
    have h5 := IsDefEqB.appDF h4
      (by simpa [HasTypeB, wpCtorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil] using hp)
    simpa [HasTypeB, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst] using h5
  have hRecApp : ∀ {Γ im imin ep},
      HasTypeB InBound8 bud env 1 v0 Γ (.bvar im) wpMotTyK →
      HasTypeB InBound8 bud env 1 v0 Γ (.bvar imin)
        (VExpr.apps (.bvar im) [vSymExpr kissatSymNat, vBAExpr kissatUnsatProgNat,
          vBAExpr kissatFuelNat, trNatLit kissatWorkCap, .const vNameNativeBinWpCtor []]) →
      HasTypeB InBound8 bud env 1 v0 Γ ep
        (wpCtorTyK kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap) →
      HasTypeB InBound8 bud env 1 v0 Γ
        (VExpr.apps (.const vNameNativeBinWp.mkRec [.param 0])
          [.bvar im, .bvar imin, vSymExpr kissatSymNat, vBAExpr kissatUnsatProgNat,
           vBAExpr kissatFuelNat, trNatLit kissatWorkCap, ep])
        (VExpr.apps (.bvar im) [vSymExpr kissatSymNat, vBAExpr kissatUnsatProgNat,
          vBAExpr kissatFuelNat, trNatLit kissatWorkCap, ep]) :=
      fun {Γ im imin ep} hm hmin hp => by
    have h1 := IsDefEqB.appDF (hRecC Γ) hm
    simp only [wpMinorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst, VExpr.liftN,
      Nat.zero_le, Nat.lt_irrefl, Nat.reduceLT, Nat.reduceAdd, Nat.add_zero,
      vSymExpr_inst, vBAExpr_inst, trNatLit_inst, ↓reduceIte] at h1
    have h2 := IsDefEqB.appDF h1
      (by simpa [HasTypeB, VExpr.apps, List.foldl_cons, List.foldl_nil] using hmin)
    simp only [VExpr.inst, Nat.reduceLT, Nat.reduceAdd, na_lt5, na_eq5, na_sub5,
      ↓reduceIte, Nat.add_assoc] at h2
    have h3 := IsDefEqB.appDF h2 (kp_hasTypeB_vSymExpr hWpE Γ kissatSymNat)
    simp only [VExpr.inst, Nat.lt_irrefl, Nat.reduceLT, Nat.reduceAdd, na_lt4, na_eq4, na_sub4,
      vSymExpr_liftN, ↓reduceIte] at h3
    have h4 := IsDefEqB.appDF h3 (kp_hasTypeB_vBAExpr hWpE Γ kissatUnsatProgNat)
    simp only [VExpr.inst, Nat.lt_irrefl, Nat.reduceLT, Nat.reduceAdd, na_lt3, na_eq3, na_sub3,
      vSymExpr_inst, vBAExpr_liftN, ↓reduceIte] at h4
    have h5 := IsDefEqB.appDF h4 (kp_hasTypeB_vBAExpr hWpE Γ kissatFuelNat)
    simp only [VExpr.inst, Nat.lt_irrefl, Nat.reduceLT, Nat.reduceAdd, na_lt2, na_eq2, na_sub2,
      vSymExpr_inst, vBAExpr_inst, vBAExpr_liftN, ↓reduceIte] at h5
    have h6 := IsDefEqB.appDF h5
      (kp_hasTypeB_natToU64 H hWpE (hasTypeB_trNatLit bud env 1 v0 hWpE Γ kissatWorkCap))
    simp only [VExpr.inst, Nat.lt_irrefl, Nat.reduceLT, Nat.reduceAdd, na_lt1, na_eq1, na_sub1,
      vSymExpr_inst, vBAExpr_inst, trNatLit_liftN, ↓reduceIte] at h6
    have h7 := IsDefEqB.appDF h6
      (by simpa [HasTypeB, wpCtorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil] using hp)
    simpa [HasTypeB, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst, VExpr.liftN,
      VExpr.liftN_zero, Nat.zero_le, Nat.lt_irrefl, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub,
      Nat.reduceAdd, Nat.add_zero, na_lt0, na_eq0, na_sub1, vSymExpr_inst, vBAExpr_inst,
      trNatLit_inst, ↓reduceIte] using h7
  let minA : VExpr := wpMinorTyK kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap
  let wpA : VExpr := wpCtorTyK kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap
  have hG1m : HasTypeB InBound8 bud env 1 v0 [wpMotTyK] (.bvar 0) wpMotTyK := by
    simpa [HasTypeB, wpMotTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN] using
      (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := 1) (v := v0)
        (.zero (Γ := []) (A := wpMotTyK)))
  have hMin_ty : HasTypeB InBound8 bud env 1 v0 [wpMotTyK] minA (.sort (.param 0)) :=
    hMotApp hG1m (hCtor _)
  have hG2m : HasTypeB InBound8 bud env 1 v0 [minA, wpMotTyK] (.bvar 1) wpMotTyK := by
    simpa [HasTypeB, wpMotTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN] using
      (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := 1) (v := v0)
        (.succ (.zero (Γ := []) (A := wpMotTyK))))
  have hG2min : HasTypeB InBound8 bud env 1 v0 [minA, wpMotTyK] (.bvar 0)
      (VExpr.apps (.bvar 1) [vSymExpr kissatSymNat, vBAExpr kissatUnsatProgNat,
        vBAExpr kissatFuelNat, trNatLit kissatWorkCap, .const vNameNativeBinWpCtor []]) := by
    simpa [HasTypeB, minA, wpMinorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil,
      VExpr.liftN, vSymExpr_liftN, vBAExpr_liftN, trNatLit_liftN] using
      (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := 1) (v := v0)
        (.zero (Γ := [wpMotTyK]) (A := minA)))
  have hG3m : HasTypeB InBound8 bud env 1 v0 [wpA, minA, wpMotTyK] (.bvar 2) wpMotTyK := by
    simpa [HasTypeB, wpMotTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN] using
      (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := 1) (v := v0)
        (.succ (.succ (.zero (Γ := []) (A := wpMotTyK)))))
  have hG3min : HasTypeB InBound8 bud env 1 v0 [wpA, minA, wpMotTyK] (.bvar 1)
      (VExpr.apps (.bvar 2) [vSymExpr kissatSymNat, vBAExpr kissatUnsatProgNat,
        vBAExpr kissatFuelNat, trNatLit kissatWorkCap, .const vNameNativeBinWpCtor []]) := by
    simpa [HasTypeB, minA, wpMinorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil,
      VExpr.liftN, vSymExpr_liftN, vBAExpr_liftN, trNatLit_liftN] using
      (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := 1) (v := v0)
        (.succ (.zero (Γ := [wpMotTyK]) (A := minA))))
  have hG3p : HasTypeB InBound8 bud env 1 v0 [wpA, minA, wpMotTyK] (.bvar 0) wpA := by
    simpa [HasTypeB, wpA, wpCtorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil,
      VExpr.liftN, vSymExpr_liftN, vBAExpr_liftN, trNatLit_liftN] using
      (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := 1) (v := v0)
        (.zero (Γ := [minA, wpMotTyK]) (A := wpA)))
  let uMot : VLevel := .imax (.succ .zero) (.imax (.succ .zero) (.imax (.succ .zero)
    (.imax (.succ .zero) (.imax .zero (.succ (.param 0))))))
  have huMotWF : uMot.WF 1 := ⟨trivial, trivial, trivial, trivial, trivial, Nat.zero_lt_one⟩
  refine ⟨⟨fun A b h => ?_, fun A b h => ?_⟩, ⟨fun A b h => ?_, fun A b h => ?_⟩⟩
  · injection h with hA hb; subst hA; subst hb
    exact ⟨uMot, _, huMotWF, hMotU, rfl, hMot,
      .lamDF (u := .param 0) hBk hMin_ty (hRecApp hG2m hG2min (hCtor _))⟩
  · injection h with hA hb; subst hA; subst hb
    exact ⟨uMot, _, huMotWF, hMotU, rfl, hMot, .lamDF (u := .param 0) hBk hMin_ty hG2min⟩
  · injection h with hA hb; subst hA; subst hb
    exact ⟨uMot, _, huMotWF, hMotU, rfl, hMot,
      .lamDF (u := .param 0) hBk hMin_ty
        (.lamDF (u := .zero) H.inBound_zero (hWpA_ty _) (hRecApp hG3m hG3min hG3p))⟩
  · injection h with hA hb; subst hA; subst hb
    have h1 := IsDefEqB.appDF hG3m (kp_hasTypeB_vSymExpr hWpE _ kissatSymNat)
    simp only [wpMotTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst, Nat.lt_irrefl,
      Nat.reduceLT, Nat.reduceAdd, vSymExpr_liftN, ↓reduceIte] at h1
    have h2 := IsDefEqB.appDF h1 (kp_hasTypeB_vBAExpr hWpE _ kissatUnsatProgNat)
    simp only [VExpr.inst, Nat.lt_irrefl, Nat.reduceLT, Nat.reduceAdd,
      vSymExpr_inst, vBAExpr_liftN, ↓reduceIte] at h2
    have h3 := IsDefEqB.appDF h2 (kp_hasTypeB_vBAExpr hWpE _ kissatFuelNat)
    simp only [VExpr.inst, Nat.lt_irrefl, Nat.reduceLT, Nat.reduceAdd,
      vSymExpr_inst, vBAExpr_inst, vBAExpr_liftN, ↓reduceIte] at h3
    have h4 := IsDefEqB.appDF h3
      (kp_hasTypeB_natToU64 H hWpE (hasTypeB_trNatLit bud env 1 v0 hWpE _ kissatWorkCap))
    simp only [VExpr.inst, Nat.lt_irrefl, vSymExpr_inst, vBAExpr_inst, trNatLit_liftN,
      ↓reduceIte] at h4
    have hPI : IsDefEqB InBound8 bud env 1 v0 [wpA, minA, wpMotTyK]
        (.const vNameNativeBinWpCtor []) (.bvar 0) wpA :=
      .proofIrrel (hWpA_ty _) (hCtor _) hG3p
    have hTyEq : IsDefEqB InBound8 bud env 1 v0 [wpA, minA, wpMotTyK]
        (VExpr.apps (.bvar 2) [vSymExpr kissatSymNat, vBAExpr kissatUnsatProgNat,
          vBAExpr kissatFuelNat, trNatLit kissatWorkCap, .const vNameNativeBinWpCtor []])
        (VExpr.apps (.bvar 2) [vSymExpr kissatSymNat, vBAExpr kissatUnsatProgNat,
          vBAExpr kissatFuelNat, trNatLit kissatWorkCap, .bvar 0]) (.sort (.param 0)) := by
      simpa [wpMotTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst] using
        IsDefEqB.appDF h4 hPI
    exact ⟨uMot, _, huMotWF, hMotU, rfl, hMot,
      .lamDF (u := .param 0) hBk hMin_ty
        (.lamDF (u := .zero) H.inBound_zero (hWpA_ty _) (.defeq (u := .param 0) hBk hTyEq hG3min))⟩

theorem kp_tyEq_wpRec (H : SemHierarchy InBound8) {bud : VBudget} {env : Spec.VEnv}
    (hWpE : GWpEnv bud env kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap)
    {U : Nat} {v : Nat → Nat} {l1 l2 : VLevel}
    (hw1 : l1.WF U) (hw2 : l2.WF U) (hle : l1.Equiv l2) (hBlS : InBound8 (l1.eval v + 1)) :
    ∃ u, InBound8 (u.eval v) ∧
      IsDefEqB InBound8 bud env U v []
        ((wpRecTyK kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap).instL [l1])
        ((wpRecTyK kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap).instL [l2])
        (.sort u) := by
  have hBl : InBound8 (l1.eval v) := H.inBound_down (Nat.le_succ _) hBlS
  have hStr : ∀ Γ, HasTypeB InBound8 bud env U v Γ (.const vNameString []) (.sort (.succ .zero)) :=
    fun _ => .constDF hWpE.hStr.hcT rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
      hWpE.hStr.hokT
  have hBA : ∀ Γ, HasTypeB InBound8 bud env U v Γ
      (.const vNameByteArray []) (.sort (.succ .zero)) :=
    fun _ => .constDF hWpE.hBA.hcT rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
      hWpE.hBA.hokT
  have hU64 : ∀ Γ, HasTypeB InBound8 bud env U v Γ
      (.const vNameUInt64W []) (.sort (.succ .zero)) :=
    fun _ => .constDF hWpE.hcU rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hWpE.hokU
  have hCtor : ∀ Γ, HasTypeB InBound8 bud env U v Γ (.const vNameNativeBinWpCtor [])
      (wpCtorTyK kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap) := fun Γ => by
    simpa [HasTypeB, wpCtorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL,
      vSymExpr_instL, vBAExpr_instL, trNatLit_instL] using
      (IsDefEqB.constDF (InBound := InBound8) (bud := bud) (env := env) (U := U) (v := v)
        (Γ := Γ) (ls1 := []) (ls2 := []) hWpE.hcCtor rfl rfl
        (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hWpE.hokCtor)
  let mot1 : VExpr := wpMotTyK.instL [l1]
  let mot2 : VExpr := wpMotTyK.instL [l2]
  let min1 : VExpr := wpMinorTyK kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap
  have hMot : IsDefEqB InBound8 bud env U v [] mot1 mot2
      (.sort (.imax (.succ .zero) (.imax (.succ .zero) (.imax (.succ .zero)
        (.imax (.succ .zero) (.imax .zero (.succ l1))))))) := by
    let Γ4 : List VExpr := [.const vNameUInt64W [], .const vNameByteArray [],
      .const vNameByteArray [], .const vNameString []]
    have hb3 : HasTypeB InBound8 bud env U v Γ4 (.bvar 3) (.const vNameString []) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := U) (v := v)
          (.succ (.succ (.succ (.zero (Γ := []) (A := .const vNameString []))))))
    have hb2 : HasTypeB InBound8 bud env U v Γ4 (.bvar 2) (.const vNameByteArray []) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := U) (v := v)
          (.succ (.succ (.zero (Γ := [.const vNameString []]) (A := .const vNameByteArray [])))))
    have hb1 : HasTypeB InBound8 bud env U v Γ4 (.bvar 1) (.const vNameByteArray []) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := U) (v := v)
          (.succ (.zero (Γ := [.const vNameByteArray [], .const vNameString []])
            (A := .const vNameByteArray []))))
    have hb0 : HasTypeB InBound8 bud env U v Γ4 (.bvar 0) (.const vNameUInt64W []) := by
      simpa [HasTypeB, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := U) (v := v)
          (.zero (Γ := [.const vNameByteArray [], .const vNameByteArray [], .const vNameString []])
            (A := .const vNameUInt64W [])))
    have hI0 := inBound_imax H (hB0 H v) (show InBound8 ((VLevel.succ l1).eval v) from hBlS)
    have hI1 := inBound_imax H (hB1 H v) hI0
    have hI2 := inBound_imax H (hB1 H v) hI1
    have hI3 := inBound_imax H (hB1 H v) hI2
    simpa [mot1, mot2, wpMotTyK, VExpr.apps, List.foldl_cons, List.foldl_nil,
      VExpr.instL, VLevel.inst] using
      IsDefEqB.forallEDF (hB1 H v) hI3 (hStr _)
        (.forallEDF (hB1 H v) hI2 (hBA _)
          (.forallEDF (hB1 H v) hI1 (hBA _)
            (.forallEDF (hB1 H v) hI0 (hU64 _)
              (.forallEDF (hB0 H v) hBlS (kp_hasTypeB_wpApp hWpE hb3 hb2 hb1 hb0)
                (.sortDF hw1 hw2 hle hBlS)))))
  have hMotU : InBound8 ((VLevel.imax (.succ .zero) (.imax (.succ .zero) (.imax (.succ .zero)
      (.imax (.succ .zero) (.imax .zero (.succ l1)))))).eval v) :=
    inBound_imax H (hB1 H v) (inBound_imax H (hB1 H v)
      (inBound_imax H (hB1 H v) (inBound_imax H (hB1 H v)
        (inBound_imax H (hB0 H v) (show InBound8 ((VLevel.succ l1).eval v) from hBlS)))))
  have hMin : HasTypeB InBound8 bud env U v [mot1] min1 (.sort l1) := by
    have hm0 : HasTypeB InBound8 bud env U v [mot1] (.bvar 0) mot1 := by
      simpa [HasTypeB, mot1, wpMotTyK, VExpr.apps, List.foldl_cons, List.foldl_nil,
        VExpr.instL, VLevel.inst, VExpr.liftN] using
        (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := U) (v := v)
          (.zero (Γ := []) (A := mot1)))
    have h1 := IsDefEqB.appDF hm0 (kp_hasTypeB_vSymExpr hWpE _ kissatSymNat)
    simp only [mot1, wpMotTyK, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL,
      VLevel.inst, VExpr.inst, Nat.lt_irrefl, Nat.reduceLT, Nat.reduceAdd,
      vSymExpr_liftN, ↓reduceIte] at h1
    have h2 := IsDefEqB.appDF h1 (kp_hasTypeB_vBAExpr hWpE _ kissatUnsatProgNat)
    simp only [VExpr.inst, Nat.lt_irrefl, Nat.reduceLT, Nat.reduceAdd,
      vSymExpr_inst, vBAExpr_liftN, ↓reduceIte] at h2
    have h3 := IsDefEqB.appDF h2 (kp_hasTypeB_vBAExpr hWpE _ kissatFuelNat)
    simp only [VExpr.inst, Nat.lt_irrefl, Nat.reduceLT, Nat.reduceAdd,
      vSymExpr_inst, vBAExpr_inst, vBAExpr_liftN, ↓reduceIte] at h3
    have h4 := IsDefEqB.appDF h3
      (kp_hasTypeB_natToU64 H hWpE (hasTypeB_trNatLit bud env U v hWpE _ kissatWorkCap))
    simp only [VExpr.inst, Nat.lt_irrefl, vSymExpr_inst, vBAExpr_inst, trNatLit_liftN,
      ↓reduceIte] at h4
    simpa [HasTypeB, mot1, wpMotTyK, min1, wpMinorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil,
      VExpr.instL, VLevel.inst, VExpr.inst, List.getD_cons_zero] using IsDefEqB.appDF h4
        (by simpa [HasTypeB, wpCtorTyK, VExpr.apps, List.foldl_cons, List.foldl_nil] using hCtor _)
  let Γ6 : List VExpr := [.const vNameUInt64W [], .const vNameByteArray [],
    .const vNameByteArray [], .const vNameString [], min1, mot1]
  have hb3 : HasTypeB InBound8 bud env U v Γ6 (.bvar 3) (.const vNameString []) := by
    simpa [HasTypeB, VExpr.liftN] using
      (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := U) (v := v)
        (.succ (.succ (.succ (.zero (Γ := [min1, mot1]) (A := .const vNameString []))))))
  have hb2 : HasTypeB InBound8 bud env U v Γ6 (.bvar 2) (.const vNameByteArray []) := by
    simpa [HasTypeB, VExpr.liftN] using
      (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := U) (v := v)
        (.succ (.succ (.zero (Γ := [.const vNameString [], min1, mot1])
          (A := .const vNameByteArray [])))))
  have hb1 : HasTypeB InBound8 bud env U v Γ6 (.bvar 1) (.const vNameByteArray []) := by
    simpa [HasTypeB, VExpr.liftN] using
      (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := U) (v := v)
        (.succ (.zero (Γ := [.const vNameByteArray [], .const vNameString [], min1, mot1])
          (A := .const vNameByteArray []))))
  have hb0 : HasTypeB InBound8 bud env U v Γ6 (.bvar 0) (.const vNameUInt64W []) := by
    simpa [HasTypeB, VExpr.liftN] using
      (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := U) (v := v)
        (.zero (Γ := [.const vNameByteArray [], .const vNameByteArray [], .const vNameString [],
          min1, mot1]) (A := .const vNameUInt64W [])))
  let wp6 : VExpr := VExpr.apps (.const vNameNativeBinWp []) [.bvar 3, .bvar 2, .bvar 1, .bvar 0]
  let Γ7 := wp6 :: Γ6
  have hm6 : HasTypeB InBound8 bud env U v Γ7 (.bvar 6) mot1 := by
    have h0 : HasTypeB InBound8 bud env U v Γ7 (.bvar 6)
        (((((((mot1.liftN 1 0).liftN 1 0).liftN 1 0).liftN 1 0).liftN 1 0).liftN 1 0).liftN 1 0) :=
      IsDefEqB.bvar (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))
    simpa [HasTypeB, mot1, wpMotTyK, VExpr.apps, List.foldl_cons, List.foldl_nil,
      VExpr.instL, VLevel.inst, VExpr.liftN] using h0
  have hg4 : HasTypeB InBound8 bud env U v Γ7 (.bvar 4) (.const vNameString []) := by
    simpa [HasTypeB, VExpr.liftN] using
      (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := U) (v := v)
        (.succ (.succ (.succ (.succ (.zero (Γ := [min1, mot1]) (A := .const vNameString [])))))))
  have hg3 : HasTypeB InBound8 bud env U v Γ7 (.bvar 3) (.const vNameByteArray []) := by
    simpa [HasTypeB, VExpr.liftN] using
      (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := U) (v := v)
        (.succ (.succ (.succ (.zero (Γ := [.const vNameString [], min1, mot1])
          (A := .const vNameByteArray []))))))
  have hg2 : HasTypeB InBound8 bud env U v Γ7 (.bvar 2) (.const vNameByteArray []) := by
    simpa [HasTypeB, VExpr.liftN] using
      (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := U) (v := v)
        (.succ (.succ (.zero (Γ := [.const vNameByteArray [], .const vNameString [], min1, mot1])
          (A := .const vNameByteArray [])))))
  have hg1 : HasTypeB InBound8 bud env U v Γ7 (.bvar 1) (.const vNameUInt64W []) := by
    simpa [HasTypeB, VExpr.liftN] using
      (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := U) (v := v)
        (.succ (.zero (Γ := [.const vNameByteArray [], .const vNameByteArray [],
          .const vNameString [], min1, mot1]) (A := .const vNameUInt64W []))))
  have hg0 : HasTypeB InBound8 bud env U v Γ7 (.bvar 0)
      (VExpr.apps (.const vNameNativeBinWp []) [.bvar 4, .bvar 3, .bvar 2, .bvar 1]) := by
    have h0 : HasTypeB InBound8 bud env U v Γ7 (.bvar 0) (wp6.liftN 1 0) :=
      IsDefEqB.bvar .zero
    simpa [HasTypeB, wp6, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN] using h0
  have h1 := IsDefEqB.appDF hm6 hg4
  simp only [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL,
    VLevel.inst, VExpr.inst, VExpr.liftN, Nat.zero_le, Nat.lt_irrefl, Nat.reduceLT,
    Nat.reduceAdd, ↓reduceIte] at h1
  have h2 := IsDefEqB.appDF h1 hg3
  simp only [VExpr.inst, VExpr.liftN, Nat.zero_le, Nat.lt_irrefl, Nat.reduceLT, Nat.reduceEqDiff,
    Nat.reduceSub, Nat.reduceAdd, ↓reduceIte] at h2
  have h3 := IsDefEqB.appDF h2 hg2
  simp only [VExpr.inst, VExpr.liftN, Nat.zero_le, Nat.lt_irrefl, Nat.reduceLT, Nat.reduceEqDiff,
    Nat.reduceSub, Nat.reduceAdd, ↓reduceIte] at h3
  have h4 := IsDefEqB.appDF h3 hg1
  simp only [VExpr.inst, VExpr.liftN, Nat.zero_le, Nat.lt_irrefl, Nat.reduceLT, Nat.reduceEqDiff,
    Nat.reduceSub, Nat.reduceAdd, ↓reduceIte] at h4
  have h5 := IsDefEqB.appDF h4
    (by simpa [HasTypeB, VExpr.apps, List.foldl_cons, List.foldl_nil] using hg0)
  simp only [VExpr.inst] at h5
  have hJ0 := inBound_imax H (hB0 H v) hBl
  have hJ1 := inBound_imax H (hB1 H v) hJ0
  have hJ2 := inBound_imax H (hB1 H v) hJ1
  have hJ3 := inBound_imax H (hB1 H v) hJ2
  have hJ4 := inBound_imax H (hB1 H v) hJ3
  have hJ5 := inBound_imax H hBl hJ4
  refine ⟨_, inBound_imax H hMotU hJ5, ?_⟩
  simpa [wpRecTyK, wpMotTyK, wpMinorTyK, mot1, mot2, min1, VExpr.apps, List.foldl_cons,
    List.foldl_nil, VExpr.instL, VLevel.inst, List.getD_cons_zero, vSymExpr_instL, vBAExpr_instL,
    trNatLit_instL] using
    IsDefEqB.forallEDF hMotU hJ5 hMot
      (.forallEDF hBl hJ4 hMin
        (.forallEDF H.inBound_one hJ3 (hStr _)
          (.forallEDF H.inBound_one hJ2 (hBA _)
            (.forallEDF H.inBound_one hJ1 (hBA _)
              (.forallEDF H.inBound_one hJ0 (hU64 _)
                (.forallEDF H.inBound_zero hBl (kp_hasTypeB_wpApp hWpE hb3 hb2 hb1 hb0) h5))))))

theorem kp_lam_evalBin (H : SemHierarchy InBound8) {bud : VBudget} {env : Spec.VEnv}
    (ret : Nat)
    (hWpE : GWpEnv bud env kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap) :
    ∀ A b, (vEvalBinDf ret).rhs = .lam A b →
      let v0 : Nat → Nat := fun i => ([] : List Nat).getD i 0
      ∃ u B, u.WF 0 ∧ InBound8 (u.eval v0) ∧
      (vEvalBinDf ret).type = .forallE A B ∧ HasTypeB InBound8 bud env 0 v0 [] A (.sort u) ∧
      HasTypeB InBound8 bud env 0 v0 [A] b B := by
  let v0 : Nat → Nat := fun i => ([] : List Nat).getD i 0
  have hStr : ∀ Γ, HasTypeB InBound8 bud env 0 v0 Γ (.const vNameString []) (.sort (.succ .zero)) :=
    fun _ => .constDF hWpE.hStr.hcT rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
      hWpE.hStr.hokT
  have hBA : ∀ Γ, HasTypeB InBound8 bud env 0 v0 Γ
      (.const vNameByteArray []) (.sort (.succ .zero)) :=
    fun _ => .constDF hWpE.hBA.hcT rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
      hWpE.hBA.hokT
  have hU64 : ∀ Γ, HasTypeB InBound8 bud env 0 v0 Γ
      (.const vNameUInt64W []) (.sort (.succ .zero)) :=
    fun _ => .constDF hWpE.hcU rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hWpE.hokU
  intro A b h
  simp only [vEvalBinDf, vEvalBinVal] at h; injection h with hA hb; subst hA; subst hb
  let Γ4 : List VExpr := [.const vNameUInt64W [], .const vNameByteArray [],
    .const vNameByteArray [], .const vNameString []]
  have hb3 : HasTypeB InBound8 bud env 0 v0 Γ4 (.bvar 3) (.const vNameString []) := by
    simpa [HasTypeB, VExpr.liftN] using
      (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := 0) (v := v0)
        (.succ (.succ (.succ (.zero (Γ := []) (A := .const vNameString []))))))
  have hb2 : HasTypeB InBound8 bud env 0 v0 Γ4 (.bvar 2) (.const vNameByteArray []) := by
    simpa [HasTypeB, VExpr.liftN] using
      (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := 0) (v := v0)
        (.succ (.succ (.zero (Γ := [.const vNameString []]) (A := .const vNameByteArray [])))))
  have hb1 : HasTypeB InBound8 bud env 0 v0 Γ4 (.bvar 1) (.const vNameByteArray []) := by
    simpa [HasTypeB, VExpr.liftN] using
      (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := 0) (v := v0)
        (.succ (.zero (Γ := [.const vNameByteArray [], .const vNameString []])
          (A := .const vNameByteArray []))))
  have hb0 : HasTypeB InBound8 bud env 0 v0 Γ4 (.bvar 0) (.const vNameUInt64W []) := by
    simpa [HasTypeB, VExpr.liftN] using
      (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := 0) (v := v0)
        (.zero (Γ := [.const vNameByteArray [], .const vNameByteArray [], .const vNameString []])
          (A := .const vNameUInt64W [])))
  exact ⟨.succ .zero, _, trivial, H.inBound_one, rfl, hStr _,
    .lamDF (u := .succ .zero) H.inBound_one (hBA _)
      (.lamDF (u := .succ .zero) H.inBound_one (hBA _)
        (.lamDF (u := .succ .zero) H.inBound_one (hU64 _)
          (.lamDF (u := .zero) H.inBound_zero (kp_hasTypeB_wpApp hWpE hb3 hb2 hb1 hb0)
            (kp_hasTypeB_natToU64 H hWpE (hasTypeB_trNatLit bud env 0 v0 hWpE _ ret)))))⟩

theorem kp_lam_bvSolve (H : SemHierarchy InBound8) {bud : VBudget} {env : Spec.VEnv}
    (hWpE : GWpEnv bud env kissatSymNat kissatUnsatProgNat kissatFuelNat kissatWorkCap)
    (hcEv : env.constants vNameEvalNativeBinRc = some ⟨0, vEvalBinTy⟩)
    (hokEv : bud.okConst vNameEvalNativeBinRc []) :
    ∀ A b, (vBvSolveDf kissatSymNat).rhs = .lam A b →
      let v0 : Nat → Nat := fun i => ([] : List Nat).getD i 0
      ∃ u B, u.WF 0 ∧ InBound8 (u.eval v0) ∧
      (vBvSolveDf kissatSymNat).type = .forallE A B ∧
      HasTypeB InBound8 bud env 0 v0 [] A (.sort u) ∧
      HasTypeB InBound8 bud env 0 v0 [A] b B := by
  let v0 : Nat → Nat := fun i => ([] : List Nat).getD i 0
  have hBA : ∀ Γ, HasTypeB InBound8 bud env 0 v0 Γ
      (.const vNameByteArray []) (.sort (.succ .zero)) :=
    fun _ => .constDF hWpE.hBA.hcT rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil
      hWpE.hBA.hokT
  have hU64 : ∀ Γ, HasTypeB InBound8 bud env 0 v0 Γ
      (.const vNameUInt64W []) (.sort (.succ .zero)) :=
    fun _ => .constDF hWpE.hcU rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hWpE.hokU
  intro A b h
  simp only [vBvSolveDf, vBvSolveVal] at h; injection h with hA hb; subst hA; subst hb
  let Γ3 : List VExpr := [.const vNameUInt64W [], .const vNameByteArray [],
    .const vNameByteArray []]
  have hb2 : HasTypeB InBound8 bud env 0 v0 Γ3 (.bvar 2) (.const vNameByteArray []) := by
    simpa [HasTypeB, VExpr.liftN] using
      (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := 0) (v := v0)
        (.succ (.succ (.zero (Γ := []) (A := .const vNameByteArray [])))))
  have hb1 : HasTypeB InBound8 bud env 0 v0 Γ3 (.bvar 1) (.const vNameByteArray []) := by
    simpa [HasTypeB, VExpr.liftN] using
      (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := 0) (v := v0)
        (.succ (.zero (Γ := [.const vNameByteArray []]) (A := .const vNameByteArray []))))
  have hb0 : HasTypeB InBound8 bud env 0 v0 Γ3 (.bvar 0) (.const vNameUInt64W []) := by
    simpa [HasTypeB, VExpr.liftN] using
      (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := 0) (v := v0)
        (.zero (Γ := [.const vNameByteArray [], .const vNameByteArray []])
          (A := .const vNameUInt64W [])))
  let wp3 := VExpr.apps (.const vNameNativeBinWp [])
    [vSymExpr kissatSymNat, .bvar 2, .bvar 1, .bvar 0]
  let Γ4 := wp3 :: Γ3
  have hev : HasTypeB InBound8 bud env 0 v0 Γ4 (.const vNameEvalNativeBinRc []) vEvalBinTy := by
    simpa [HasTypeB, vEvalBinTy, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.instL] using
      (IsDefEqB.constDF (InBound := InBound8) (bud := bud) (env := env) (U := 0) (v := v0)
        (Γ := Γ4) (ls1 := []) (ls2 := []) hcEv rfl rfl
        (fun _ h => nomatch h) (fun _ h => nomatch h) .nil hokEv)
  have hg3 : HasTypeB InBound8 bud env 0 v0 Γ4 (.bvar 3) (.const vNameByteArray []) := by
    simpa [HasTypeB, VExpr.liftN] using
      (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := 0) (v := v0)
        (.succ (.succ (.succ (.zero (Γ := []) (A := .const vNameByteArray []))))))
  have hg2 : HasTypeB InBound8 bud env 0 v0 Γ4 (.bvar 2) (.const vNameByteArray []) := by
    simpa [HasTypeB, VExpr.liftN] using
      (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := 0) (v := v0)
        (.succ (.succ (.zero (Γ := [.const vNameByteArray []]) (A := .const vNameByteArray [])))))
  have hg1 : HasTypeB InBound8 bud env 0 v0 Γ4 (.bvar 1) (.const vNameUInt64W []) := by
    simpa [HasTypeB, VExpr.liftN] using
      (IsDefEqB.bvar (InBound := InBound8) (bud := bud) (env := env) (U := 0) (v := v0)
        (.succ (.zero (Γ := [.const vNameByteArray [], .const vNameByteArray []])
          (A := .const vNameUInt64W []))))
  have hg0 : HasTypeB InBound8 bud env 0 v0 Γ4 (.bvar 0)
      (VExpr.apps (.const vNameNativeBinWp [])
        [vSymExpr kissatSymNat, .bvar 3, .bvar 2, .bvar 1]) := by
    have h0 : HasTypeB InBound8 bud env 0 v0 Γ4 (.bvar 0) (wp3.liftN 1 0) := IsDefEqB.bvar .zero
    simpa [HasTypeB, wp3, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.liftN,
      vSymExpr_liftN] using h0
  have h1 := IsDefEqB.appDF hev (kp_hasTypeB_vSymExpr hWpE Γ4 kissatSymNat)
  simp only [VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst, Nat.lt_irrefl,
    Nat.reduceLT, Nat.reduceAdd, vSymExpr_liftN, ↓reduceIte] at h1
  have h2 := IsDefEqB.appDF h1 hg3
  simp only [VExpr.inst, VExpr.liftN, Nat.zero_le, Nat.lt_irrefl, Nat.reduceLT,
    Nat.reduceAdd, vSymExpr_inst, ↓reduceIte] at h2
  have h3 := IsDefEqB.appDF h2 hg2
  simp only [VExpr.inst, VExpr.liftN, Nat.zero_le, Nat.lt_irrefl, Nat.reduceLT, Nat.reduceEqDiff,
    Nat.reduceSub, Nat.reduceAdd, vSymExpr_inst, ↓reduceIte] at h3
  have h4 := IsDefEqB.appDF h3 hg1
  simp only [VExpr.inst, VExpr.liftN, Nat.zero_le, Nat.lt_irrefl, Nat.reduceLT, Nat.reduceEqDiff,
    Nat.reduceSub, Nat.reduceAdd, vSymExpr_inst, ↓reduceIte] at h4
  have h5 : HasTypeB InBound8 bud env 0 v0 Γ4
      (VExpr.apps (.const vNameEvalNativeBinRc [])
        [vSymExpr kissatSymNat, .bvar 3, .bvar 2, .bvar 1, .bvar 0]) (.const vNameUInt64W []) := by
    simpa [HasTypeB, VExpr.apps, List.foldl_cons, List.foldl_nil, VExpr.inst] using
      IsDefEqB.appDF h4 (by simpa [HasTypeB, VExpr.apps, List.foldl_cons, List.foldl_nil] using hg0)
  exact ⟨.succ .zero, _, trivial, H.inBound_one, rfl, hBA _,
    .lamDF (u := .succ .zero) H.inBound_one (hBA _)
      (.lamDF (u := .succ .zero) H.inBound_one (hU64 _)
        (.lamDF (u := .zero) H.inBound_zero
          (kp_hasTypeB_wpApp hWpE (kp_hasTypeB_vSymExpr hWpE Γ3 kissatSymNat) hb2 hb1 hb0) h5))⟩

end

#assert_std3 kp_lam_struct1
#assert_std3 kp_tyEq_struct1
#assert_std3 kp_lam_eq
#assert_std3 kp_tyEq_eqRec
#assert_std3 kp_hasTypeB_natToU64
#assert_std3 kp_hasTypeB_vSymExpr
#assert_std3 kp_hasTypeB_vBAExpr
#assert_std3 kp_hasTypeB_wpApp
#assert_std3 kp_lam_wp
#assert_std3 kp_tyEq_wpRec
#assert_std3 kp_lam_evalBin
#assert_std3 kp_lam_bvSolve

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10ModeVStepsSynInvHelpers
