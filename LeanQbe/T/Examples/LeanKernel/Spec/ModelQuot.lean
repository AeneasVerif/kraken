/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Spec.ModelExpr

/-!
# Quotient, `thm`/`opaq`, `propext`, & Declared-Constant Invariants (`LeanKernel/Spec/ModelQuot`)

Completes non-inductive extension preservation for `EnvModel` (`0` `sorry`, `<= std3`):
- `EnvUsesOnlyDeclared` preservation across `empty`, `addConstRaw`, `addDefEq`, `addQuot`,
  `addInduct`, and `VEnv.IsDefEq` derivations,
- Extension preservation for `thm` and `opaq`,
- Extension preservation for `VEnv.addQuot` (`Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`,
  `vQuotLiftDefEq`, `vQuotIndDefEq`) + `HasCanonicalQuot`,
- Extension preservation for Lean `4.38.0` `VEnv.addQuot438` (`Quot : ... → Sort (max 1 u)`)
  and `vQuotSoundType438` (`Eq.{max 1 u}`): `sQuot_mem_USetoid_max_one`,
  `envUsesOnlyDeclared_addQuot438`, `envModel_addQuot438`, `envModel_addQuotSound438`,
- Soundness of `propext` (`VDecl.vPropextType`: `∀ {a b : Prop}, Iff a b → Eq.{1} Prop a b`),
  directly justified by Lean's `propext`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Spec.Model

open LeanQbe.T.Examples.LeanKernel.Spec

public section

/-! ## 1. `EnvUsesOnlyDeclared` Structural Lemmas -/

theorem hasConst_mono {p q : VName → Bool} (h : ∀ n, p n = true → q n = true) {e : VExpr}
    (he : e.hasConst q = false) : e.hasConst p = false := by
  induction e with
  | bvar _ => rfl
  | sort _ => rfl
  | const c _ =>
    simp only [VExpr.hasConst] at he ⊢
    cases hp : p c with
    | false => rfl
    | true => rw [h c hp] at he; cases he
  | app f a ihf iha =>
    simp only [VExpr.hasConst, Bool.or_eq_false_iff] at he ⊢
    exact ⟨ihf he.1, iha he.2⟩
  | lam ty b iht ihb =>
    simp only [VExpr.hasConst, Bool.or_eq_false_iff] at he ⊢
    exact ⟨iht he.1, ihb he.2⟩
  | forallE ty b iht ihb =>
    simp only [VExpr.hasConst, Bool.or_eq_false_iff] at he ⊢
    exact ⟨iht he.1, ihb he.2⟩

theorem hasConst_liftN (p : VName → Bool) (n k : Nat) (e : VExpr) :
    (e.liftN n k).hasConst p = e.hasConst p := by
  induction e generalizing k with
  | bvar _ => simp only [VExpr.liftN]; split <;> rfl
  | sort _ => rfl
  | const _ _ => rfl
  | app f a ihf iha => simp [VExpr.liftN, VExpr.hasConst, ihf, iha]
  | lam ty b iht ihb => simp [VExpr.liftN, VExpr.hasConst, iht, ihb]
  | forallE ty b iht ihb => simp [VExpr.liftN, VExpr.hasConst, iht, ihb]

theorem hasConst_instL (p : VName → Bool) (ls : List VLevel) (e : VExpr) :
    (e.instL ls).hasConst p = e.hasConst p := by
  induction e with
  | bvar _ => rfl
  | sort _ => rfl
  | const _ _ => rfl
  | app f a ihf iha => simp [VExpr.instL, VExpr.hasConst, ihf, iha]
  | lam ty b iht ihb => simp [VExpr.instL, VExpr.hasConst, iht, ihb]
  | forallE ty b iht ihb => simp [VExpr.instL, VExpr.hasConst, iht, ihb]

theorem hasConst_inst_false {p : VName → Bool} {e e0 : VExpr} {k : Nat}
    (he : e.hasConst p = false) (he0 : e0.hasConst p = false) :
    (e.inst e0 k).hasConst p = false := by
  induction e generalizing k with
  | bvar i =>
    simp only [VExpr.inst]
    split
    · rfl
    · split
      · rw [hasConst_liftN]; exact he0
      · rfl
  | sort _ => rfl
  | const _ _ => exact he
  | app f a ihf iha =>
    simp only [VExpr.hasConst, Bool.or_eq_false_iff] at he
    simp [VExpr.inst, VExpr.hasConst, ihf he.1, iha he.2]
  | lam ty b iht ihb =>
    simp only [VExpr.hasConst, Bool.or_eq_false_iff] at he
    simp [VExpr.inst, VExpr.hasConst, iht he.1, ihb he.2]
  | forallE ty b iht ihb =>
    simp only [VExpr.hasConst, Bool.or_eq_false_iff] at he
    simp [VExpr.inst, VExpr.hasConst, iht he.1, ihb he.2]

theorem hasConst_le_env {e1 e2 : VEnv} (hle : e1.LE e2) {e : VExpr}
    (h : e.hasConst (fun n => (e1.constants n).isNone) = false) :
    e.hasConst (fun n => (e2.constants n).isNone) = false := by
  apply hasConst_mono (q := fun n => (e1.constants n).isNone) _ h
  intro n h2
  cases h1 : e1.constants n with
  | none => rfl
  | some ci => rw [hle.1 n ci h1] at h2; cases h2

theorem vLookup_hasConst_false {p : VName → Bool} {Γ : List VExpr} {i : Nat} {T : VExpr}
    (hl : VLookup Γ i T) (hΓ : ∀ A ∈ Γ, A.hasConst p = false) : T.hasConst p = false := by
  induction hl with
  | zero =>
    rw [hasConst_liftN]
    exact hΓ _ List.mem_cons_self
  | succ _ ih =>
    rw [hasConst_liftN]
    exact ih fun A hA => hΓ A (List.mem_cons_of_mem _ hA)

theorem isDefEq_usesOnlyDeclared {env : VEnv} (huses : EnvUsesOnlyDeclared env)
    {U : Nat} {Γ : List VExpr} {e1 e2 A : VExpr}
    (hΓ : ∀ T ∈ Γ, T.hasConst (fun n => (env.constants n).isNone) = false)
    (h : env.IsDefEq U Γ e1 e2 A) :
    e1.hasConst (fun n => (env.constants n).isNone) = false ∧
    e2.hasConst (fun n => (env.constants n).isNone) = false ∧
    A.hasConst (fun n => (env.constants n).isNone) = false := by
  induction h with
  | bvar hl =>
    exact ⟨rfl, rfl, vLookup_hasConst_false hl hΓ⟩
  | symm _ ih =>
    obtain ⟨h1, h2, hA⟩ := ih hΓ
    exact ⟨h2, h1, hA⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨h1, _, hA⟩ := ih1 hΓ
    obtain ⟨_, h3, _⟩ := ih2 hΓ
    exact ⟨h1, h3, hA⟩
  | sortDF _ _ _ => exact ⟨rfl, rfl, rfl⟩
  | constDF hc _ _ _ _ _ =>
    refine ⟨?_, ?_, ?_⟩
    · simp [VExpr.hasConst, hc]
    · simp [VExpr.hasConst, hc]
    · rw [hasConst_instL]; exact huses.1 _ _ hc
  | appDF _ _ ihf iha =>
    obtain ⟨hf1, hf2, hAB⟩ := ihf hΓ
    obtain ⟨ha1, ha2, _⟩ := iha hΓ
    simp only [VExpr.hasConst, Bool.or_eq_false_iff] at hAB
    exact ⟨by simp [VExpr.hasConst, hf1, ha1], by simp [VExpr.hasConst, hf2, ha2],
      hasConst_inst_false hAB.2 ha1⟩
  | lamDF _ _ ihA ihb =>
    obtain ⟨hA1, hA2, _⟩ := ihA hΓ
    obtain ⟨hb1, hb2, hB⟩ := ihb fun T hT => by
      rcases List.mem_cons.mp hT with rfl | hT'
      · exact hA1
      · exact hΓ T hT'
    exact ⟨by simp [VExpr.hasConst, hA1, hb1], by simp [VExpr.hasConst, hA2, hb2],
      by simp [VExpr.hasConst, hA1, hB]⟩
  | forallEDF _ _ ihA ihB =>
    obtain ⟨hA1, hA2, _⟩ := ihA hΓ
    obtain ⟨hB1, hB2, _⟩ := ihB fun T hT => by
      rcases List.mem_cons.mp hT with rfl | hT'
      · exact hA1
      · exact hΓ T hT'
    exact ⟨by simp [VExpr.hasConst, hA1, hB1], by simp [VExpr.hasConst, hA2, hB2], rfl⟩
  | defeq _ _ ihAB ihe =>
    obtain ⟨_, hB, _⟩ := ihAB hΓ
    obtain ⟨h1, h2, _⟩ := ihe hΓ
    exact ⟨h1, h2, hB⟩
  | beta _ _ _ ihA ihb iha =>
    obtain ⟨hA, _, _⟩ := ihA hΓ
    obtain ⟨hb, _, hB⟩ := ihb fun T hT => by
      rcases List.mem_cons.mp hT with rfl | hT'
      · exact hA
      · exact hΓ T hT'
    obtain ⟨ha, _, _⟩ := iha hΓ
    exact ⟨by simp [VExpr.hasConst, hA, hb, ha], hasConst_inst_false hb ha,
      hasConst_inst_false hB ha⟩
  | eta _ _ ihf ihA =>
    obtain ⟨hf, _, hAB⟩ := ihf hΓ
    obtain ⟨hA, _, _⟩ := ihA hΓ
    exact ⟨by simp [VExpr.hasConst, hA, hasConst_liftN, hf], hf, hAB⟩
  | proofIrrel _ _ _ ihp ih1 ih2 =>
    obtain ⟨hp, _, _⟩ := ihp hΓ
    obtain ⟨h1, _, _⟩ := ih1 hΓ
    obtain ⟨h2, _, _⟩ := ih2 hΓ
    exact ⟨h1, h2, hp⟩
  | extra hdf _ _ =>
    obtain ⟨hl, hr, ht⟩ := huses.2 _ hdf
    exact ⟨by rw [hasConst_instL]; exact hl, by rw [hasConst_instL]; exact hr,
      by rw [hasConst_instL]; exact ht⟩

theorem envUsesOnlyDeclared_empty : EnvUsesOnlyDeclared VEnv.empty :=
  ⟨(fun _ _ h => nomatch h), (fun _ h => False.elim h)⟩

theorem envUsesOnlyDeclared_addConstRaw {env : VEnv} {nm : VName} {ci : VConstant}
    (huses : EnvUsesOnlyDeclared env) (hfresh : env.constants nm = none)
    (hty : ci.type.hasConst (fun n => ((env.addConstRaw nm ci).constants n).isNone) = false) :
    EnvUsesOnlyDeclared (env.addConstRaw nm ci) := by
  have hle := VEnv.le_addConstRaw (ci := ci) hfresh
  refine ⟨fun c c' hc => ?_, fun df hdf => ?_⟩
  · simp only [VEnv.addConstRaw] at hc
    split at hc
    · cases hc; exact hty
    · exact hasConst_le_env hle (huses.1 c c' hc)
  · obtain ⟨h1, h2, h3⟩ := huses.2 df hdf
    exact ⟨hasConst_le_env hle h1, hasConst_le_env hle h2, hasConst_le_env hle h3⟩

theorem envUsesOnlyDeclared_addDefEq {env : VEnv} {df : VDefEq}
    (huses : EnvUsesOnlyDeclared env)
    (hl : df.lhs.hasConst (fun n => (env.constants n).isNone) = false)
    (hr : df.rhs.hasConst (fun n => (env.constants n).isNone) = false)
    (ht : df.type.hasConst (fun n => (env.constants n).isNone) = false) :
    EnvUsesOnlyDeclared (env.addDefEq df) := by
  refine ⟨huses.1, fun d hd => ?_⟩
  rcases hd with hd | rfl
  · exact huses.2 d hd
  · exact ⟨hl, hr, ht⟩

/-! ## 2. Extension Preservation for `thm`, `opaq`, & `propext` -/

/-- Extension preservation for `thm` / `opaq` (adds constant with witnessed inhabitant `val`). -/
theorem envModel_addThmOrOpaq {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud bud' : VBudget} {env : VEnv} {M : ConstInterp H}
    {nm : VName} {uvars : Nat} {ty val : VExpr}
    (hcl : env.Closed) (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hfresh : env.constants nm = none)
    (hbudC : ∀ c us, c ≠ nm → bud'.okConst c us → bud.okConst c us)
    (hbudD : ∀ df us, bud'.okDefEq df us → bud.okDefEq df us)
    (htyUses : ty.hasConst (fun n => (env.constants n).isNone) = false)
    (hvalTy : ∀ us, us.length = uvars → bud'.okConst nm us →
      HasTypeB InBound bud env uvars (fun i => us.getD i 0) [] val ty) :
    EnvModel H bud' (env.addConstRaw nm ⟨uvars, ty⟩)
      (M.update nm (fun us => evalExpr H M (fun i => us.getD i 0) [] val)) :=
  envModel_addConstRaw_fresh huses hM hfresh hbudC hbudD htyUses fun us hlen hok => by
    have hsd := (hvalTy us hlen hok).sound hcl hM .nil
    exact ⟨hsd.2.1, hsd.2.1.sEq_mem_left hsd.2.2⟩

/-- `H.USetoid 0` has two distinct elements (`propFalse ≠ propTrue`), so it cannot live in
`H.propSet` (`Prop : Prop` is false in our model!). -/
theorem uSetoid_zero_not_mem_propSet {InBound : Nat → Prop} (H : SemHierarchy InBound) :
    ¬ H.mem (H.USetoid 0 H.inBound_zero) H.propSet := by
  intro hm
  rcases H.mem_propSet.mp hm with hF | hT
  · have h1 : H.mem H.propFalse (H.car (H.USetoid 0 H.inBound_zero)) :=
      H.mem_USetoid_zero.mpr (H.mem_propSet.mpr (Or.inl rfl))
    rw [hF, SemHierarchy.propFalse, SemHierarchy.sDisc, H.car_mkSetoid] at h1
    exact H.not_mem_empty _ h1
  · have h1 : H.mem H.propFalse (H.car (H.USetoid 0 H.inBound_zero)) :=
      H.mem_USetoid_zero.mpr (H.mem_propSet.mpr (Or.inl rfl))
    have h2 : H.mem H.propTrue (H.car (H.USetoid 0 H.inBound_zero)) :=
      H.mem_USetoid_zero.mpr (H.mem_propSet.mpr (Or.inr rfl))
    rw [hT, SemHierarchy.propTrue, SemHierarchy.sDisc, H.car_mkSetoid, H.mem_singleton] at h1 h2
    exact H.propFalse_ne_propTrue (h1.trans h2.symm)

/-- Semantic soundness of `VDecl.vPropextType` (`∀ {a b : Prop}, Iff a b → Eq.{1} Prop a b`):
directly inhabited (`= H.propTrue`) under canonical `Eq` and `Iff` via Lean's `propext`! -/
theorem evalExpr_vPropextType_eq_propTrue {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} (hCanEq : HasCanonicalEq H M) (hCanIff : HasCanonicalIff H M) :
    evalExpr H M (fun _ => 0) [] vPropextType = H.propTrue := by
  simp only [vPropextType, VExpr.apps, List.foldl_cons, List.foldl_nil, evalExpr, VLevel.eval,
    List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil,
    evalSort_inBound H H.inBound_zero]
  apply sPi_eq_propTrue_of_all (H.isSetoid_USetoid 0 H.inBound_zero)
  intro a ha
  apply sPi_eq_propTrue_of_all (H.isSetoid_USetoid 0 H.inBound_zero)
  intro b hb
  have haP : H.mem a H.propSet := H.mem_USetoid_zero.mp ha
  have hbP : H.mem b H.propSet := H.mem_USetoid_zero.mp hb
  rw [hCanIff a b haP hbP]
  have hIffS : H.IsSetoid (@dite _ (a = H.propTrue ↔ b = H.propTrue) (Classical.propDecidable _)
      (fun _ => H.propTrue) (fun _ => H.propFalse)) := by
    split
    · exact H.isSetoid_propTrue
    · exact H.isSetoid_propFalse
  apply sPi_eq_propTrue_of_all hIffS
  intro p hp
  have hiff : a = H.propTrue ↔ b = H.propTrue := by
    by_cases h : a = H.propTrue ↔ b = H.propTrue
    · exact h
    · rw [dite_eq_right h, SemHierarchy.propFalse, SemHierarchy.sDisc, H.car_mkSetoid] at hp
      exact False.elim (H.not_mem_empty _ hp)
  have hab : a = b := by
    rcases H.mem_propSet.mp haP with rfl | rfl <;> rcases H.mem_propSet.mp hbP with rfl | rfl
    · rfl
    · exact False.elim (H.propFalse_ne_propTrue (hiff.mpr rfl))
    · exact False.elim (H.propFalse_ne_propTrue (hiff.mp rfl))
    · rfl
  subst hab
  rw [hCanEq 1 H.inBound_one (H.USetoid 0 H.inBound_zero) a a
    (H.USetoid_mem_succ 0 H.inBound_zero H.inBound_one) ha ha]
  exact dite_eq_left (H.sEq_USetoid.mpr ⟨ha, rfl⟩)

/-! ## 3. Extension Preservation for `VEnv.addQuot` -/

private theorem interpQuot_lookup_old {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} {c : VName} {us : List Nat}
    (h1 : c ≠ vNameQuot) (h2 : c ≠ vNameQuotMk)
    (h3 : c ≠ vNameQuotLift) (h4 : c ≠ vNameQuotInd) :
    (interpQuot H M).val c us = M.val c us := by
  simp [interpQuot, ConstInterp.update, h1, h2, h3, h4]

private theorem evalExpr_interpQuot_old {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {env : VEnv} {M : ConstInterp H} (hp : QuotPrecond env) {e : VExpr}
    (huses : e.hasConst (fun n => (env.constants n).isNone) = false)
    (v : Nat → Nat) (ρ : List H.Val) :
    evalExpr H (interpQuot H M) v ρ e = evalExpr H M v ρ e := by
  apply evalExpr_hasConst_false H v huses
  intro c us hc
  apply interpQuot_lookup_old
  · intro heq; subst heq; simp [hp.2.2.1] at hc
  · intro heq; subst heq; simp [hp.2.2.2.1] at hc
  · intro heq; subst heq; simp [hp.2.2.2.2.1] at hc
  · intro heq; subst heq; simp [hp.2.2.2.2.2] at hc

theorem interpQuot_hasCanonicalQuot {InBound : Nat → Prop} {H : SemHierarchy InBound}
    (M : ConstInterp H) : HasCanonicalQuot H (interpQuot H M) := by
  have h1 : vNameQuot ≠ vNameQuotInd := VName.mkStr1_ne_mkStr2 "Quot" "Quot" "ind"
  have h2 : vNameQuot ≠ vNameQuotLift := VName.mkStr1_ne_mkStr2 "Quot" "Quot" "lift"
  have h3 : vNameQuot ≠ vNameQuotMk := VName.mkStr1_ne_mkStr2 "Quot" "Quot" "mk"
  have h4 : vNameQuotMk ≠ vNameQuotInd := VName.mkStr2_ne_of_snd_ne (by decide)
  have h5 : vNameQuotMk ≠ vNameQuotLift := VName.mkStr2_ne_of_snd_ne (by decide)
  refine ⟨?_, ?_⟩
  · intro u hu S r hS hr
    have hq : (interpQuot H M).val vNameQuot [u] =
        H.rawLam (H.car (H.USetoid u hu)) (fun S =>
          H.rawLam (H.car (H.sPi S fun _ => H.sPi S fun _ => H.USetoid 0 H.inBound_zero))
            fun r => H.sQuot S r) := by
      simp only [interpQuot, ConstInterp.update, h1, h2, h3, ↓reduceIte, List.getD_cons_zero]
      exact dite_eq_left hu
    rw [hq, H.rawApp_rawLam hS, H.rawApp_rawLam hr]
  · intro u hu S r a hS hr ha
    have hmk : (interpQuot H M).val vNameQuotMk [u] =
        H.rawLam (H.car (H.USetoid u hu)) (fun S =>
          H.rawLam (H.car (H.sPi S fun _ => H.sPi S fun _ => H.USetoid 0 H.inBound_zero))
            fun _ => H.rawLam (H.car S) fun a => a) := by
      simp only [interpQuot, ConstInterp.update, h4, h5, ↓reduceIte, List.getD_cons_zero]
      exact dite_eq_left hu
    rw [hmk, H.rawApp_rawLam hS, H.rawApp_rawLam hr, H.rawApp_rawLam ha]

theorem envUsesOnlyDeclared_addQuot {env : VEnv} (hp : QuotPrecond env)
    (huses : EnvUsesOnlyDeclared env) : EnvUsesOnlyDeclared env.addQuot := by
  have hle := VEnv.le_addQuot hp
  have hqInit := VEnv.quotInitialized_addQuot env
  have hEq : (env.addQuot.constants vNameEq).isNone = false := by
    rw [hle.1 _ _ hp.1]; rfl
  have hQ : (env.addQuot.constants vNameQuot).isNone = false := by rw [hqInit.1]; rfl
  have hMk : (env.addQuot.constants vNameQuotMk).isNone = false := by rw [hqInit.2.1]; rfl
  have hLift : (env.addQuot.constants vNameQuotLift).isNone = false := by rw [hqInit.2.2.1]; rfl
  have hInd : (env.addQuot.constants vNameQuotInd).isNone = false := by rw [hqInit.2.2.2.1]; rfl
  have hLiftSan : vQuotLiftSanity.hasConst (fun n => (env.addQuot.constants n).isNone) = false := by
    simp [vQuotLiftSanity, VExpr.apps, VExpr.hasConst, hEq]
  refine ⟨fun c ci hc => ?_, fun df hdf => ?_⟩
  · by_cases h1 : c = vNameQuotInd
    · subst h1; rw [hqInit.2.2.2.1] at hc; cases hc
      simp [vQuotIndType, vQuotRelTy, VExpr.apps, VExpr.hasConst, hQ, hMk]
    · by_cases h2 : c = vNameQuotLift
      · subst h2; rw [hqInit.2.2.1] at hc; cases hc
        simp [vQuotLiftType, vQuotRelTy, VExpr.apps, VExpr.hasConst, hQ, hLiftSan]
      · by_cases h3 : c = vNameQuotMk
        · subst h3; rw [hqInit.2.1] at hc; cases hc
          simp [vQuotMkType, vQuotRelTy, VExpr.apps, VExpr.hasConst, hQ]
        · by_cases h4 : c = vNameQuot
          · subst h4; rw [hqInit.1] at hc; cases hc
            simp [vQuotType, vQuotRelTy, VExpr.hasConst]
          · have hold : env.constants c = some ci := by
              simpa [VEnv.addQuot, VEnv.addDefEqList, VEnv.addConstRaw, h1, h2, h3, h4] using hc
            exact hasConst_le_env hle (huses.1 c ci hold)
  · rcases hdf with hdf | hmem
    · obtain ⟨a, b, d⟩ := huses.2 df hdf
      exact ⟨hasConst_le_env hle a, hasConst_le_env hle b, hasConst_le_env hle d⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · simp [vQuotLiftDefEq, vQuotRelTy, VExpr.lams, VExpr.foralls, VExpr.apps, VExpr.hasConst,
          hMk, hLift, hLiftSan]
      · simp [vQuotIndDefEq, vQuotRelTy, VExpr.lams, VExpr.foralls, VExpr.apps, VExpr.hasConst,
          hQ, hMk, hInd]

private theorem rawApp_eq_empty_of_rawPi_not_mem {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {g A x : H.Val} {B : H.Val → H.Val} (hg : H.mem g (H.rawPi A B)) (hnx : ¬ H.mem x A) :
    H.rawApp g x = H.empty := by
  apply H.ext
  intro z
  rw [H.mem_rawApp]
  refine ⟨fun h => ?_, fun h => False.elim (H.not_mem_empty z h)⟩
  obtain ⟨x', hx', _, _, hp⟩ := (H.mem_rawPi.mp hg).1 _ h
  obtain ⟨rfl, _⟩ := H.pair_inj hp
  exact False.elim (hnx hx')

private theorem sQuot_congr_r {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {S r1 r2 : H.Val} (hS : H.IsSetoid S)
    (hRel : H.IsRespFam S (fun _ => H.sPi S fun _ => H.USetoid 0 H.inBound_zero))
    (hr12 : H.sEq (H.sPi S fun _ => H.sPi S fun _ => H.USetoid 0 H.inBound_zero) r1 r2) :
    H.sQuot S r1 = H.sQuot S r2 := by
  have hRinner : H.IsRespFam S (fun _ => H.USetoid 0 H.inBound_zero) :=
    ⟨hS, fun _ _ => H.isSetoid_USetoid 0 H.inBound_zero, fun _ _ _ => rfl⟩
  obtain ⟨hr1m, hr2m, hpt1⟩ := (H.sEq_sPi hRel).mp hr12
  have hr1raw := (H.mem_car_sPi hRel).mp hr1m |>.1
  have hr2raw := (H.mem_car_sPi hRel).mp hr2m |>.1
  have hall : ∀ a b, H.rawApp (H.rawApp r1 a) b = H.rawApp (H.rawApp r2 a) b := by
    intro a b
    by_cases ha : H.mem a (H.car S)
    · have ha1 := (H.mem_car_sPi hRinner).mp ((H.mem_rawPi.mp hr1raw).2 a ha) |>.1
      have ha2 := (H.mem_car_sPi hRinner).mp ((H.mem_rawPi.mp hr2raw).2 a ha) |>.1
      by_cases hb : H.mem b (H.car S)
      · exact (H.sEq_USetoid.mp (((H.sEq_sPi hRinner).mp (hpt1 a ha)).2.2 b hb)).2
      · rw [rawApp_eq_empty_of_rawPi_not_mem ha1 hb, rawApp_eq_empty_of_rawPi_not_mem ha2 hb]
    · rw [rawApp_eq_empty_of_rawPi_not_mem hr1raw ha, rawApp_eq_empty_of_rawPi_not_mem hr2raw ha]
  simp only [SemHierarchy.sQuot, hall]

private theorem sQuot_respects_lift {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {S r B f : H.Val} (hS : H.IsSetoid S) (hB : H.IsSetoid B)
    (hf : ∀ x y, H.sEq S x y → H.sEq B (H.rawApp f x) (H.rawApp f y))
    (hsound : ∀ a b, H.mem a (H.car S) → H.mem b (H.car S) →
      H.rawApp (H.rawApp r a) b = H.propTrue → H.sEq B (H.rawApp f a) (H.rawApp f b))
    (hrRaw : H.mem r (H.rawPi (H.car S) fun _ => H.car (H.sPi S fun _ =>
      H.USetoid 0 H.inBound_zero))) :
    ∀ x y, H.sEq (H.sQuot S r) x y → H.sEq B (H.rawApp f x) (H.rawApp f y) := by
  have hRinner : H.IsRespFam S (fun _ => H.USetoid 0 H.inBound_zero) :=
    ⟨hS, fun _ _ => H.isSetoid_USetoid 0 H.inBound_zero, fun _ _ _ => rfl⟩
  intro x y hxy
  rw [SemHierarchy.sQuot, H.sEq_mkSetoid, H.mem_sep, H.pair_mem_prod, H.fst_pair, H.snd_pair] at hxy
  obtain ⟨⟨hx, hy⟩, hgen⟩ := hxy
  have hfmem : ∀ z, H.mem z (H.car S) → H.sEq B (H.rawApp f z) (H.rawApp f z) :=
    fun z hz => hf z z (hS.sEq_refl hz)
  -- Track `z ∈ car S` along `EqvGen`: since `r a b = propTrue` implies `a, b ∈ car S`!
  have hdom : ∀ a b, (H.sEq S a b ∨ H.rawApp (H.rawApp r a) b = H.propTrue) →
      H.mem a (H.car S) ∧ H.mem b (H.car S) := by
    intro a b h
    rcases h with hs | hrab
    · exact ⟨hS.sEq_mem_left hs, hS.sEq_mem_right hs⟩
    · have ha : H.mem a (H.car S) := by
        by_cases h1 : H.mem a (H.car S)
        · exact h1
        · rw [rawApp_eq_empty_of_rawPi_not_mem hrRaw h1, H.rawApp_empty] at hrab
          exact False.elim (H.isSetoid_propTrue.ne_empty hrab.symm)
      have hra := (H.mem_car_sPi hRinner).mp ((H.mem_rawPi.mp hrRaw).2 a ha) |>.1
      have hb : H.mem b (H.car S) := by
        by_cases h2 : H.mem b (H.car S)
        · exact h2
        · rw [rawApp_eq_empty_of_rawPi_not_mem hra h2] at hrab
          exact False.elim (H.isSetoid_propTrue.ne_empty hrab.symm)
      exact ⟨ha, hb⟩
  have hmemIff : ∀ a b,
      H.EqvGen (fun u v => H.sEq S u v ∨ H.rawApp (H.rawApp r u) v = H.propTrue) a b →
      (H.mem a (H.car S) ↔ H.mem b (H.car S)) := by
    intro a b h
    induction h with
    | base h0 => obtain ⟨ha, hb⟩ := hdom _ _ h0; exact ⟨fun _ => hb, fun _ => ha⟩
    | refl _ => exact Iff.rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  have hind : ∀ a b, H.EqvGen (fun u v =>
    H.sEq S u v ∨ H.rawApp (H.rawApp r u) v = H.propTrue) a b →
      (H.mem a (H.car S) → H.sEq B (H.rawApp f a) (H.rawApp f b)) := by
    intro a b h
    induction h with
    | base h0 =>
      intro _
      obtain ⟨ha, hb⟩ := hdom _ _ h0
      rcases h0 with hs | hrab
      · exact hf _ _ hs
      · exact hsound _ _ ha hb hrab
    | refl a => intro ha; exact hfmem a ha
    | symm h1 ih =>
      intro ha
      exact hB.sEq_symm (ih ((hmemIff _ _ h1).mpr ha))
    | trans h1 _ ih1 ih2 =>
      intro ha
      exact hB.sEq_trans (ih1 ha) (ih2 ((hmemIff _ _ h1).mp ha))
  exact hind x y hgen hx

private theorem quotLift_san_isProp {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} (hCanEq : HasCanonicalEq H M)
    {u w : Nat} (hu : InBound u) (hw : InBound w)
    {S r B f : H.Val} (hS : H.mem S (H.car (H.USetoid u hu)))
    (hRel : H.IsRespFam S (fun _ => H.sPi S fun _ => H.USetoid 0 H.inBound_zero))
    (hr : H.mem r (H.car (H.sPi S fun _ => H.sPi S fun _ => H.USetoid 0 H.inBound_zero)))
    (hB : H.mem B (H.car (H.USetoid w hw)))
    (hf : H.mem f (H.car (H.sPi S fun _ => B))) :
    let san := H.sPi S fun a => H.sPi S fun b =>
      H.sPi (H.rawApp (H.rawApp r a) b) fun _ =>
        H.rawApp (H.rawApp (H.rawApp (M.val vNameEq [w]) B) (H.rawApp f a)) (H.rawApp f b)
    H.mem san H.propSet ∧
    (san = H.propTrue ↔ ∀ a b, H.mem a (H.car S) → H.mem b (H.car S) →
      H.rawApp (H.rawApp r a) b = H.propTrue →
      H.sEq B (H.rawApp f a) (H.rawApp f b)) := by
  have hSs := H.isSetoid_of_mem_USetoid hS
  have hBs := H.isSetoid_of_mem_USetoid hB
  have hRinner : H.IsRespFam S (fun _ => H.USetoid 0 H.inBound_zero) :=
    ⟨hSs, fun _ _ => H.isSetoid_USetoid 0 H.inBound_zero, fun _ _ _ => rfl⟩
  have hRf : H.IsRespFam S (fun _ => B) := ⟨hSs, fun _ _ => hBs, fun _ _ _ => rfl⟩
  have hrm := (H.mem_car_sPi hRel).mp hr
  have hfm := (H.mem_car_sPi hRf).mp hf
  have hinner : ∀ a b, H.mem a (H.car S) → H.mem b (H.car S) →
      let T := H.sPi (H.rawApp (H.rawApp r a) b) fun _ =>
        H.rawApp (H.rawApp (H.rawApp (M.val vNameEq [w]) B) (H.rawApp f a)) (H.rawApp f b)
      H.mem T H.propSet ∧
      (T = H.propTrue ↔
        (H.rawApp (H.rawApp r a) b = H.propTrue → H.sEq B (H.rawApp f a) (H.rawApp f b))) := by
    intro a b ha hb
    have hra := (H.mem_rawPi.mp hrm.1).2 a ha
    have hrab := H.mem_USetoid_zero.mp ((H.mem_rawPi.mp ((H.mem_car_sPi hRinner).mp hra).1).2 b hb)
    have hfa := (H.mem_rawPi.mp hfm.1).2 a ha
    have hfb := (H.mem_rawPi.mp hfm.1).2 b hb
    have heq := hCanEq w hw B (H.rawApp f a) (H.rawApp f b) hB hfa hfb
    have hR : H.IsRespFam (H.rawApp (H.rawApp r a) b) (fun _ =>
        H.rawApp (H.rawApp (H.rawApp (M.val vNameEq [w]) B) (H.rawApp f a)) (H.rawApp f b)) :=
      ⟨H.prop_isSetoid hrab, fun _ _ => by
        rw [heq]; split
        · exact H.isSetoid_propTrue
        · exact H.isSetoid_propFalse,
       fun _ _ _ => rfl⟩
    have hcol := H.sPi_prop_collapse hR fun _ _ => by
      rw [heq]; split <;> exact H.mem_propSet.mpr (by simp)
    refine ⟨hcol.1, hcol.2.trans ⟨fun hall hrT => ?_, fun himp p hp => ?_⟩⟩
    · have h1 := hall H.empty (by
        rw [hrT, SemHierarchy.propTrue, SemHierarchy.sDisc, H.car_mkSetoid, H.mem_singleton])
      rw [heq] at h1
      by_cases hs : H.sEq B (H.rawApp f a) (H.rawApp f b)
      · exact hs
      · rw [dite_eq_right hs] at h1; exact False.elim (H.propFalse_ne_propTrue h1)
    · have hrT := (H.prop_proof_irrel hrab hp hp).2.2
      rw [heq, dite_eq_left (himp hrT)]
  have hmid : ∀ a, H.mem a (H.car S) →
      let T := H.sPi S fun b => H.sPi (H.rawApp (H.rawApp r a) b) fun _ =>
        H.rawApp (H.rawApp (H.rawApp (M.val vNameEq [w]) B) (H.rawApp f a)) (H.rawApp f b)
      H.mem T H.propSet ∧
      (T = H.propTrue ↔ ∀ b, H.mem b (H.car S) →
        H.rawApp (H.rawApp r a) b = H.propTrue → H.sEq B (H.rawApp f a) (H.rawApp f b)) := by
    intro a ha
    have hR : H.IsRespFam S (fun b => H.sPi (H.rawApp (H.rawApp r a) b) fun _ =>
        H.rawApp (H.rawApp (H.rawApp (M.val vNameEq [w]) B) (H.rawApp f a)) (H.rawApp f b)) := by
      refine ⟨hSs, fun b hb => H.prop_isSetoid (hinner a b ha hb).1, fun b1 b2 hb12 => ?_⟩
      have hb1 := hSs.sEq_mem_left hb12
      have hb2 := hSs.sEq_mem_right hb12
      have hra := (H.mem_car_sPi hRinner).mp ((H.mem_rawPi.mp hrm.1).2 a ha)
      have hrEq : H.rawApp (H.rawApp r a) b1 = H.rawApp (H.rawApp r a) b2 :=
        (H.sEq_USetoid.mp (hra.2 b1 b2 hb12)).2
      have hfb12 : H.sEq B (H.rawApp f b1) (H.rawApp f b2) := hfm.2 b1 b2 hb12
      have he1 := hCanEq w hw B (H.rawApp f a) (H.rawApp f b1) hB
        ((H.mem_rawPi.mp hfm.1).2 a ha) ((H.mem_rawPi.mp hfm.1).2 b1 hb1)
      have he2 := hCanEq w hw B (H.rawApp f a) (H.rawApp f b2) hB
        ((H.mem_rawPi.mp hfm.1).2 a ha) ((H.mem_rawPi.mp hfm.1).2 b2 hb2)
      have heEq : H.rawApp (H.rawApp (H.rawApp (M.val vNameEq [w]) B) (H.rawApp f a)) (H.rawApp f
        b1) =
          H.rawApp (H.rawApp (H.rawApp (M.val vNameEq [w]) B) (H.rawApp f a)) (H.rawApp f b2) := by
        rw [he1, he2]
        by_cases h1 : H.sEq B (H.rawApp f a) (H.rawApp f b1)
        · rw [dite_eq_left h1, dite_eq_left (hBs.sEq_trans h1 hfb12)]
        · have h2 : ¬ H.sEq B (H.rawApp f a) (H.rawApp f b2) :=
            fun h => h1 (hBs.sEq_trans h (hBs.sEq_symm hfb12))
          rw [dite_eq_right h1, dite_eq_right h2]
      exact H.sPi_congr hrEq fun _ _ => heEq
    have hcol := H.sPi_prop_collapse hR fun b hb => (hinner a b ha hb).1
    exact ⟨hcol.1, hcol.2.trans ⟨fun hall b hb => (hinner a b ha hb).2.mp (hall b hb),
      fun hall b hb => (hinner a b ha hb).2.mpr (hall b hb)⟩⟩
  have hRouter : H.IsRespFam S (fun a => H.sPi S fun b => H.sPi (H.rawApp (H.rawApp r a) b) fun _ =>
      H.rawApp (H.rawApp (H.rawApp (M.val vNameEq [w]) B) (H.rawApp f a)) (H.rawApp f b)) := by
    refine ⟨hSs, fun a ha => H.prop_isSetoid (hmid a ha).1, fun a1 a2 ha12 => ?_⟩
    have ha1 := hSs.sEq_mem_left ha12
    have ha2 := hSs.sEq_mem_right ha12
    have hr12 := hrm.2 a1 a2 ha12
    have hfa12 := hfm.2 a1 a2 ha12
    apply H.sPi_congr rfl
    intro b hb
    have hrEq : H.rawApp (H.rawApp r a1) b = H.rawApp (H.rawApp r a2) b :=
      (H.sEq_USetoid.mp (((H.sEq_sPi hRinner).mp hr12).2.2 b hb)).2
    have he1 := hCanEq w hw B (H.rawApp f a1) (H.rawApp f b) hB
      ((H.mem_rawPi.mp hfm.1).2 a1 ha1) ((H.mem_rawPi.mp hfm.1).2 b hb)
    have he2 := hCanEq w hw B (H.rawApp f a2) (H.rawApp f b) hB
      ((H.mem_rawPi.mp hfm.1).2 a2 ha2) ((H.mem_rawPi.mp hfm.1).2 b hb)
    apply H.sPi_congr hrEq
    intro _ _
    rw [he1, he2]
    by_cases h1 : H.sEq B (H.rawApp f a1) (H.rawApp f b)
    · rw [dite_eq_left h1, dite_eq_left (hBs.sEq_trans (hBs.sEq_symm hfa12) h1)]
    · have h2 : ¬ H.sEq B (H.rawApp f a2) (H.rawApp f b) :=
        fun h => h1 (hBs.sEq_trans hfa12 h)
      rw [dite_eq_right h1, dite_eq_right h2]
  have hcol := H.sPi_prop_collapse hRouter fun a ha => (hmid a ha).1
  exact ⟨hcol.1, hcol.2.trans ⟨fun hall a b ha hb => (hmid a ha).2.mp (hall a ha) b hb,
    fun hall a ha => (hmid a ha).2.mpr fun b hb => hall a b ha hb⟩⟩

private theorem quotLift_ok {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} (hCanEq : HasCanonicalEq H M)
    {u w : Nat} (hu : InBound u) (hw : InBound w) :
    let M' := interpQuot H M
    let v := fun i => [u, w].getD i 0
    H.IsSetoid (evalExpr H M' v [] vQuotLiftType) ∧
    H.mem (M'.val vNameQuotLift [u, w]) (H.car (evalExpr H M' v [] vQuotLiftType)) := by
  intro M' v
  have hCanQ : HasCanonicalQuot H M' := interpQuot_hasCanonicalQuot M
  have hEqM : M'.val vNameEq [w] = M.val vNameEq [w] :=
    interpQuot_lookup_old
      (VName.mkStr1_ne_of_ne (by decide)) (VName.mkStr1_ne_mkStr2 "Eq" "Quot" "mk")
      (VName.mkStr1_ne_mkStr2 "Eq" "Quot" "lift") (VName.mkStr1_ne_mkStr2 "Eq" "Quot" "ind")
  have hRelResp : ∀ S, H.mem S (H.car (H.USetoid u hu)) →
      H.IsRespFam S (fun _ => H.sPi S fun _ => H.USetoid 0 H.inBound_zero) := fun S hS =>
    ⟨H.isSetoid_of_mem_USetoid hS,
     fun _ _ => H.isSetoid_sPi_of_resp ⟨H.isSetoid_of_mem_USetoid hS,
       fun _ _ => H.isSetoid_USetoid 0 H.inBound_zero, fun _ _ _ => rfl⟩,
     fun _ _ _ => rfl⟩
  let sanOf (S r B f : H.Val) : H.Val :=
    H.sPi S fun a => H.sPi S fun b => H.sPi (H.rawApp (H.rawApp r a) b) fun _ =>
      H.rawApp (H.rawApp (H.rawApp (M.val vNameEq [w]) B) (H.rawApp f a)) (H.rawApp f b)
  have hR6 : ∀ S, H.mem S (H.car (H.USetoid u hu)) → ∀ r B,
      H.mem B (H.car (H.USetoid w hw)) → H.IsRespFam (H.sQuot S r) (fun _ =>
        B) := fun S hS r B hB =>
    ⟨H.isSetoid_sQuot (H.isSetoid_of_mem_USetoid hS) r, fun _ _ => H.isSetoid_of_mem_USetoid hB,
     fun _ _ _ => rfl⟩
  have hR5 : ∀ S, H.mem S (H.car (H.USetoid u hu)) →
      ∀ r, H.mem r (H.car (H.sPi S fun _ => H.sPi S fun _ => H.USetoid 0 H.inBound_zero)) →
      ∀ B, H.mem B (H.car (H.USetoid w hw)) →
      ∀ f, H.mem f (H.car (H.sPi S fun _ => B)) →
      H.IsRespFam (sanOf S r B f) (fun _ => H.sPi (H.sQuot S r) fun _ => B) :=
    fun S hS r hr B hB f hf =>
      ⟨H.prop_isSetoid (quotLift_san_isProp hCanEq hu hw hS (hRelResp S hS) hr hB hf).1,
       fun _ _ => H.isSetoid_sPi_of_resp (hR6 S hS r B hB), fun _ _ _ => rfl⟩
  have hsanCongr : ∀ S (hS : H.mem S (H.car (H.USetoid u hu))) r1 r2
      (hr12 : H.sEq (H.sPi S fun _ => H.sPi S fun _ => H.USetoid 0 H.inBound_zero) r1 r2)
      B (hB : H.mem B (H.car (H.USetoid w hw))) f1 f2
      (hf12 : H.sEq (H.sPi S fun _ => B) f1 f2),
      sanOf S r1 B f1 = sanOf S r2 B f2 := by
    intro S hS r1 r2 hr12 B hB f1 f2 hf12
    have hSs := H.isSetoid_of_mem_USetoid hS
    have hBs := H.isSetoid_of_mem_USetoid hB
    have hRf : H.IsRespFam S (fun _ => B) := ⟨hSs, fun _ _ => hBs, fun _ _ _ => rfl⟩
    have hr1 := (H.isSetoid_sPi_of_resp (hRelResp S hS)).sEq_mem_left hr12
    have hr2 := (H.isSetoid_sPi_of_resp (hRelResp S hS)).sEq_mem_right hr12
    have hf1 := (H.isSetoid_sPi_of_resp hRf).sEq_mem_left hf12
    have hf2 := (H.isSetoid_sPi_of_resp hRf).sEq_mem_right hf12
    have hp1 := quotLift_san_isProp hCanEq hu hw hS (hRelResp S hS) hr1 hB hf1
    have hp2 := quotLift_san_isProp hCanEq hu hw hS (hRelResp S hS) hr2 hB hf2
    have hRinner : H.IsRespFam S (fun _ => H.USetoid 0 H.inBound_zero) :=
      ⟨hSs, fun _ _ => H.isSetoid_USetoid 0 H.inBound_zero, fun _ _ _ => rfl⟩
    have hiff : sanOf S r1 B f1 = H.propTrue ↔ sanOf S r2 B f2 = H.propTrue := by
      rw [hp1.2, hp2.2]
      constructor
      · intro h a b ha hb hr2T
        have hrEq : H.rawApp (H.rawApp r1 a) b = H.rawApp (H.rawApp r2 a) b :=
          (H.sEq_USetoid.mp (((H.sEq_sPi hRinner).mp (((H.sEq_sPi (hRelResp S hS)).mp hr12).2.2 a
            ha)).2.2 b hb)).2
        have hfa := ((H.sEq_sPi hRf).mp hf12).2.2 a ha
        have hfb := ((H.sEq_sPi hRf).mp hf12).2.2 b hb
        exact hBs.sEq_trans (hBs.sEq_symm hfa) (hBs.sEq_trans (h a b ha hb (hrEq.trans hr2T)) hfb)
      · intro h a b ha hb hr1T
        have hrEq : H.rawApp (H.rawApp r1 a) b = H.rawApp (H.rawApp r2 a) b :=
          (H.sEq_USetoid.mp (((H.sEq_sPi hRinner).mp (((H.sEq_sPi (hRelResp S hS)).mp hr12).2.2 a
            ha)).2.2 b hb)).2
        have hfa := ((H.sEq_sPi hRf).mp hf12).2.2 a ha
        have hfb := ((H.sEq_sPi hRf).mp hf12).2.2 b hb
        exact hBs.sEq_trans hfa (hBs.sEq_trans (h a b ha hb (hrEq.symm.trans hr1T)) (hBs.sEq_symm
          hfb))
    rcases H.mem_propSet.mp hp1.1 with h1F | h1T <;> rcases H.mem_propSet.mp hp2.1 with h2F | h2T
    · exact h1F.trans h2F.symm
    · exact False.elim (H.propFalse_ne_propTrue (h1F.symm.trans (hiff.mpr h2T)))
    · exact False.elim (H.propFalse_ne_propTrue (h2F.symm.trans (hiff.mp h1T)))
    · exact h1T.trans h2T.symm
  have hR4 : ∀ S (hS : H.mem S (H.car (H.USetoid u hu))) r
      (hr : H.mem r (H.car (H.sPi S fun _ => H.sPi S fun _ => H.USetoid 0 H.inBound_zero)))
      B (hB : H.mem B (H.car (H.USetoid w hw))),
      H.IsRespFam (H.sPi S fun _ => B) (fun f =>
        H.sPi (sanOf S r B f) fun _ => H.sPi (H.sQuot S r) fun _ => B) := by
    intro S hS r hr B hB
    have hRf : H.IsRespFam S (fun _ => B) :=
      ⟨H.isSetoid_of_mem_USetoid hS, fun _ _ => H.isSetoid_of_mem_USetoid hB, fun _ _ _ => rfl⟩
    refine ⟨H.isSetoid_sPi_of_resp hRf, fun f hf =>
      H.isSetoid_sPi_of_resp (hR5 S hS r hr B hB f hf),
      fun f1 f2 hf12 => ?_⟩
    dsimp only
    rw [hsanCongr S hS r r ((H.isSetoid_sPi_of_resp (hRelResp S hS)).sEq_refl hr) B hB f1 f2 hf12]
  have hR3 : ∀ S (hS : H.mem S (H.car (H.USetoid u hu))) r
      (hr : H.mem r (H.car (H.sPi S fun _ => H.sPi S fun _ => H.USetoid 0 H.inBound_zero))),
      H.IsRespFam (H.USetoid w hw) (fun B => H.sPi (H.sPi S fun _ => B) fun f =>
        H.sPi (sanOf S r B f) fun _ => H.sPi (H.sQuot S r) fun _ => B) := fun S hS r hr =>
    ⟨H.isSetoid_USetoid w hw, fun B hB => H.isSetoid_sPi_of_resp (hR4 S hS r hr B hB),
     fun B1 B2 hB12 => by obtain ⟨_, rfl⟩ := H.sEq_USetoid.mp hB12; rfl⟩
  have hR2 : ∀ S (hS : H.mem S (H.car (H.USetoid u hu))),
      H.IsRespFam (H.sPi S fun _ => H.sPi S fun _ => H.USetoid 0 H.inBound_zero) (fun r =>
        H.sPi (H.USetoid w hw) fun B => H.sPi (H.sPi S fun _ => B) fun f =>
          H.sPi (sanOf S r B f) fun _ => H.sPi (H.sQuot S r) fun _ => B) := fun S hS => by
    refine ⟨H.isSetoid_sPi_of_resp (hRelResp S hS),
      fun r hr => H.isSetoid_sPi_of_resp (hR3 S hS r hr), fun r1 r2 hr12 => ?_⟩
    have hqEq := sQuot_congr_r (H.isSetoid_of_mem_USetoid hS) (hRelResp S hS) hr12
    apply H.sPi_congr rfl; intro B hB
    apply H.sPi_congr rfl; intro f hf
    have hRf : H.IsRespFam S (fun _ => B) :=
      ⟨H.isSetoid_of_mem_USetoid hS, fun _ _ => H.isSetoid_of_mem_USetoid hB, fun _ _ _ => rfl⟩
    rw [hsanCongr S hS r1 r2 hr12 B hB f f ((H.isSetoid_sPi_of_resp hRf).sEq_refl hf), hqEq]
  have hR1 : H.IsRespFam (H.USetoid u hu) (fun S =>
      H.sPi (H.sPi S fun _ => H.sPi S fun _ => H.USetoid 0 H.inBound_zero) fun r =>
        H.sPi (H.USetoid w hw) fun B => H.sPi (H.sPi S fun _ => B) fun f =>
          H.sPi (sanOf S r B f) fun _ => H.sPi (H.sQuot S r) fun _ => B) :=
    ⟨H.isSetoid_USetoid u hu, fun S hS => H.isSetoid_sPi_of_resp (hR2 S hS),
     fun S1 S2 hS12 => by obtain ⟨_, rfl⟩ := H.sEq_USetoid.mp hS12; rfl⟩
  have htyEq : evalExpr H M' v [] vQuotLiftType =
      H.sPi (H.USetoid u hu) (fun S =>
        H.sPi (H.sPi S fun _ => H.sPi S fun _ => H.USetoid 0 H.inBound_zero) fun r =>
          H.sPi (H.USetoid w hw) fun B => H.sPi (H.sPi S fun _ => B) fun f =>
            H.sPi (sanOf S r B f) fun _ => H.sPi (H.sQuot S r) fun _ => B) := by
    simp only [vQuotLiftType, vQuotRelTy, vQuotLiftSanity, VExpr.apps, List.foldl_cons,
      List.foldl_nil, evalExpr, VLevel.eval, v, List.getD_cons_zero, List.getD_cons_succ,
      List.map_cons, List.map_nil, evalSort_inBound H hu, evalSort_inBound H hw,
      evalSort_inBound H H.inBound_zero, hEqM]
    apply H.sPi_congr rfl; intro S hS
    apply H.sPi_congr rfl; intro r hr
    apply H.sPi_congr rfl; intro B _
    apply H.sPi_congr rfl; intro f _
    apply H.sPi_congr rfl; intro _ _
    rw [hCanQ.1 u hu S r hS hr]
  rw [htyEq]
  refine ⟨H.isSetoid_sPi_of_resp hR1, ?_⟩
  have hliftVal : M'.val vNameQuotLift [u, w] = H.rawLam (H.car (H.USetoid u hu)) (fun S =>
      H.rawLam (H.car (H.sPi S fun _ => H.sPi S fun _ => H.USetoid 0 H.inBound_zero)) fun r =>
        H.rawLam (H.car (H.USetoid w hw)) fun B =>
          H.rawLam (H.car (H.sPi S fun _ => B)) fun f =>
            H.rawLam (H.car (sanOf S r B f)) fun _ =>
              H.rawLam (H.car (H.sQuot S r)) fun q => H.rawApp f q) := by
    have hne : vNameQuotLift ≠ vNameQuotInd := VName.mkStr2_ne_of_snd_ne (by decide)
    simp only [M', interpQuot, ConstInterp.update, hne, ↓reduceIte, List.getD_cons_zero,
      List.getD_cons_succ]
    exact dite_eq_left ⟨hu, hw⟩
  rw [hliftVal]
  apply H.sLam_mem_sPi hR1; intro S1 S2 hS12
  obtain ⟨hS1, rfl⟩ := H.sEq_USetoid.mp hS12
  apply H.sLam_sEq_sPi (hR2 S1 hS1); intro r1 r2 hr12
  have hr1 := (H.isSetoid_sPi_of_resp (hRelResp S1 hS1)).sEq_mem_left hr12
  have hqEq := sQuot_congr_r (H.isSetoid_of_mem_USetoid hS1) (hRelResp S1 hS1) hr12
  apply H.sLam_sEq_sPi (hR3 S1 hS1 r1 hr1); intro B1 B2 hB12
  obtain ⟨hB1, rfl⟩ := H.sEq_USetoid.mp hB12
  have hRf : H.IsRespFam S1 (fun _ => B1) :=
    ⟨H.isSetoid_of_mem_USetoid hS1, fun _ _ => H.isSetoid_of_mem_USetoid hB1, fun _ _ _ => rfl⟩
  apply H.sLam_sEq_sPi (hR4 S1 hS1 r1 hr1 B1 hB1); intro f1 f2 hf12
  have hf1 := (H.isSetoid_sPi_of_resp hRf).sEq_mem_left hf12
  have hf2 := (H.isSetoid_sPi_of_resp hRf).sEq_mem_right hf12
  have hsanEq := hsanCongr S1 hS1 r1 r2 hr12 B1 hB1 f1 f2 hf12
  rw [← hsanEq, ← hqEq]
  apply H.sLam_sEq_sPi (hR5 S1 hS1 r1 hr1 B1 hB1 f1 hf1); intro h1 h2 hh12
  have hsanProp := quotLift_san_isProp hCanEq hu hw hS1 (hRelResp S1 hS1) hr1 hB1 hf1
  have h1m := (H.prop_isSetoid hsanProp.1).sEq_mem_left hh12
  have hsanT : sanOf S1 r1 B1 f1 = H.propTrue := (H.prop_proof_irrel hsanProp.1 h1m h1m).2.2
  have hsound := hsanProp.2.mp hsanT
  apply H.sLam_sEq_sPi (hR6 S1 hS1 r1 B1 hB1); intro q1 q2 hq12
  have hq1m : H.mem q1 (H.car S1) := by
    have := (H.isSetoid_sQuot (H.isSetoid_of_mem_USetoid hS1) r1).sEq_mem_left hq12
    simpa [SemHierarchy.sQuot, H.car_mkSetoid] using this
  have hq2m : H.mem q2 (H.car S1) := by
    have := (H.isSetoid_sQuot (H.isSetoid_of_mem_USetoid hS1) r1).sEq_mem_right hq12
    simpa [SemHierarchy.sQuot, H.car_mkSetoid] using this
  have hstep1 : H.sEq B1 (H.rawApp f1 q1) (H.rawApp f1 q2) :=
    sQuot_respects_lift (H.isSetoid_of_mem_USetoid hS1) (H.isSetoid_of_mem_USetoid hB1)
      ((H.mem_car_sPi hRf).mp hf1).2 hsound ((H.mem_car_sPi (hRelResp S1 hS1)).mp hr1).1 q1 q2 hq12
  have hstep2 : H.sEq B1 (H.rawApp f1 q2) (H.rawApp f2 q2) :=
    ((H.sEq_sPi hRf).mp hf12).2.2 q2 hq2m
  exact (H.isSetoid_of_mem_USetoid hB1).sEq_trans hstep1 hstep2

private theorem quotLiftDefEq_ok {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {M : ConstInterp H} (hCanEq : HasCanonicalEq H M)
    {u w : Nat} (hu : InBound u) (hw : InBound w) :
    let M' := interpQuot H M
    let v := fun i => [u, w].getD i 0
    H.IsSetoid (evalExpr H M' v [] vQuotLiftDefEq.type) ∧
    H.sEq (evalExpr H M' v [] vQuotLiftDefEq.type)
      (evalExpr H M' v [] vQuotLiftDefEq.lhs) (evalExpr H M' v [] vQuotLiftDefEq.rhs) := by
  intro M' v
  have hCanQ : HasCanonicalQuot H M' := interpQuot_hasCanonicalQuot M
  have hEqM : M'.val vNameEq [w] = M.val vNameEq [w] :=
    interpQuot_lookup_old
      (VName.mkStr1_ne_of_ne (by decide)) (VName.mkStr1_ne_mkStr2 "Eq" "Quot" "mk")
      (VName.mkStr1_ne_mkStr2 "Eq" "Quot" "lift") (VName.mkStr1_ne_mkStr2 "Eq" "Quot" "ind")
  have hRelResp : ∀ S, H.mem S (H.car (H.USetoid u hu)) →
      H.IsRespFam S (fun _ => H.sPi S fun _ => H.USetoid 0 H.inBound_zero) := fun S hS =>
    ⟨H.isSetoid_of_mem_USetoid hS,
     fun _ _ => H.isSetoid_sPi_of_resp ⟨H.isSetoid_of_mem_USetoid hS,
       fun _ _ => H.isSetoid_USetoid 0 H.inBound_zero, fun _ _ _ => rfl⟩,
     fun _ _ _ => rfl⟩
  let sanOf (S r B f : H.Val) : H.Val :=
    H.sPi S fun a => H.sPi S fun b => H.sPi (H.rawApp (H.rawApp r a) b) fun _ =>
      H.rawApp (H.rawApp (H.rawApp (M.val vNameEq [w]) B) (H.rawApp f a)) (H.rawApp f b)
  have hR6 : ∀ S, H.mem S (H.car (H.USetoid u hu)) → ∀ B,
      H.mem B (H.car (H.USetoid w hw)) → H.IsRespFam S (fun _ => B) := fun S hS B hB =>
    ⟨H.isSetoid_of_mem_USetoid hS, fun _ _ => H.isSetoid_of_mem_USetoid hB, fun _ _ _ => rfl⟩
  have hR5 : ∀ S (hS : H.mem S (H.car (H.USetoid u hu))) r
      (hr : H.mem r (H.car (H.sPi S fun _ => H.sPi S fun _ => H.USetoid 0 H.inBound_zero)))
      B (hB : H.mem B (H.car (H.USetoid w hw))) f (hf : H.mem f (H.car (H.sPi S fun _ => B))),
      H.IsRespFam (sanOf S r B f) (fun _ => H.sPi S fun _ => B) := fun S hS r hr B hB f hf =>
    ⟨H.prop_isSetoid (quotLift_san_isProp hCanEq hu hw hS (hRelResp S hS) hr hB hf).1,
     fun _ _ => H.isSetoid_sPi_of_resp (hR6 S hS B hB), fun _ _ _ => rfl⟩
  have hsanCongr : ∀ S (hS : H.mem S (H.car (H.USetoid u hu))) r1 r2
      (hr12 : H.sEq (H.sPi S fun _ => H.sPi S fun _ => H.USetoid 0 H.inBound_zero) r1 r2)
      B (hB : H.mem B (H.car (H.USetoid w hw))) f1 f2
      (hf12 : H.sEq (H.sPi S fun _ => B) f1 f2),
      sanOf S r1 B f1 = sanOf S r2 B f2 := by
    intro S hS r1 r2 hr12 B hB f1 f2 hf12
    have hSs := H.isSetoid_of_mem_USetoid hS
    have hBs := H.isSetoid_of_mem_USetoid hB
    have hRf := hR6 S hS B hB
    have hr1 := (H.isSetoid_sPi_of_resp (hRelResp S hS)).sEq_mem_left hr12
    have hr2 := (H.isSetoid_sPi_of_resp (hRelResp S hS)).sEq_mem_right hr12
    have hf1 := (H.isSetoid_sPi_of_resp hRf).sEq_mem_left hf12
    have hf2 := (H.isSetoid_sPi_of_resp hRf).sEq_mem_right hf12
    have hp1 := quotLift_san_isProp hCanEq hu hw hS (hRelResp S hS) hr1 hB hf1
    have hp2 := quotLift_san_isProp hCanEq hu hw hS (hRelResp S hS) hr2 hB hf2
    have hRinner : H.IsRespFam S (fun _ => H.USetoid 0 H.inBound_zero) :=
      ⟨hSs, fun _ _ => H.isSetoid_USetoid 0 H.inBound_zero, fun _ _ _ => rfl⟩
    have hiff : sanOf S r1 B f1 = H.propTrue ↔ sanOf S r2 B f2 = H.propTrue := by
      rw [hp1.2, hp2.2]
      constructor
      · intro h a b ha hb hr2T
        have hrEq : H.rawApp (H.rawApp r1 a) b = H.rawApp (H.rawApp r2 a) b :=
          (H.sEq_USetoid.mp (((H.sEq_sPi hRinner).mp (((H.sEq_sPi (hRelResp S hS)).mp hr12).2.2 a
            ha)).2.2 b hb)).2
        have hfa := ((H.sEq_sPi hRf).mp hf12).2.2 a ha
        have hfb := ((H.sEq_sPi hRf).mp hf12).2.2 b hb
        exact hBs.sEq_trans (hBs.sEq_symm hfa) (hBs.sEq_trans (h a b ha hb (hrEq.trans hr2T)) hfb)
      · intro h a b ha hb hr1T
        have hrEq : H.rawApp (H.rawApp r1 a) b = H.rawApp (H.rawApp r2 a) b :=
          (H.sEq_USetoid.mp (((H.sEq_sPi hRinner).mp (((H.sEq_sPi (hRelResp S hS)).mp hr12).2.2 a
            ha)).2.2 b hb)).2
        have hfa := ((H.sEq_sPi hRf).mp hf12).2.2 a ha
        have hfb := ((H.sEq_sPi hRf).mp hf12).2.2 b hb
        exact hBs.sEq_trans hfa (hBs.sEq_trans (h a b ha hb (hrEq.symm.trans hr1T)) (hBs.sEq_symm
          hfb))
    rcases H.mem_propSet.mp hp1.1 with h1F | h1T <;> rcases H.mem_propSet.mp hp2.1 with h2F | h2T
    · exact h1F.trans h2F.symm
    · exact False.elim (H.propFalse_ne_propTrue (h1F.symm.trans (hiff.mpr h2T)))
    · exact False.elim (H.propFalse_ne_propTrue (h2F.symm.trans (hiff.mp h1T)))
    · exact h1T.trans h2T.symm
  have hR4 : ∀ S (hS : H.mem S (H.car (H.USetoid u hu))) r
      (hr : H.mem r (H.car (H.sPi S fun _ => H.sPi S fun _ => H.USetoid 0 H.inBound_zero)))
      B (hB : H.mem B (H.car (H.USetoid w hw))),
      H.IsRespFam (H.sPi S fun _ => B) (fun f =>
        H.sPi (sanOf S r B f) fun _ => H.sPi S fun _ => B) := fun S hS r hr B hB =>
    ⟨H.isSetoid_sPi_of_resp (hR6 S hS B hB),
     fun f hf => H.isSetoid_sPi_of_resp (hR5 S hS r hr B hB f hf), fun f1 f2 hf12 => by
      dsimp only
      rw [hsanCongr S hS r r ((H.isSetoid_sPi_of_resp (hRelResp S hS)).sEq_refl hr) B hB f1 f2
        hf12]⟩
  have hR3 : ∀ S (hS : H.mem S (H.car (H.USetoid u hu))) r
      (hr : H.mem r (H.car (H.sPi S fun _ => H.sPi S fun _ => H.USetoid 0 H.inBound_zero))),
      H.IsRespFam (H.USetoid w hw) (fun B => H.sPi (H.sPi S fun _ => B) fun f =>
        H.sPi (sanOf S r B f) fun _ => H.sPi S fun _ => B) := fun S hS r hr =>
    ⟨H.isSetoid_USetoid w hw, fun B hB => H.isSetoid_sPi_of_resp (hR4 S hS r hr B hB),
     fun B1 B2 hB12 => by obtain ⟨_, rfl⟩ := H.sEq_USetoid.mp hB12; rfl⟩
  have hR2 : ∀ S (hS : H.mem S (H.car (H.USetoid u hu))),
      H.IsRespFam (H.sPi S fun _ => H.sPi S fun _ => H.USetoid 0 H.inBound_zero) (fun r =>
        H.sPi (H.USetoid w hw) fun B => H.sPi (H.sPi S fun _ => B) fun f =>
          H.sPi (sanOf S r B f) fun _ => H.sPi S fun _ => B) := fun S hS =>
    ⟨H.isSetoid_sPi_of_resp (hRelResp S hS), fun r hr => H.isSetoid_sPi_of_resp (hR3 S hS r hr),
     fun r1 r2 hr12 => by
       apply H.sPi_congr rfl; intro B hB
       apply H.sPi_congr rfl; intro f hf
       rw [hsanCongr S hS r1 r2 hr12 B hB f f ((H.isSetoid_sPi_of_resp (hR6 S hS B hB)).sEq_refl
         hf)]⟩
  have hR1 : H.IsRespFam (H.USetoid u hu) (fun S =>
      H.sPi (H.sPi S fun _ => H.sPi S fun _ => H.USetoid 0 H.inBound_zero) fun r =>
        H.sPi (H.USetoid w hw) fun B => H.sPi (H.sPi S fun _ => B) fun f =>
          H.sPi (sanOf S r B f) fun _ => H.sPi S fun _ => B) :=
    ⟨H.isSetoid_USetoid u hu, fun S hS => H.isSetoid_sPi_of_resp (hR2 S hS),
     fun S1 S2 hS12 => by obtain ⟨_, rfl⟩ := H.sEq_USetoid.mp hS12; rfl⟩
  have hliftVal : M'.val vNameQuotLift [u, w] = H.rawLam (H.car (H.USetoid u hu)) (fun S =>
      H.rawLam (H.car (H.sPi S fun _ => H.sPi S fun _ => H.USetoid 0 H.inBound_zero)) fun r =>
        H.rawLam (H.car (H.USetoid w hw)) fun B =>
          H.rawLam (H.car (H.sPi S fun _ => B)) fun f =>
            H.rawLam (H.car (sanOf S r B f)) fun _ =>
              H.rawLam (H.car (H.sQuot S r)) fun q => H.rawApp f q) := by
    have hne : vNameQuotLift ≠ vNameQuotInd := VName.mkStr2_ne_of_snd_ne (by decide)
    simp only [M', interpQuot, ConstInterp.update, hne, ↓reduceIte, List.getD_cons_zero,
      List.getD_cons_succ]
    exact dite_eq_left ⟨hu, hw⟩
  simp only [vQuotLiftDefEq, vQuotRelTy, vQuotLiftSanity, VExpr.lams, VExpr.foralls, VExpr.apps,
    List.foldr_cons, List.foldr_nil, List.foldl_cons, List.foldl_nil, evalExpr, VLevel.eval, v,
    List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil,
    evalSort_inBound H hu, evalSort_inBound H hw, evalSort_inBound H H.inBound_zero, hEqM]
  refine ⟨H.isSetoid_sPi_of_resp hR1, ?_⟩
  apply H.sLam_sEq_sPi hR1; intro S1 S2 hS12
  obtain ⟨hS1, rfl⟩ := H.sEq_USetoid.mp hS12
  apply H.sLam_sEq_sPi (hR2 S1 hS1); intro r1 r2 hr12
  have hr1 := (H.isSetoid_sPi_of_resp (hRelResp S1 hS1)).sEq_mem_left hr12
  apply H.sLam_sEq_sPi (hR3 S1 hS1 r1 hr1); intro B1 B2 hB12
  obtain ⟨hB1, rfl⟩ := H.sEq_USetoid.mp hB12
  apply H.sLam_sEq_sPi (hR4 S1 hS1 r1 hr1 B1 hB1); intro f1 f2 hf12
  have hf1 := (H.isSetoid_sPi_of_resp (hR6 S1 hS1 B1 hB1)).sEq_mem_left hf12
  have hsanEq := hsanCongr S1 hS1 r1 r2 hr12 B1 hB1 f1 f2 hf12
  change H.sEq (H.sPi (sanOf S1 r1 B1 f1) fun _ => H.sPi S1 fun _ => B1)
    (H.rawLam (H.car (sanOf S1 r1 B1 f1)) _) (H.rawLam (H.car (sanOf S1 r2 B1 f2)) _)
  rw [← hsanEq]
  apply H.sLam_sEq_sPi (hR5 S1 hS1 r1 hr1 B1 hB1 f1 hf1); intro h1 h2 hh12
  have h1m := (hR5 S1 hS1 r1 hr1 B1 hB1 f1 hf1).1.sEq_mem_left hh12
  apply H.sLam_sEq_sPi (hR6 S1 hS1 B1 hB1); intro a1 a2 ha12
  have ha1 := (H.isSetoid_of_mem_USetoid hS1).sEq_mem_left ha12
  rw [hCanQ.2 u hu S1 r1 a1 hS1 hr1 ha1, hliftVal, H.rawApp_rawLam hS1, H.rawApp_rawLam hr1,
    H.rawApp_rawLam hB1, H.rawApp_rawLam hf1, H.rawApp_rawLam h1m,
    H.rawApp_rawLam (by simpa [SemHierarchy.sQuot, H.car_mkSetoid] using ha1)]
  exact H.sApp_sEq (hR6 S1 hS1 B1 hB1) hf12 ha12

private theorem quotIndDefEq_ok {InBound : Nat → Prop} {H : SemHierarchy InBound}
    (M : ConstInterp H) {u : Nat} (hu : InBound u) :
    let M' := interpQuot H M
    let v := fun i => [u].getD i 0
    H.IsSetoid (evalExpr H M' v [] vQuotIndDefEq.type) ∧
    H.sEq (evalExpr H M' v [] vQuotIndDefEq.type)
      (evalExpr H M' v [] vQuotIndDefEq.lhs) (evalExpr H M' v [] vQuotIndDefEq.rhs) := by
  intro M' v
  have hCanQ : HasCanonicalQuot H M' := interpQuot_hasCanonicalQuot M
  have hRelResp : ∀ S, H.mem S (H.car (H.USetoid u hu)) →
      H.IsRespFam S (fun _ => H.sPi S fun _ => H.USetoid 0 H.inBound_zero) := fun S hS =>
    ⟨H.isSetoid_of_mem_USetoid hS,
     fun _ _ => H.isSetoid_sPi_of_resp ⟨H.isSetoid_of_mem_USetoid hS,
       fun _ _ => H.isSetoid_USetoid 0 H.inBound_zero, fun _ _ _ => rfl⟩,
     fun _ _ _ => rfl⟩
  have htyProp : evalExpr H M' v [] vQuotIndDefEq.type = H.propTrue := by
    simp only [vQuotIndDefEq, vQuotRelTy, VExpr.foralls, VExpr.apps, List.foldr_cons,
      List.foldr_nil,
      List.foldl_cons, List.foldl_nil, evalExpr, VLevel.eval, v, List.getD_cons_zero,
      List.getD_cons_succ, List.map_cons, List.map_nil, evalSort_inBound H hu,
      evalSort_inBound H H.inBound_zero]
    apply sPi_eq_propTrue_of_all (H.isSetoid_USetoid u hu); intro S hS
    apply sPi_eq_propTrue_of_all (H.isSetoid_sPi_of_resp (hRelResp S hS)); intro r hr
    rw [hCanQ.1 u hu S r hS hr]
    have hBetaResp : H.IsRespFam (H.sQuot S r) (fun _ => H.USetoid 0 H.inBound_zero) :=
      ⟨H.isSetoid_sQuot (H.isSetoid_of_mem_USetoid hS) r,
       fun _ _ => H.isSetoid_USetoid 0 H.inBound_zero, fun _ _ _ => rfl⟩
    apply sPi_eq_propTrue_of_all (H.isSetoid_sPi_of_resp hBetaResp); intro β hβ
    have hβraw := (H.mem_car_sPi hBetaResp).mp hβ
    have hAllResp : H.IsRespFam S (fun a => H.rawApp β
        (H.rawApp (H.rawApp (H.rawApp (M'.val vNameQuotMk [u]) S) r) a)) := by
      refine ⟨H.isSetoid_of_mem_USetoid hS, fun a ha => ?_, fun a1 a2 ha12 => ?_⟩
      · dsimp only
        rw [hCanQ.2 u hu S r a hS hr ha]
        exact H.isSetoid_of_mem_USetoid ((H.mem_rawPi.mp hβraw.1).2 a
          (by simpa [SemHierarchy.sQuot, H.car_mkSetoid] using ha))
      · dsimp only
        have h1 := (H.isSetoid_of_mem_USetoid hS).sEq_mem_left ha12
        have h2 := (H.isSetoid_of_mem_USetoid hS).sEq_mem_right ha12
        rw [hCanQ.2 u hu S r a1 hS hr h1, hCanQ.2 u hu S r a2 hS hr h2]
        have hqEq : H.sEq (H.sQuot S r) a1 a2 := by
          rw [SemHierarchy.sQuot, H.sEq_mkSetoid, H.mem_sep]
          exact ⟨H.pair_mem_prod.mpr ⟨h1, h2⟩,
            by rw [H.fst_pair, H.snd_pair]; exact .base (Or.inl ha12)⟩
        exact (H.sEq_USetoid.mp (hβraw.2 a1 a2 hqEq)).2
    apply sPi_eq_propTrue_of_all (H.isSetoid_sPi_of_resp hAllResp); intro h hh
    have hhraw := (H.mem_car_sPi hAllResp).mp hh
    apply sPi_eq_propTrue_of_all (H.isSetoid_of_mem_USetoid hS); intro a ha
    have hha := (H.mem_rawPi.mp hhraw.1).2 a ha
    rw [hCanQ.2 u hu S r a hS hr ha] at hha ⊢
    have hβaProp := H.mem_USetoid_zero.mp ((H.mem_rawPi.mp hβraw.1).2 a
      (by simpa [SemHierarchy.sQuot, H.car_mkSetoid] using ha))
    exact (H.prop_proof_irrel hβaProp hha hha).2.2
  have hlhsEmpty : evalExpr H M' v [] vQuotIndDefEq.lhs = H.empty := by
    have hindEmpty : M'.val vNameQuotInd [u] = H.empty := by
      simp only [M', interpQuot, ConstInterp.update, ↓reduceIte]
      split
      · simp only [H.rawLam_const_empty]
      · rfl
    simp only [vQuotIndDefEq, vQuotRelTy, VExpr.lams, VExpr.apps, List.foldr_cons, List.foldr_nil,
      List.foldl_cons, List.foldl_nil, evalExpr, VLevel.eval, v, List.getD_cons_zero,
      List.getD_cons_succ, List.map_cons, List.map_nil, hindEmpty, H.rawApp_empty,
      H.rawLam_const_empty]
  have hrhsEmpty : evalExpr H M' v [] vQuotIndDefEq.rhs = H.empty := by
    simp only [vQuotIndDefEq, vQuotRelTy, VExpr.lams, VExpr.apps, List.foldr_cons, List.foldr_nil,
      List.foldl_cons, List.foldl_nil, evalExpr, VLevel.eval, v, List.getD_cons_zero,
      List.getD_cons_succ, List.map_cons, List.map_nil, evalSort_inBound H hu,
      evalSort_inBound H H.inBound_zero]
    apply H.ext; intro p
    refine ⟨fun hp => ?_, fun h => False.elim (H.not_mem_empty p h)⟩
    obtain ⟨S, hS, z1, hz1, _⟩ := H.mem_rawLam.mp hp
    obtain ⟨r, hr, z2, hz2, _⟩ := H.mem_rawLam.mp hz1
    rw [hCanQ.1 u hu S r hS hr] at hz2
    obtain ⟨β, hβ, z3, hz3, _⟩ := H.mem_rawLam.mp hz2
    obtain ⟨h, hh, z4, hz4, _⟩ := H.mem_rawLam.mp hz3
    obtain ⟨a, ha, z5, hz5, _⟩ := H.mem_rawLam.mp hz4
    have hBetaResp : H.IsRespFam (H.sQuot S r) (fun _ => H.USetoid 0 H.inBound_zero) :=
      ⟨H.isSetoid_sQuot (H.isSetoid_of_mem_USetoid hS) r,
       fun _ _ => H.isSetoid_USetoid 0 H.inBound_zero, fun _ _ _ => rfl⟩
    have hβraw := (H.mem_car_sPi hBetaResp).mp hβ
    have hAllResp : H.IsRespFam S (fun x => H.rawApp β
        (H.rawApp (H.rawApp (H.rawApp (M'.val vNameQuotMk [u]) S) r) x)) := by
      refine ⟨H.isSetoid_of_mem_USetoid hS, fun x hx => ?_, fun x1 x2 hx12 => ?_⟩
      · dsimp only
        rw [hCanQ.2 u hu S r x hS hr hx]
        exact H.isSetoid_of_mem_USetoid ((H.mem_rawPi.mp hβraw.1).2 x
          (by simpa [SemHierarchy.sQuot, H.car_mkSetoid] using hx))
      · dsimp only
        have h1 := (H.isSetoid_of_mem_USetoid hS).sEq_mem_left hx12
        have h2 := (H.isSetoid_of_mem_USetoid hS).sEq_mem_right hx12
        rw [hCanQ.2 u hu S r x1 hS hr h1, hCanQ.2 u hu S r x2 hS hr h2]
        have hqEq : H.sEq (H.sQuot S r) x1 x2 := by
          rw [SemHierarchy.sQuot, H.sEq_mkSetoid, H.mem_sep]
          exact ⟨H.pair_mem_prod.mpr ⟨h1, h2⟩,
            by rw [H.fst_pair, H.snd_pair]; exact .base (Or.inl hx12)⟩
        exact (H.sEq_USetoid.mp (hβraw.2 x1 x2 hqEq)).2
    have hha := (H.mem_rawPi.mp ((H.mem_car_sPi hAllResp).mp hh).1).2 a ha
    rw [hCanQ.2 u hu S r a hS hr ha] at hha
    have hβaProp := H.mem_USetoid_zero.mp ((H.mem_rawPi.mp hβraw.1).2 a
      (by simpa [SemHierarchy.sQuot, H.car_mkSetoid] using ha))
    have he := (H.prop_proof_irrel hβaProp hha hha).1
    rw [he] at hz5
    exact False.elim (H.not_mem_empty z5 hz5)
  rw [htyProp, hlhsEmpty, hrhsEmpty]
  exact ⟨H.isSetoid_propTrue, by
    rw [SemHierarchy.propTrue, H.sEq_sDisc]; exact ⟨H.mem_singleton.mpr rfl, rfl⟩⟩

private theorem quotInd_ok {InBound : Nat → Prop} {H : SemHierarchy InBound}
    (M : ConstInterp H) {u : Nat} (hu : InBound u) :
    let M' := interpQuot H M
    let v := fun i => [u].getD i 0
    H.IsSetoid (evalExpr H M' v [] vQuotIndType) ∧
    H.mem (M'.val vNameQuotInd [u]) (H.car (evalExpr H M' v [] vQuotIndType)) := by
  intro M' v
  have hCanQ : HasCanonicalQuot H M' := interpQuot_hasCanonicalQuot M
  have hRelResp : ∀ {S : H.Val}, H.mem S (H.car (H.USetoid u hu)) →
      H.IsRespFam S (fun _ => H.sPi S fun _ => H.USetoid 0 H.inBound_zero) := fun hS =>
    ⟨H.isSetoid_of_mem_USetoid hS,
     fun _ _ => H.isSetoid_sPi_of_resp ⟨H.isSetoid_of_mem_USetoid hS,
       fun _ _ => H.isSetoid_USetoid 0 H.inBound_zero, fun _ _ _ => rfl⟩,
     fun _ _ _ => rfl⟩
  have htyProp : evalExpr H M' v [] vQuotIndType = H.propTrue := by
    simp only [vQuotIndType, vQuotRelTy, VExpr.apps, List.foldl_cons, List.foldl_nil,
      evalExpr, VLevel.eval, v, List.getD_cons_zero, List.getD_cons_succ, List.map_cons,
      List.map_nil, evalSort_inBound H hu, evalSort_inBound H H.inBound_zero]
    apply sPi_eq_propTrue_of_all (H.isSetoid_USetoid u hu); intro S hS
    apply sPi_eq_propTrue_of_all (H.isSetoid_sPi_of_resp (hRelResp hS)); intro r hr
    have hBetaResp : H.IsRespFam (H.sQuot S r) (fun _ => H.USetoid 0 H.inBound_zero) :=
      ⟨H.isSetoid_sQuot (H.isSetoid_of_mem_USetoid hS) r,
       fun _ _ => H.isSetoid_USetoid 0 H.inBound_zero, fun _ _ _ => rfl⟩
    rw [hCanQ.1 u hu S r hS hr]
    apply sPi_eq_propTrue_of_all (H.isSetoid_sPi_of_resp hBetaResp); intro β hβ
    have hβraw := (H.mem_car_sPi hBetaResp).mp hβ
    have hAllResp : H.IsRespFam S (fun a => H.rawApp β
        (H.rawApp (H.rawApp (H.rawApp (M'.val vNameQuotMk [u]) S) r) a)) := by
      refine ⟨H.isSetoid_of_mem_USetoid hS, fun a ha => ?_, fun a1 a2 ha12 => ?_⟩
      · dsimp only
        rw [hCanQ.2 u hu S r a hS hr ha]
        exact H.isSetoid_of_mem_USetoid ((H.mem_rawPi.mp hβraw.1).2 a
          (by simpa [SemHierarchy.sQuot, H.car_mkSetoid] using ha))
      · dsimp only
        have h1 := (H.isSetoid_of_mem_USetoid hS).sEq_mem_left ha12
        have h2 := (H.isSetoid_of_mem_USetoid hS).sEq_mem_right ha12
        rw [hCanQ.2 u hu S r a1 hS hr h1, hCanQ.2 u hu S r a2 hS hr h2]
        have hqEq : H.sEq (H.sQuot S r) a1 a2 := by
          rw [SemHierarchy.sQuot, H.sEq_mkSetoid, H.mem_sep]
          exact ⟨H.pair_mem_prod.mpr ⟨h1, h2⟩,
            by rw [H.fst_pair, H.snd_pair]; exact .base (Or.inl ha12)⟩
        exact (H.sEq_USetoid.mp (hβraw.2 a1 a2 hqEq)).2
    apply sPi_eq_propTrue_of_all (H.isSetoid_sPi_of_resp hAllResp); intro h hh
    have hhraw := (H.mem_car_sPi hAllResp).mp hh
    apply sPi_eq_propTrue_of_all (H.isSetoid_sQuot (H.isSetoid_of_mem_USetoid hS) r);
      intro q hq
    have hqS : H.mem q (H.car S) := by simpa [SemHierarchy.sQuot, H.car_mkSetoid] using hq
    have hβqProp : H.mem (H.rawApp β q) H.propSet :=
      H.mem_USetoid_zero.mp ((H.mem_rawPi.mp hβraw.1).2 q hq)
    have hhq := (H.mem_rawPi.mp hhraw.1).2 q hqS
    rw [hCanQ.2 u hu S r q hS hr hqS] at hhq
    exact (H.prop_proof_irrel hβqProp hhq hhq).2.2
  rw [htyProp]
  refine ⟨H.isSetoid_propTrue, ?_⟩
  have hindEmpty : M'.val vNameQuotInd [u] = H.empty := by
    simp only [M', interpQuot, ConstInterp.update, ↓reduceIte]
    split
    · simp only [H.rawLam_const_empty]
    · rfl
  rw [hindEmpty, SemHierarchy.propTrue, SemHierarchy.sDisc, H.car_mkSetoid, H.mem_singleton]

private theorem quotMk_ok {InBound : Nat → Prop} {H : SemHierarchy InBound}
    (M : ConstInterp H) {u : Nat} (hu : InBound u) :
    let M' := interpQuot H M
    let v := fun i => [u].getD i 0
    H.IsSetoid (evalExpr H M' v [] vQuotMkType) ∧
    H.mem (M'.val vNameQuotMk [u]) (H.car (evalExpr H M' v [] vQuotMkType)) := by
  intro M' v
  have hCanQ : HasCanonicalQuot H M' := interpQuot_hasCanonicalQuot M
  have h4 : vNameQuotMk ≠ vNameQuotInd := VName.mkStr2_ne_of_snd_ne (by decide)
  have h5 : vNameQuotMk ≠ vNameQuotLift := VName.mkStr2_ne_of_snd_ne (by decide)
  have hRelResp : ∀ {S : H.Val}, H.mem S (H.car (H.USetoid u hu)) →
      H.IsRespFam S (fun _ => H.sPi S fun _ => H.USetoid 0 H.inBound_zero) := fun hS =>
    ⟨H.isSetoid_of_mem_USetoid hS,
     fun _ _ => H.isSetoid_sPi_of_resp ⟨H.isSetoid_of_mem_USetoid hS,
       fun _ _ => H.isSetoid_USetoid 0 H.inBound_zero, fun _ _ _ => rfl⟩,
     fun _ _ _ => rfl⟩
  have hR3 : ∀ S, H.mem S (H.car (H.USetoid u hu)) →
      ∀ r, H.mem r (H.car (H.sPi S fun _ => H.sPi S fun _ =>
        H.USetoid 0 H.inBound_zero)) →
      H.IsRespFam S (fun _ => H.sQuot S r) := fun S hS r _ =>
    ⟨H.isSetoid_of_mem_USetoid hS,
     fun _ _ => H.isSetoid_sQuot (H.isSetoid_of_mem_USetoid hS) r, fun _ _ _ => rfl⟩
  have hR2 : ∀ S, H.mem S (H.car (H.USetoid u hu)) →
      H.IsRespFam (H.sPi S fun _ => H.sPi S fun _ => H.USetoid 0 H.inBound_zero)
        (fun r => H.sPi S fun _ => H.sQuot S r) := fun S hS =>
    ⟨H.isSetoid_sPi_of_resp (hRelResp hS),
     fun r hr => H.isSetoid_sPi_of_resp (hR3 S hS r hr),
     fun r1 r2 hr12 => by
       dsimp only
       rw [sQuot_congr_r (H.isSetoid_of_mem_USetoid hS) (hRelResp hS) hr12]⟩
  have hR1 : H.IsRespFam (H.USetoid u hu) (fun S =>
      H.sPi (H.sPi S fun _ => H.sPi S fun _ => H.USetoid 0 H.inBound_zero)
        (fun r => H.sPi S fun _ => H.sQuot S r)) :=
    ⟨H.isSetoid_USetoid u hu, fun S hS => H.isSetoid_sPi_of_resp (hR2 S hS),
     fun S1 S2 h12 => by obtain ⟨_, rfl⟩ := H.sEq_USetoid.mp h12; rfl⟩
  have htyEq : evalExpr H M' v [] vQuotMkType =
      H.sPi (H.USetoid u hu) (fun S =>
        H.sPi (H.sPi S fun _ => H.sPi S fun _ => H.USetoid 0 H.inBound_zero)
          (fun r => H.sPi S fun _ => H.sQuot S r)) := by
    simp only [vQuotMkType, vQuotRelTy, VExpr.apps, List.foldl_cons, List.foldl_nil,
      evalExpr, VLevel.eval, v, List.getD_cons_zero, List.getD_cons_succ, List.map_cons,
      List.map_nil, evalSort_inBound H hu, evalSort_inBound H H.inBound_zero]
    apply H.sPi_congr rfl; intro S hS
    apply H.sPi_congr rfl; intro r hr
    apply H.sPi_congr rfl; intro _ _
    exact hCanQ.1 u hu S r hS hr
  rw [htyEq]
  refine ⟨H.isSetoid_sPi_of_resp hR1, ?_⟩
  have hmk : M'.val vNameQuotMk [u] = H.rawLam (H.car (H.USetoid u hu)) (fun S =>
      H.rawLam (H.car (H.sPi S fun _ => H.sPi S fun _ => H.USetoid 0 H.inBound_zero))
        (fun _ => H.rawLam (H.car S) fun a => a)) := by
    simp only [M', interpQuot, ConstInterp.update, h4, h5, ↓reduceIte,
      List.getD_cons_zero]
    exact dite_eq_left hu
  rw [hmk]
  apply H.sLam_mem_sPi hR1; intro S1 S2 hS12
  obtain ⟨hS1, rfl⟩ := H.sEq_USetoid.mp hS12
  apply H.sLam_sEq_sPi (hR2 S1 hS1); intro r1 r2 hr12
  apply H.sLam_sEq_sPi (hR3 S1 hS1 r1
    ((H.isSetoid_sPi_of_resp (hRelResp hS1)).sEq_mem_left hr12))
  intro a1 a2 ha12
  rw [SemHierarchy.sQuot, H.sEq_mkSetoid, H.mem_sep]
  exact ⟨H.pair_mem_prod.mpr ⟨(H.isSetoid_of_mem_USetoid hS1).sEq_mem_left ha12,
    (H.isSetoid_of_mem_USetoid hS1).sEq_mem_right ha12⟩,
    by rw [H.fst_pair, H.snd_pair]; exact .base (Or.inl ha12)⟩

/-- Extension preservation for `VEnv.addQuot` (`Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`,
`vQuotLiftDefEq`, `vQuotIndDefEq`) when `Eq` has canonical semantics! -/
theorem envModel_addQuot {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud bud' : VBudget} {env : VEnv} {M : ConstInterp H}
    (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hp : QuotPrecond env) (hCanEq : HasCanonicalEq H M)
    (hbudC : ∀ c us, c ≠ vNameQuot → c ≠ vNameQuotMk → c ≠ vNameQuotLift → c ≠ vNameQuotInd →
      bud'.okConst c us → bud.okConst c us)
    (hbudD : ∀ df us, df ≠ vQuotLiftDefEq → df ≠ vQuotIndDefEq →
      bud'.okDefEq df us → bud.okDefEq df us)
    (hbudQ : ∀ u, (bud'.okConst vNameQuot [u] ∨ bud'.okConst vNameQuotMk [u] ∨
        bud'.okConst vNameQuotInd [u] ∨ bud'.okDefEq vQuotIndDefEq [u]) → InBound u)
    (hbudL : ∀ u w, (bud'.okConst vNameQuotLift [u, w] ∨ bud'.okDefEq vQuotLiftDefEq [u, w]) →
        InBound u ∧ InBound w) :
    EnvModel H bud' env.addQuot (interpQuot H M) := by
  let M' := interpQuot H M
  have hqInit := VEnv.quotInitialized_addQuot env
  have hRelResp : ∀ {u : Nat} (hu : InBound u) {S : H.Val},
      H.mem S (H.car (H.USetoid u hu)) →
      H.IsRespFam S (fun _ => H.sPi S fun _ => H.USetoid 0 H.inBound_zero) := fun hu S hS =>
    ⟨H.isSetoid_of_mem_USetoid hS,
     fun _ _ => H.isSetoid_sPi_of_resp ⟨H.isSetoid_of_mem_USetoid hS,
       fun _ _ => H.isSetoid_USetoid 0 H.inBound_zero, fun _ _ _ => rfl⟩,
     fun _ _ _ => rfl⟩
  refine ⟨?_, ?_⟩
  · intro c ci us hc hlen hok
    by_cases hInd : c = vNameQuotInd
    · subst hInd; rw [hqInit.2.2.2.1] at hc; cases hc
      match us, hlen with
      | [u], _ =>
        exact quotInd_ok M (hbudQ u (Or.inr (Or.inr (Or.inl hok))))
    · by_cases hLift : c = vNameQuotLift
      · subst hLift; rw [hqInit.2.2.1] at hc; cases hc
        match us, hlen with
        | [u, w], _ =>
          obtain ⟨hu, hw⟩ := hbudL u w (Or.inl hok)
          exact quotLift_ok hCanEq hu hw
      · by_cases hMk : c = vNameQuotMk
        · subst hMk; rw [hqInit.2.1] at hc; cases hc
          match us, hlen with
          | [u], _ =>
            exact quotMk_ok M (hbudQ u (Or.inr (Or.inl hok)))
        · by_cases hQ : c = vNameQuot
          · subst hQ; rw [hqInit.1] at hc; cases hc
            match us, hlen with
            | [u], _ =>
              have hu : InBound u := hbudQ u (Or.inl hok)
              have h1 : vNameQuot ≠ vNameQuotInd := VName.mkStr1_ne_mkStr2 "Quot" "Quot" "ind"
              have h2 : vNameQuot ≠ vNameQuotLift := VName.mkStr1_ne_mkStr2 "Quot" "Quot" "lift"
              have h3 : vNameQuot ≠ vNameQuotMk := VName.mkStr1_ne_mkStr2 "Quot" "Quot" "mk"
              have hR2 : ∀ S, H.mem S (H.car (H.USetoid u hu)) →
                  H.IsRespFam (H.sPi S fun _ => H.sPi S fun _ => H.USetoid 0 H.inBound_zero)
                    (fun _ => H.USetoid u hu) := fun S hS =>
                ⟨H.isSetoid_sPi_of_resp (hRelResp hu hS), fun _ _ => H.isSetoid_USetoid u hu,
                 fun _ _ _ => rfl⟩
              have hR1 : H.IsRespFam (H.USetoid u hu) (fun S =>
                  H.sPi (H.sPi S fun _ => H.sPi S fun _ => H.USetoid 0 H.inBound_zero)
                    (fun _ => H.USetoid u hu)) :=
                ⟨H.isSetoid_USetoid u hu, fun S hS => H.isSetoid_sPi_of_resp (hR2 S hS),
                 fun S1 S2 h12 => by obtain ⟨_, rfl⟩ := H.sEq_USetoid.mp h12; rfl⟩
              have htyEq : evalExpr H M' (fun i => [u].getD i 0) [] vQuotType =
                  H.sPi (H.USetoid u hu) (fun S =>
                    H.sPi (H.sPi S fun _ => H.sPi S fun _ => H.USetoid 0 H.inBound_zero)
                      (fun _ => H.USetoid u hu)) := by
                simp only [vQuotType, vQuotRelTy, evalExpr, VLevel.eval, List.getD_cons_zero,
                  List.getD_cons_succ, evalSort_inBound H hu, evalSort_inBound H H.inBound_zero]
              dsimp only
              rw [htyEq]
              refine ⟨H.isSetoid_sPi_of_resp hR1, ?_⟩
              have hqv : M'.val vNameQuot [u] = H.rawLam (H.car (H.USetoid u hu)) (fun S =>
                  H.rawLam (H.car (H.sPi S fun _ => H.sPi S fun _ => H.USetoid 0 H.inBound_zero))
                    (fun r => H.sQuot S r)) := by
                simp only [M', interpQuot, ConstInterp.update, h1, h2, h3, ↓reduceIte,
                  List.getD_cons_zero]
                exact dite_eq_left hu
              rw [hqv]
              apply H.sLam_mem_sPi hR1; intro S1 S2 hS12
              obtain ⟨hS1, rfl⟩ := H.sEq_USetoid.mp hS12
              apply H.sLam_sEq_sPi (hR2 S1 hS1); intro r1 r2 hr12
              rw [H.sEq_USetoid]
              exact ⟨H.sQuot_mem_USetoid hS1,
                sQuot_congr_r (H.isSetoid_of_mem_USetoid hS1) (hRelResp hu hS1) hr12⟩
          · have hold : env.constants c = some ci := by
              simpa [VEnv.addQuot, VEnv.addDefEqList, VEnv.addConstRaw, hInd, hLift, hMk, hQ]
                using hc
            dsimp only
            rw [evalExpr_interpQuot_old hp (huses.1 c ci hold),
              interpQuot_lookup_old hQ hMk hLift hInd]
            exact hM.consts_ok c ci us hold hlen (hbudC c us hQ hMk hLift hInd hok)
  · intro df us hdf hlen hok
    rcases hdf with hdf | hmem
    · have hne1 : df ≠ vQuotLiftDefEq := by
        intro heq; subst heq
        have hno := (huses.2 _ hdf).1
        simp [vQuotLiftDefEq, VExpr.lams, VExpr.apps, VExpr.hasConst, hp.2.2.2.2.1] at hno
      have hne2 : df ≠ vQuotIndDefEq := by
        intro heq; subst heq
        have hno := (huses.2 _ hdf).1
        simp [vQuotIndDefEq, VExpr.lams, VExpr.apps, VExpr.hasConst, hp.2.2.2.2.2] at hno
      have hu := huses.2 df hdf
      dsimp only
      rw [evalExpr_interpQuot_old hp hu.1, evalExpr_interpQuot_old hp hu.2.1,
        evalExpr_interpQuot_old hp hu.2.2]
      exact hM.defeqs_ok df us hdf hlen (hbudD df us hne1 hne2 hok)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · match us, hlen with
        | [u, w], _ =>
          obtain ⟨hu, hw⟩ := hbudL u w (Or.inr hok)
          exact quotLiftDefEq_ok hCanEq hu hw
      · match us, hlen with
        | [u], _ =>
          have hu : InBound u := hbudQ u (Or.inr (Or.inr (Or.inr hok)))
          exact quotIndDefEq_ok M hu

/-! ## 4. Lean `4.38.0` Quotient Extension Preservation (`Sort (max 1 u)`) -/

private theorem inBound_max_one {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {u : Nat} (hu : InBound u) : InBound (Nat.max 1 u) := by
  cases u with
  | zero => exact H.inBound_one
  | succ n =>
    have h : Nat.max 1 (n + 1) = n + 1 := Nat.max_eq_right (Nat.succ_le_succ (Nat.zero_le n))
    rw [h]
    exact hu

/-- Quotient setoid `H.sQuot S r` lands in `H.USetoid (Nat.max 1 u)` matching Lean `4.38.0`'s
`Quot.{u} : {α : Sort u} → (α → α → Prop) → Sort (max 1 u)`! -/
theorem sQuot_mem_USetoid_max_one {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {u : Nat} {hu : InBound u} {hmax : InBound (Nat.max 1 u)} {S r : H.Val}
    (hS : H.mem S (H.car (H.USetoid u hu))) :
    H.mem (H.sQuot S r) (H.car (H.USetoid (Nat.max 1 u) hmax)) :=
  H.mem_USetoid_of_le (Nat.le_max_right 1 u) (hk2 := hmax) (H.sQuot_mem_USetoid hS)

theorem envUsesOnlyDeclared_addQuot438 {env : VEnv} (hp : QuotPrecond env)
    (huses : EnvUsesOnlyDeclared env) : EnvUsesOnlyDeclared env.addQuot438 := by
  have hle := VEnv.le_addQuot438 hp
  have hqInit := VEnv.quotInitialized438_addQuot438 env
  have hEq : (env.addQuot438.constants vNameEq).isNone = false := by
    rw [hle.1 _ _ hp.1]; rfl
  have hQ : (env.addQuot438.constants vNameQuot).isNone = false := by rw [hqInit.1]; rfl
  have hMk : (env.addQuot438.constants vNameQuotMk).isNone = false := by rw [hqInit.2.1]; rfl
  have hLift : (env.addQuot438.constants vNameQuotLift).isNone = false := by
    rw [hqInit.2.2.1]; rfl
  have hInd : (env.addQuot438.constants vNameQuotInd).isNone = false := by
    rw [hqInit.2.2.2.1]; rfl
  have hLiftSan :
      vQuotLiftSanity.hasConst (fun n => (env.addQuot438.constants n).isNone) = false := by
    simp [vQuotLiftSanity, VExpr.apps, VExpr.hasConst, hEq]
  refine ⟨fun c ci hc => ?_, fun df hdf => ?_⟩
  · by_cases h1 : c = vNameQuotInd
    · subst h1; rw [hqInit.2.2.2.1] at hc; cases hc
      simp [vQuotIndType438, vQuotIndType, vQuotRelTy, VExpr.apps, VExpr.hasConst, hQ, hMk]
    · by_cases h2 : c = vNameQuotLift
      · subst h2; rw [hqInit.2.2.1] at hc; cases hc
        simp [vQuotLiftType438, vQuotLiftType, vQuotRelTy, VExpr.apps, VExpr.hasConst,
          hQ, hLiftSan]
      · by_cases h3 : c = vNameQuotMk
        · subst h3; rw [hqInit.2.1] at hc; cases hc
          simp [vQuotMkType438, vQuotMkType, vQuotRelTy, VExpr.apps, VExpr.hasConst, hQ]
        · by_cases h4 : c = vNameQuot
          · subst h4; rw [hqInit.1] at hc; cases hc
            simp [vQuotType438, vQuotRelTy, VExpr.hasConst]
          · have hold : env.constants c = some ci := by
              simpa [VEnv.addQuot438, VEnv.addDefEqList, VEnv.addConstRaw, h1, h2, h3, h4] using hc
            exact hasConst_le_env hle (huses.1 c ci hold)
  · rcases hdf with hdf | hmem
    · obtain ⟨a, b, d⟩ := huses.2 df hdf
      exact ⟨hasConst_le_env hle a, hasConst_le_env hle b, hasConst_le_env hle d⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · simp [vQuotLiftDefEq, vQuotRelTy, VExpr.lams, VExpr.foralls, VExpr.apps, VExpr.hasConst,
          hMk, hLift, hLiftSan]
      · simp [vQuotIndDefEq, vQuotRelTy, VExpr.lams, VExpr.foralls, VExpr.apps, VExpr.hasConst,
          hQ, hMk, hInd]

/-- Full semantic soundness of Lean `4.38.0`'s `VEnv.addQuot438` (`Quot : ... → Sort (max 1 u)`,
`Quot.mk`, `Quot.lift`, `Quot.ind`, `vQuotLiftDefEq`, `vQuotIndDefEq`) when `Eq` has canonical
semantics! -/
theorem envModel_addQuot438 {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud bud' : VBudget} {env : VEnv} {M : ConstInterp H}
    (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hp : QuotPrecond env) (hCanEq : HasCanonicalEq H M)
    (hbudC : ∀ c us, c ≠ vNameQuot → c ≠ vNameQuotMk → c ≠ vNameQuotLift → c ≠ vNameQuotInd →
      bud'.okConst c us → bud.okConst c us)
    (hbudD : ∀ df us, df ≠ vQuotLiftDefEq → df ≠ vQuotIndDefEq →
      bud'.okDefEq df us → bud.okDefEq df us)
    (hbudQ : ∀ u, (bud'.okConst vNameQuot [u] ∨ bud'.okConst vNameQuotMk [u] ∨
        bud'.okConst vNameQuotInd [u] ∨ bud'.okDefEq vQuotIndDefEq [u]) → InBound u)
    (hbudL : ∀ u w, (bud'.okConst vNameQuotLift [u, w] ∨ bud'.okDefEq vQuotLiftDefEq [u, w]) →
        InBound u ∧ InBound w) :
    EnvModel H bud' env.addQuot438 (interpQuot H M) := by
  let M' := interpQuot H M
  have hqInit := VEnv.quotInitialized438_addQuot438 env
  have hRelResp : ∀ {u : Nat} (hu : InBound u) {S : H.Val},
      H.mem S (H.car (H.USetoid u hu)) →
      H.IsRespFam S (fun _ => H.sPi S fun _ => H.USetoid 0 H.inBound_zero) := fun hu S hS =>
    ⟨H.isSetoid_of_mem_USetoid hS,
     fun _ _ => H.isSetoid_sPi_of_resp ⟨H.isSetoid_of_mem_USetoid hS,
       fun _ _ => H.isSetoid_USetoid 0 H.inBound_zero, fun _ _ _ => rfl⟩,
     fun _ _ _ => rfl⟩
  refine ⟨?_, ?_⟩
  · intro c ci us hc hlen hok
    by_cases hInd : c = vNameQuotInd
    · subst hInd; rw [hqInit.2.2.2.1] at hc; cases hc
      match us, hlen with
      | [u], _ =>
        exact quotInd_ok M (hbudQ u (Or.inr (Or.inr (Or.inl hok))))
    · by_cases hLift : c = vNameQuotLift
      · subst hLift; rw [hqInit.2.2.1] at hc; cases hc
        match us, hlen with
        | [u, w], _ =>
          obtain ⟨hu, hw⟩ := hbudL u w (Or.inl hok)
          exact quotLift_ok hCanEq hu hw
      · by_cases hMk : c = vNameQuotMk
        · subst hMk; rw [hqInit.2.1] at hc; cases hc
          match us, hlen with
          | [u], _ =>
            exact quotMk_ok M (hbudQ u (Or.inr (Or.inl hok)))
        · by_cases hQ : c = vNameQuot
          · subst hQ; rw [hqInit.1] at hc; cases hc
            match us, hlen with
            | [u], _ =>
              have hu : InBound u := hbudQ u (Or.inl hok)
              have hmax : InBound (Nat.max 1 u) := inBound_max_one H hu
              have h1 : vNameQuot ≠ vNameQuotInd := VName.mkStr1_ne_mkStr2 "Quot" "Quot" "ind"
              have h2 : vNameQuot ≠ vNameQuotLift := VName.mkStr1_ne_mkStr2 "Quot" "Quot" "lift"
              have h3 : vNameQuot ≠ vNameQuotMk := VName.mkStr1_ne_mkStr2 "Quot" "Quot" "mk"
              have hR2 : ∀ S, H.mem S (H.car (H.USetoid u hu)) →
                  H.IsRespFam (H.sPi S fun _ => H.sPi S fun _ => H.USetoid 0 H.inBound_zero)
                    (fun _ => H.USetoid (Nat.max 1 u) hmax) := fun S hS =>
                ⟨H.isSetoid_sPi_of_resp (hRelResp hu hS),
                 fun _ _ => H.isSetoid_USetoid (Nat.max 1 u) hmax,
                 fun _ _ _ => rfl⟩
              have hR1 : H.IsRespFam (H.USetoid u hu) (fun S =>
                  H.sPi (H.sPi S fun _ => H.sPi S fun _ => H.USetoid 0 H.inBound_zero)
                    (fun _ => H.USetoid (Nat.max 1 u) hmax)) :=
                ⟨H.isSetoid_USetoid u hu, fun S hS => H.isSetoid_sPi_of_resp (hR2 S hS),
                 fun S1 S2 h12 => by obtain ⟨_, rfl⟩ := H.sEq_USetoid.mp h12; rfl⟩
              have htyEq : evalExpr H M' (fun i => [u].getD i 0) [] vQuotType438 =
                  H.sPi (H.USetoid u hu) (fun S =>
                    H.sPi (H.sPi S fun _ => H.sPi S fun _ => H.USetoid 0 H.inBound_zero)
                      (fun _ => H.USetoid (Nat.max 1 u) hmax)) := by
                simp only [vQuotType438, vQuotRelTy, evalExpr, VLevel.eval, List.getD_cons_zero,
                  List.getD_cons_succ, Nat.zero_add, evalSort_inBound H hu,
                  evalSort_inBound H H.inBound_zero, evalSort_inBound H hmax]
              dsimp only
              rw [htyEq]
              refine ⟨H.isSetoid_sPi_of_resp hR1, ?_⟩
              have hqv : M'.val vNameQuot [u] = H.rawLam (H.car (H.USetoid u hu)) (fun S =>
                  H.rawLam (H.car (H.sPi S fun _ => H.sPi S fun _ => H.USetoid 0 H.inBound_zero))
                    (fun r => H.sQuot S r)) := by
                simp only [M', interpQuot, ConstInterp.update, h1, h2, h3, ↓reduceIte,
                  List.getD_cons_zero]
                exact dite_eq_left hu
              rw [hqv]
              apply H.sLam_mem_sPi hR1; intro S1 S2 hS12
              obtain ⟨hS1, rfl⟩ := H.sEq_USetoid.mp hS12
              apply H.sLam_sEq_sPi (hR2 S1 hS1); intro r1 r2 hr12
              rw [H.sEq_USetoid]
              exact ⟨sQuot_mem_USetoid_max_one hS1,
                sQuot_congr_r (H.isSetoid_of_mem_USetoid hS1) (hRelResp hu hS1) hr12⟩
          · have hold : env.constants c = some ci := by
              simpa [VEnv.addQuot438, VEnv.addDefEqList, VEnv.addConstRaw, hInd, hLift, hMk, hQ]
                using hc
            dsimp only
            rw [evalExpr_interpQuot_old hp (huses.1 c ci hold),
              interpQuot_lookup_old hQ hMk hLift hInd]
            exact hM.consts_ok c ci us hold hlen (hbudC c us hQ hMk hLift hInd hok)
  · intro df us hdf hlen hok
    rcases hdf with hdf | hmem
    · have hne1 : df ≠ vQuotLiftDefEq := by
        intro heq; subst heq
        have hno := (huses.2 _ hdf).1
        simp [vQuotLiftDefEq, VExpr.lams, VExpr.apps, VExpr.hasConst, hp.2.2.2.2.1] at hno
      have hne2 : df ≠ vQuotIndDefEq := by
        intro heq; subst heq
        have hno := (huses.2 _ hdf).1
        simp [vQuotIndDefEq, VExpr.lams, VExpr.apps, VExpr.hasConst, hp.2.2.2.2.2] at hno
      have hu := huses.2 df hdf
      dsimp only
      rw [evalExpr_interpQuot_old hp hu.1, evalExpr_interpQuot_old hp hu.2.1,
        evalExpr_interpQuot_old hp hu.2.2]
      exact hM.defeqs_ok df us hdf hlen (hbudD df us hne1 hne2 hok)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · match us, hlen with
        | [u, w], _ =>
          obtain ⟨hu, hw⟩ := hbudL u w (Or.inr hok)
          exact quotLiftDefEq_ok hCanEq hu hw
      · match us, hlen with
        | [u], _ =>
          have hu : InBound u := hbudQ u (Or.inr (Or.inr (Or.inr hok)))
          exact quotIndDefEq_ok M hu

/-- Extension preservation for Lean `4.38.0` `Quot.sound` (`Eq.{max 1 u}`) when `Eq` and `Quot`
have canonical semantics! -/
theorem envModel_addQuotSound438 {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {bud bud' : VBudget} {env : VEnv} {M : ConstInterp H}
    (huses : EnvUsesOnlyDeclared env) (hM : EnvModel H bud env M)
    (hfresh : env.constants vNameQuotSound = none)
    (hEqC : env.constants vNameEq ≠ none)
    (hQuotC : env.constants vNameQuot ≠ none)
    (hQuotMkC : env.constants vNameQuotMk ≠ none)
    (hCanEq : HasCanonicalEq H M) (hCanQuot : HasCanonicalQuot H M)
    (hbudC : ∀ c us, c ≠ vNameQuotSound → bud'.okConst c us → bud.okConst c us)
    (hbudD : ∀ df us, bud'.okDefEq df us → bud.okDefEq df us)
    (hbudSound : ∀ u, bud'.okConst vNameQuotSound [u] → InBound u) :
    EnvModel H bud' (env.addConstRaw vNameQuotSound ⟨1, vQuotSoundType438⟩)
      (M.update vNameQuotSound fun _ => H.empty) := by
  have htyUses : vQuotSoundType438.hasConst (fun n => (env.constants n).isNone) = false := by
    simp only [vQuotSoundType438, vQuotRelTy, VExpr.apps, VExpr.hasConst, List.foldl_cons,
      List.foldl_nil, Bool.or_false, Bool.false_or]
    cases h1 : env.constants vNameEq with
    | none => exact False.elim (hEqC h1)
    | some _ =>
      cases h2 : env.constants vNameQuot with
      | none => exact False.elim (hQuotC h2)
      | some _ =>
        cases h3 : env.constants vNameQuotMk with
        | none => exact False.elim (hQuotMkC h3)
        | some _ => rfl
  refine envModel_addConstRaw_fresh huses hM hfresh hbudC hbudD htyUses ?_
  intro us hlen hok
  match us, hlen with
  | [u], _ =>
    have hu : InBound u := hbudSound u hok
    have hmax : InBound (Nat.max 1 u) := inBound_max_one H hu
    have htyProp : evalExpr H M (fun i => [u].getD i 0) [] vQuotSoundType438 = H.propTrue := by
      simp only [vQuotSoundType438, vQuotRelTy, VExpr.apps, List.foldl_cons, List.foldl_nil,
        evalExpr, VLevel.eval, List.getD_cons_zero, List.getD_cons_succ, List.map_cons,
        List.map_nil, Nat.zero_add, evalSort_inBound H hu, evalSort_inBound H H.inBound_zero]
      apply sPi_eq_propTrue_of_all (H.isSetoid_USetoid u hu)
      intro S hS
      have hRelResp : H.IsRespFam S (fun _ => H.sPi S fun _ => H.USetoid 0 H.inBound_zero) :=
        ⟨H.isSetoid_of_mem_USetoid hS,
         fun _ _ => H.isSetoid_sPi_of_resp ⟨H.isSetoid_of_mem_USetoid hS,
           fun _ _ => H.isSetoid_USetoid 0 H.inBound_zero, fun _ _ _ => rfl⟩,
         fun _ _ _ => rfl⟩
      apply sPi_eq_propTrue_of_all (H.isSetoid_sPi_of_resp hRelResp)
      intro r hr
      apply sPi_eq_propTrue_of_all (H.isSetoid_of_mem_USetoid hS)
      intro a ha
      apply sPi_eq_propTrue_of_all (H.isSetoid_of_mem_USetoid hS)
      intro b hb
      have hrm := (H.mem_car_sPi hRelResp).mp hr
      have hra := (H.mem_rawPi.mp hrm.1).2 a ha
      have hRinner : H.IsRespFam S (fun _ => H.USetoid 0 H.inBound_zero) :=
        ⟨H.isSetoid_of_mem_USetoid hS, fun _ _ => H.isSetoid_USetoid 0 H.inBound_zero,
         fun _ _ _ => rfl⟩
      have hrab := (H.mem_rawPi.mp ((H.mem_car_sPi hRinner).mp hra).1).2 b hb
      have hrabProp : H.mem (H.rawApp (H.rawApp r a) b) H.propSet := H.mem_USetoid_zero.mp hrab
      apply sPi_eq_propTrue_of_all (H.prop_isSetoid hrabProp)
      intro p hp
      have hrabT : H.rawApp (H.rawApp r a) b = H.propTrue :=
        (H.prop_proof_irrel hrabProp hp hp).2.2
      have hQmem : H.mem (H.sQuot S r) (H.car (H.USetoid (Nat.max 1 u) hmax)) :=
        sQuot_mem_USetoid_max_one hS
      rw [hCanQuot.1 u hu S r hS hr, hCanQuot.2 u hu S r a hS hr ha,
        hCanQuot.2 u hu S r b hS hr hb,
        hCanEq (Nat.max 1 u) hmax (H.sQuot S r) a b hQmem
          (by simpa [SemHierarchy.sQuot, H.car_mkSetoid] using ha)
          (by simpa [SemHierarchy.sQuot, H.car_mkSetoid] using hb)]
      have hsEqQ : H.sEq (H.sQuot S r) a b := by
        rw [SemHierarchy.sQuot, H.sEq_mkSetoid, H.mem_sep]
        refine ⟨H.pair_mem_prod.mpr ⟨ha, hb⟩, ?_⟩
        rw [H.fst_pair, H.snd_pair]
        exact .base (Or.inr hrabT)
      exact dite_eq_left hsEqQ
    dsimp only
    rw [htyProp]
    exact ⟨H.isSetoid_propTrue, by
      rw [SemHierarchy.propTrue, SemHierarchy.sDisc, H.car_mkSetoid, H.mem_singleton]⟩

end

end LeanQbe.T.Examples.LeanKernel.Spec.Model
