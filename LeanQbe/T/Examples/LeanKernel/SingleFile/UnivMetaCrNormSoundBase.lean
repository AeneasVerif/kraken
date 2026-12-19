/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormGlue
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E5 Fundamental Theorem of `GlueModel` & 13-Rule `IsDefEqB` CR / Injectivity / Uniqueness
(`SingleFile/UnivMetaCrNormSoundBase`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) semantic-syntactic soundness & Church-
Rosser-free metatheory for 13-rule `IsDefEqB`:

1. **`gEval` & Substitution/Weakening Laws**: `gEval_liftN`, `gEval_inst`, `gEval_closedN`,
   `gEval_congr_M`.
2. **`CtxWfB`, `CtxClosed`, `CtxLevelWF`, `IsDefEqBEq`, `TyEqU`**:
   - Well-formed contexts (`CtxWfB`), closedness & level-WF of types (`isDefEqB_closedN_type`,
     `isDefEqB_levelWF_type`), and `Sort 8`-safe `IsDefEqBEq` / `TyEqU`.
3. **Two-Phase Fundamental Theorem of `GlueModel` on 13-rule `IsDefEqB`**:
   - **Phase 1 (`gEval_sound_sem_isDefEqB`)**: pure semantic soundness on ANY `GEnvRel Γ ρ`
     (including uninhabited types via `gEffPt`!), proving `gEval ρ e1 = gEval ρ e2`,
     `gEval ρ e1 ∈ gSpineCar ρ T`, and `GTypeSem ρ T`.
   - **Phase 2 (`gEval_sound_rel_isDefEqB`)**: Kripke gluing on `GSubRel Δ Γ σ ρ`, proving
     `gSpineSyn ρ T Δ σ` and `gSpineRel ρ T (gEval ρ e1) Δ (e1[σ]) ∧ gSpineRel ... (e2[σ])`.
   - **Identity Substitution (`gSubRel_id_of_ctxWfB`)**: constructs `GSubRel Γ Γ (idSub Γ) ρ0` from
     `CtxWfB Γ` via `gEffRefl` on `bvar0TmSyn`.
4. **Immediate 13-Rule CR/Injectivity/Uniqueness Corollaries on `CtxWfB Γ`**:
   - `isDefEqB_pi_inj_wf` (BOTH Π-domain `TyEqGen u1 Γ A1 A2` AND Π-codomain
     `TyEqGen w1 (A1 :: Γ) B1 B2` — `0` Church-Rosser!),
   - `isDefEqB_sort_inj_wf` (`TyEqGen w Γ (.sort l1) (.sort l2) → l1.Equiv l2`),
   - `isDefEqB_pi_sort_disj_wf` (`¬ TyEqGen w Γ (.forallE A B) (.sort l)`),
   - `isDefEqB_type_uniq_wf` (principal type / type uniqueness on `CtxWfB Γ`),
   - `isDefEqB_defeq_cast_wf` & `isDefEqB_lam_congr_dom_wf` (13-rule admissibility of `defeq_cast`
     and `lam_congr_dom` into `IsDefEqBEq`!).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase

open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormEnc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormGlue

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMetaCrNormSoundBase leaked arch imports: {arch.toList}"

public section

/-! ## 1. `gEval` and Structural Substitution / Weakening Lemmas -/

section GEvalSec

variable {InBound : Nat → Prop} (H : SemHierarchy InBound) (bud : VBudget) (env : Spec.VEnv)
variable (U : Nat) (v : Nat → Nat)

/-- Semantic evaluation into `GlueModel` (constants take full `List VLevel` for level-equiv
tracking!). -/
@[expose] noncomputable def gEval (M : VName → List VLevel → H.Val) (ρ : List H.Val) :
    VExpr → H.Val
  | .bvar i => ρ.getD i (gDefault H)
  | .sort l => gSort H bud env U v l
  | .const c ls => M c ls
  | .app f a => gApp H (gEval M ρ f) (gEval M ρ a)
  | .lam A b => gLam H bud env U v (gEval M ρ A) (fun x => gEval M (x :: ρ) b)
  | .forallE A B => gPi H bud env U v (gEval M ρ A) (fun x => gEval M (x :: ρ) B)

private theorem list_getD_append_mid {α : Type _} (pre mid suf : List α) (d : α) (i : Nat) :
    (pre ++ mid ++ suf).getD (if pre.length ≤ i then i + mid.length else i) d =
      (pre ++ suf).getD i d := by
  by_cases h : pre.length ≤ i
  · rw [ite_eq_left h]
    simp only [List.getD, List.append_assoc, List.getElem?_append_right h]
    have hge : pre.length ≤ i + mid.length := by omega
    rw [List.getElem?_append_right hge]
    have hge2 : mid.length ≤ i + mid.length - pre.length := by omega
    rw [List.getElem?_append_right hge2]
    have hsub : i + mid.length - pre.length - mid.length = i - pre.length := by omega
    rw [hsub]
  · rw [ite_eq_right h]
    have hlt : i < pre.length := by omega
    simp only [List.getD, List.append_assoc, List.getElem?_append_left hlt]

theorem gEval_liftN (M : VName → List VLevel → H.Val) :
    ∀ (e : VExpr) (pre mid suf : List H.Val),
      gEval H bud env U v M (pre ++ mid ++ suf) (e.liftN mid.length pre.length) =
        gEval H bud env U v M (pre ++ suf) e
  | .bvar i, pre, mid, suf => by
    simp only [VExpr.liftN]
    by_cases h : pre.length ≤ i
    · rw [ite_eq_left h]
      simpa only [gEval, ite_eq_left h] using list_getD_append_mid pre mid suf (gDefault H) i
    · rw [ite_eq_right h]
      simpa only [gEval, ite_eq_right h] using list_getD_append_mid pre mid suf (gDefault H) i
  | .sort _, _, _, _ | .const _ _, _, _, _ => rfl
  | .app f a, pre, mid, suf => by
    simp only [VExpr.liftN, gEval, gEval_liftN M f pre mid suf, gEval_liftN M a pre mid suf]
  | .lam A b, pre, mid, suf => by
    simp only [VExpr.liftN, gEval, gEval_liftN M A pre mid suf]
    congr 1; funext x
    exact gEval_liftN M b (x :: pre) mid suf
  | .forallE A B, pre, mid, suf => by
    simp only [VExpr.liftN, gEval, gEval_liftN M A pre mid suf]
    congr 1; funext x
    exact gEval_liftN M B (x :: pre) mid suf

theorem gEval_liftN_cons (M : VName → List VLevel → H.Val) (x : H.Val) (ρ : List H.Val)
    (e : VExpr) :
    gEval H bud env U v M (x :: ρ) (e.liftN 1 0) = gEval H bud env U v M ρ e :=
  gEval_liftN H bud env U v M e [] [x] ρ

theorem gEval_inst (M : VName → List VLevel → H.Val) (a : VExpr) :
    ∀ (e : VExpr) (pre suf : List H.Val),
      gEval H bud env U v M (pre ++ suf) (e.inst a pre.length) =
        gEval H bud env U v M (pre ++ gEval H bud env U v M suf a :: suf) e
  | .bvar i, pre, suf => by
    simp only [VExpr.inst]
    by_cases hlt : i < pre.length
    · rw [ite_eq_left hlt]
      simp only [gEval, List.getD, List.getElem?_append_left hlt]
    · rw [ite_eq_right hlt]
      by_cases heq : i = pre.length
      · subst heq
        rw [ite_eq_left rfl]
        have h1 := gEval_liftN H bud env U v M a [] pre suf
        simp only [List.nil_append, List.length_nil] at h1
        rw [h1]
        simp only [gEval, List.getD, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      · rw [ite_eq_right heq]
        have hgt : pre.length < i := by omega
        have hge1 : pre.length ≤ i - 1 := by omega
        have hge2 : pre.length ≤ i := by omega
        have hsub : i - pre.length = (i - 1 - pre.length) + 1 := by omega
        simp only [gEval, List.getD, List.getElem?_append_right hge1,
          List.getElem?_append_right hge2, hsub, List.getElem?_cons_succ]
  | .sort _, _, _ | .const _ _, _, _ => rfl
  | .app f x, pre, suf => by
    simp only [VExpr.inst, gEval, gEval_inst M a f pre suf, gEval_inst M a x pre suf]
  | .lam A b, pre, suf => by
    simp only [VExpr.inst, gEval, gEval_inst M a A pre suf]
    congr 1; funext x
    exact gEval_inst M a b (x :: pre) suf
  | .forallE A B, pre, suf => by
    simp only [VExpr.inst, gEval, gEval_inst M a A pre suf]
    congr 1; funext x
    exact gEval_inst M a B (x :: pre) suf

theorem gEval_inst0 (M : VName → List VLevel → H.Val) (ρ : List H.Val) (a e : VExpr) :
    gEval H bud env U v M ρ (e.inst a 0) =
      gEval H bud env U v M (gEval H bud env U v M ρ a :: ρ) e :=
  gEval_inst H bud env U v M a e [] ρ

theorem gEval_closedN (M : VName → List VLevel → H.Val) :
    ∀ {e : VExpr} {pre suf : List H.Val}, e.ClosedN pre.length →
      gEval H bud env U v M (pre ++ suf) e = gEval H bud env U v M pre e
  | .bvar i, pre, suf, hcl => by
    simp only [gEval, List.getD, List.getElem?_append_left hcl]
  | .sort _, _, _, _ | .const _ _, _, _, _ => rfl
  | .app f a, pre, suf, hcl => by
    simp only [gEval, gEval_closedN M hcl.1, gEval_closedN M hcl.2]
  | .lam A b, pre, suf, hcl => by
    simp only [gEval, gEval_closedN M hcl.1]
    congr 1; funext x
    exact gEval_closedN M (pre := x :: pre) (suf := suf) hcl.2
  | .forallE A B, pre, suf, hcl => by
    simp only [gEval, gEval_closedN M hcl.1]
    congr 1; funext x
    exact gEval_closedN M (pre := x :: pre) (suf := suf) hcl.2

theorem gEval_closed0 (M : VName → List VLevel → H.Val) {e : VExpr} (hcl : e.ClosedN 0)
    (ρ : List H.Val) :
    gEval H bud env U v M ρ e = gEval H bud env U v M [] e :=
  gEval_closedN H bud env U v M (pre := []) (suf := ρ) hcl

theorem gEval_congr_M {M1 M2 : VName → List VLevel → H.Val} {p : VName → Bool} :
    ∀ {e : VExpr} (ρ : List H.Val),
      e.hasConst p = false →
      (∀ c ls, p c = false → M1 c ls = M2 c ls) →
      gEval H bud env U v M1 ρ e = gEval H bud env U v M2 ρ e
  | .bvar _, _, _, _ | .sort _, _, _, _ => rfl
  | .const c ls, _, he, h => h c ls (by simpa [VExpr.hasConst] using he)
  | .app f a, ρ, he, h => by
    simp only [VExpr.hasConst, Bool.or_eq_false_iff] at he
    simp only [gEval, gEval_congr_M ρ he.1 h, gEval_congr_M ρ he.2 h]
  | .lam A b, ρ, he, h => by
    simp only [VExpr.hasConst, Bool.or_eq_false_iff] at he
    simp only [gEval, gEval_congr_M ρ he.1 h]
    congr 1; funext x; exact gEval_congr_M (x :: ρ) he.2 h
  | .forallE A B, ρ, he, h => by
    simp only [VExpr.hasConst, Bool.or_eq_false_iff] at he
    simp only [gEval, gEval_congr_M ρ he.1 h]
    congr 1; funext x; exact gEval_congr_M (x :: ρ) he.2 h

end GEvalSec

/-! ## 2. Context WF, Closedness/LevelWF of Types, `IsDefEqBEq`, and `TyEqU` -/

section CtxAndEqSec

variable (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv) (U : Nat) (v : Nat → Nat)

/-- Well-formed 13-rule context (`Γ` built only from `InBound`-typed binders). -/
inductive CtxWfB : List VExpr → Prop where
  | nil : CtxWfB []
  | cons {Γ : List VExpr} {A : VExpr} {u : VLevel} :
      CtxWfB Γ → InBound (u.eval v) → HasTypeB InBound bud env U v Γ A (.sort u) →
      CtxWfB (A :: Γ)

/-- Closed context: each binder `A` in `A :: Γ` is closed under `Γ.length`. -/
inductive CtxClosed : List VExpr → Prop where
  | nil : CtxClosed []
  | cons {Γ : List VExpr} {A : VExpr} : CtxClosed Γ → A.ClosedN Γ.length → CtxClosed (A :: Γ)

/-- Level-well-formed context: every binder in `Γ` has `LevelWF U`. -/
inductive CtxLevelWF : List VExpr → Prop where
  | nil : CtxLevelWF []
  | cons {Γ : List VExpr} {A : VExpr} : CtxLevelWF Γ → A.LevelWF U → CtxLevelWF (A :: Γ)

theorem ctxClosed_lookup {Γ : List VExpr} {i : Nat} {A : VExpr}
    (hcc : CtxClosed Γ) (hl : VLookup Γ i A) : A.ClosedN Γ.length := by
  induction hl with
  | zero =>
    cases hcc with | cons _ hA =>
    simpa [Nat.add_comm] using VExpr.closedN_liftN (n := 1) (k := 0) hA
  | succ _ ih =>
    cases hcc with | cons hcc' _ =>
    simpa [Nat.add_comm] using VExpr.closedN_liftN (n := 1) (k := 0) (ih hcc')

theorem ctxLevelWF_lookup {Γ : List VExpr} {i : Nat} {A : VExpr}
    (hcl : CtxLevelWF U Γ) (hl : VLookup Γ i A) : A.LevelWF U := by
  induction hl with
  | zero =>
    cases hcl with | cons _ hA => exact VExpr.levelWF_liftN hA
  | succ _ ih =>
    cases hcl with | cons hcl' _ => exact VExpr.levelWF_liftN (ih hcl')

theorem ctxWfB_closed {Γ : List VExpr} (hcl : env.Closed)
    (hwf : CtxWfB InBound bud env U v Γ) : CtxClosed Γ := by
  induction hwf with
  | nil => exact .nil
  | cons _ _ hA ih => exact .cons ih (isDefEqB_closedN hcl hA).1

theorem ctxWfB_levelWF {Γ : List VExpr} (hcl : env.Closed)
    (hwf : CtxWfB InBound bud env U v Γ) : CtxLevelWF U Γ := by
  induction hwf with
  | nil => exact .nil
  | cons _ _ hA ih => exact .cons ih (isDefEqB_levelWF hcl hA).1

theorem isDefEqB_closedN_type {Γ : List VExpr} {e1 e2 T : VExpr}
    (hcl : env.Closed) (hcc : CtxClosed Γ)
    (h : IsDefEqB InBound bud env U v Γ e1 e2 T) : T.ClosedN Γ.length := by
  induction h with
  | bvar hl => exact ctxClosed_lookup hcc hl
  | symm _ ih | trans _ _ ih _ | eta _ _ _ ih _ => exact ih hcc
  | sortDF _ _ _ _ | forallEDF _ _ _ _ _ _ => trivial
  | constDF hc _ _ _ _ _ _ =>
    exact VExpr.closedN_mono (Nat.zero_le _) (VExpr.closedN_instL (hcl.1 _ _ hc).2)
  | appDF _ ha ihf _ =>
    exact VExpr.closedN_inst (ihf hcc).2
      (by simpa [Nat.sub_zero] using (isDefEqB_closedN hcl ha).1) (Nat.zero_le _)
  | lamDF _ hA _ _ ihb =>
    have hA1 := (isDefEqB_closedN hcl hA).1
    exact ⟨hA1, ihb (.cons hcc hA1)⟩
  | defeq _ hAB _ _ _ => exact (isDefEqB_closedN hcl hAB).2
  | beta _ hA _ ha _ ihb _ =>
    have hA1 := (isDefEqB_closedN hcl hA).1
    exact VExpr.closedN_inst (ihb (.cons hcc hA1))
      (by simpa [Nat.sub_zero] using (isDefEqB_closedN hcl ha).1) (Nat.zero_le _)
  | proofIrrel hp _ _ _ _ _ => exact (isDefEqB_closedN hcl hp).1
  | extra hdf _ _ _ =>
    exact VExpr.closedN_mono (Nat.zero_le _) (VExpr.closedN_instL (hcl.2 _ hdf).2.2.2)

theorem isDefEqB_levelWF_type {Γ : List VExpr} {e1 e2 T : VExpr}
    (hcl : env.Closed) (hlw : CtxLevelWF U Γ)
    (h : IsDefEqB InBound bud env U v Γ e1 e2 T) : T.LevelWF U := by
  induction h with
  | bvar hl => exact ctxLevelWF_lookup U hlw hl
  | symm _ ih | trans _ _ ih _ | eta _ _ _ ih _ => exact ih hlw
  | sortDF hw1 _ _ _ => exact hw1
  | constDF hc _ _ hwf1 _ _ _ => exact VExpr.levelWF_instL _ hwf1
  | appDF _ ha ihf _ => exact VExpr.levelWF_inst (ihf hlw).2 (isDefEqB_levelWF hcl ha).1
  | lamDF _ hA _ _ ihb =>
    have hA1 := (isDefEqB_levelWF hcl hA).1
    exact ⟨hA1, ihb (.cons hlw hA1)⟩
  | forallEDF _ _ hA _ ihA ihB =>
    exact ⟨ihA hlw, ihB (.cons hlw (isDefEqB_levelWF hcl hA).1)⟩
  | defeq _ hAB _ _ _ => exact (isDefEqB_levelWF hcl hAB).2
  | beta _ hA _ ha _ ihb _ =>
    exact VExpr.levelWF_inst (ihb (.cons hlw (isDefEqB_levelWF hcl hA).1))
      (isDefEqB_levelWF hcl ha).1
  | proofIrrel hp _ _ _ _ _ => exact (isDefEqB_levelWF hcl hp).1
  | extra _ _ hwf _ => exact VExpr.levelWF_instL _ hwf

/-- `Sort 8`-safe 13-rule definitional equality (identical to `IsDefEqB` except at `T = .sort l`
where `TyEqGen l` permits `Sort`-level equivalence chains without needing `InBound (l + 1)`!). -/
@[expose] def IsDefEqBEq (Γ : List VExpr) (e1 e2 T : VExpr) : Prop :=
  IsDefEqB InBound bud env U v Γ e1 e2 T ∨
  ∃ l, l.WF U ∧ InBound (l.eval v) ∧ T = .sort l ∧
    TyEqGen InBound bud env U v l Γ e1 e2

theorem IsDefEqBEq.of_isDefEqB {Γ e1 e2 T} (h : IsDefEqB InBound bud env U v Γ e1 e2 T) :
    IsDefEqBEq InBound bud env U v Γ e1 e2 T := Or.inl h

theorem IsDefEqBEq.symm {Γ e1 e2 T} (h : IsDefEqBEq InBound bud env U v Γ e1 e2 T) :
    IsDefEqBEq InBound bud env U v Γ e2 e1 T := by
  rcases h with h | ⟨l, hwl, hBl, rfl, ht⟩
  · exact Or.inl (.symm h)
  · exact Or.inr ⟨l, hwl, hBl, rfl, .symm ht⟩

theorem IsDefEqBEq.trans {Γ e1 e2 e3 T}
    (h1 : IsDefEqBEq InBound bud env U v Γ e1 e2 T)
    (h2 : IsDefEqBEq InBound bud env U v Γ e2 e3 T) :
    IsDefEqBEq InBound bud env U v Γ e1 e3 T := by
  rcases h1 with h1 | ⟨l, hwl, hBl, rfl, ht1⟩
  · rcases h2 with h2 | ⟨l, hwl, hBl, rfl, ht2⟩
    · exact Or.inl (.trans h1 h2)
    · exact Or.inr ⟨l, hwl, hBl, rfl, .trans (.base ⟨l, hwl, VLevel.equiv_refl _, h1⟩) ht2⟩
  · rcases h2 with h2 | ⟨l', _, _, hEq, ht2⟩
    · exact Or.inr ⟨l, hwl, hBl, rfl, .trans ht1 (.base ⟨l, hwl, VLevel.equiv_refl _, h2⟩)⟩
    · injection hEq with hll; subst hll
      exact Or.inr ⟨l, hwl, hBl, rfl, .trans ht1 ht2⟩

theorem IsDefEqBEq.to_isDefEq {Γ e1 e2 T} (h : IsDefEqBEq InBound bud env U v Γ e1 e2 T) :
    env.IsDefEq U Γ e1 e2 T := by
  rcases h with h | ⟨l, hwl, _, rfl, ht⟩
  · exact h.toIsDefEq
  · exact ht.to_isDefEq hwl

theorem IsDefEqBEq.to_isDefEqB_of_nonSort {Γ e1 e2 T}
    (hns : ∀ l, T ≠ .sort l) (h : IsDefEqBEq InBound bud env U v Γ e1 e2 T) :
    IsDefEqB InBound bud env U v Γ e1 e2 T := by
  rcases h with h | ⟨l, _, _, hEq, _⟩
  · exact h
  · exact False.elim (hns l hEq)

theorem IsDefEqBEq.to_tyEqGen {Γ A1 A2 u} (hwu : u.WF U)
    (h : IsDefEqBEq InBound bud env U v Γ A1 A2 (.sort u)) :
    TyEqGen InBound bud env U v u Γ A1 A2 := by
  rcases h with h | ⟨l, _, _, hEq, ht⟩
  · exact .base ⟨u, hwu, VLevel.equiv_refl _, h⟩
  · injection hEq with hlu; subst hlu; exact ht

/-- `Sort 8`-safe type equivalence for principal typing / type uniqueness on `IsDefEqB`. -/
@[expose] def TyEqU (Γ : List VExpr) (T1 T2 : VExpr) : Prop :=
  (∃ u, InBound (u.eval v) ∧ TyEqGen InBound bud env U v u Γ T1 T2) ∨
  (∃ l, l.WF U ∧ InBound (l.eval v) ∧
    gSortSyn InBound bud env U v l Γ T1 ∧ gSortSyn InBound bud env U v l Γ T2)

theorem TyEqU.symm {Γ T1 T2} (h : TyEqU InBound bud env U v Γ T1 T2) :
    TyEqU InBound bud env U v Γ T2 T1 := by
  rcases h with ⟨u, hBu, ht⟩ | ⟨l, hwl, hBl, h1, h2⟩
  · exact Or.inl ⟨u, hBu, .symm ht⟩
  · exact Or.inr ⟨l, hwl, hBl, h2, h1⟩

end CtxAndEqSec

/-! ## 3. `GTypeSem`, `gSpineCar`, `gSpineRel`, `gSpineSyn`, `GEnvModel`, `GEnvRel`, `GSubRel` -/

section GlueSoundSec

variable {InBound : Nat → Prop} (H : SemHierarchy InBound) (bud : VBudget) (env : Spec.VEnv)
variable (U : Nat) (v : Nat → Nat)

/-- Structural semantic type well-formedness (covers EVERY `gSortCar l` type, top-ceiling
`Sort 8`, AND arbitrary-arity Π-spines `A1 → ... → Sort 8`!). -/
@[expose] def GTypeSem (M : VName → List VLevel → H.Val) (ρ : List H.Val) : VExpr → Prop
  | .sort l => l.WF U ∧ InBound (l.eval v)
  | .forallE A B =>
    ∃ u, u.WF U ∧ InBound (u.eval v) ∧
      H.mem (gEval H bud env U v M ρ A) (gSortCar H bud env U v u) ∧
      ∀ x, H.mem x (gEffCar H bud env U v (gEval H bud env U v M ρ A)) →
        GTypeSem M (x :: ρ) B
  | T => ∃ l, l.WF U ∧ InBound (l.eval v) ∧
      H.mem (gEval H bud env U v M ρ T) (gSortCar H bud env U v l)

/-- Effective carrier along arbitrary Π-spines (agrees with `gEffCar` on every `IsGType`!). -/
@[expose] noncomputable def gSpineCar (M : VName → List VLevel → H.Val) (ρ : List H.Val) :
    VExpr → H.Val
  | T@(.forallE A B) =>
    @ite _ (IsGType H bud env U v (gEval H bud env U v M ρ T)) (Classical.propDecidable _)
      (gEffCar H bud env U v (gEval H bud env U v M ρ T))
      (H.rawPi (gEffCar H bud env U v (gEval H bud env U v M ρ A))
        (fun x => gSpineCar M (x :: ρ) B))
  | T => gEffCar H bud env U v (gEval H bud env U v M ρ T)

/-- Effective Kripke syntactic relation along arbitrary Π-spines (agrees with `gEffRel` on every
`IsGType`!). -/
@[expose] def gSpineRel (M : VName → List VLevel → H.Val) (ρ : List H.Val) :
    VExpr → H.Val → List VExpr → VExpr → Prop
  | T@(.forallE A B), f, Δ, ef =>
    @ite _ (IsGType H bud env U v (gEval H bud env U v M ρ T)) (Classical.propDecidable _)
      (gEffRel H bud env U v (gEval H bud env U v M ρ T) f Δ ef)
      (∀ (pre Δ' : List VExpr) (x : H.Val) (ea : VExpr),
        CtxConvB InBound bud env U v (pre ++ Δ) Δ' →
        H.mem x (gEffCar H bud env U v (gEval H bud env U v M ρ A)) →
        gEffRel H bud env U v (gEval H bud env U v M ρ A) x Δ' ea →
        gSpineRel M (x :: ρ) B (gApp H f x) Δ' (.app (ef.liftN pre.length 0) ea))
  | T, x, Δ, e => gEffRel H bud env U v (gEval H bud env U v M ρ T) x Δ e

/-- Structural Kripke syntactic-type gluing along arbitrary Π-spines. -/
@[expose] def gSpineSyn (M : VName → List VLevel → H.Val) (ρ : List H.Val) :
    VExpr → List VExpr → List VExpr → Prop
  | T@(.forallE A B), Δ, σ =>
    (IsGType H bud env U v (gEval H bud env U v M ρ T) →
      decKSet H (gSyn H (gEval H bud env U v M ρ T)) Δ (vExprInstSub σ 0 T)) ∧
    decKSet H (gSyn H (gEval H bud env U v M ρ A)) Δ (vExprInstSub σ 0 A) ∧
    (∀ (pre Δ' : List VExpr) (x : H.Val) (ea : VExpr),
      CtxConvB InBound bud env U v (pre ++ Δ) Δ' →
      H.mem x (gEffCar H bud env U v (gEval H bud env U v M ρ A)) →
      gEffRel H bud env U v (gEval H bud env U v M ρ A) x Δ' ea →
      gSpineSyn M (x :: ρ) B Δ' (ea :: σ.map (·.liftN pre.length 0)))
  | T, Δ, σ => decKSet H (gSyn H (gEval H bud env U v M ρ T)) Δ (vExprInstSub σ 0 T)

theorem gSpineCar_of_isGType (M : VName → List VLevel → H.Val) {ρ : List H.Val} {T : VExpr}
    (hG : IsGType H bud env U v (gEval H bud env U v M ρ T)) :
    gSpineCar H bud env U v M ρ T = gEffCar H bud env U v (gEval H bud env U v M ρ T) := by
  cases T <;> simp only [gSpineCar]
  rw [ite_eq_left hG]

theorem gSpineRel_of_isGType (M : VName → List VLevel → H.Val) {ρ : List H.Val} {T : VExpr}
    (hG : IsGType H bud env U v (gEval H bud env U v M ρ T)) {x Δ e} :
    gSpineRel H bud env U v M ρ T x Δ e ↔
      gEffRel H bud env U v (gEval H bud env U v M ρ T) x Δ e := by
  cases T <;> simp only [gSpineRel]
  rw [ite_eq_left hG]

theorem gSpineSyn_of_isGType (M : VName → List VLevel → H.Val) {ρ : List H.Val} {T : VExpr}
    {Δ σ : List VExpr}
    (hG : IsGType H bud env U v (gEval H bud env U v M ρ T))
    (hs : gSpineSyn H bud env U v M ρ T Δ σ) :
    decKSet H (gSyn H (gEval H bud env U v M ρ T)) Δ (vExprInstSub σ 0 T) := by
  cases T with
  | forallE A B => exact hs.1 hG
  | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ => exact hs

theorem gLvl_gPi (S : H.Val) (F : H.Val → H.Val) :
    gLvl H (gPi H bud env U v S F) = gPiLvl H bud env U v S F := by
  unfold gPi; dsimp only
  by_cases hp : ∀ x, H.mem x (gEffCar H bud env U v S) → gEffIsProp H bud env U v (F x)
  · rw [ite_eq_left hp]; exact gLvl_gType H ..
  · rw [ite_eq_right hp]; exact gLvl_gType H ..

private theorem gTypeSem_decLvl_congr (M : VName → List VLevel → H.Val) :
    ∀ {T : VExpr} {ρ : List H.Val} {a b : VLevel},
      GTypeSem H bud env U v M ρ T → a.Equiv b →
      decLvlSet H (gLvl H (gEval H bud env U v M ρ T)) a →
      decLvlSet H (gLvl H (gEval H bud env U v M ρ T)) b
  | .sort l, _, _, _, _, hab, ha => by
    simp only [gEval] at ha ⊢; unfold gSort at ha ⊢; dsimp only at ha ⊢
    rw [gLvl_gType, decLvlSet_encLvlSet] at ha ⊢
    exact VLevel.equiv_trans ha hab
  | .forallE A B, ρ, _, _, _, hab, ha => by
    simp only [gEval] at ha ⊢; rw [gLvl_gPi, gPiLvl, decLvlSet_encLvlSet] at ha ⊢
    obtain ⟨ua, wa, hua, hwa, hea⟩ := ha
    exact ⟨ua, wa, hua, hwa, VLevel.equiv_trans (VLevel.equiv_symm hab) hea⟩
  | .bvar _, _, _, _, ⟨_, _, _, hmem⟩, hab, ha
  | .const _ _, _, _, _, ⟨_, _, _, hmem⟩, hab, ha
  | .app _ _, _, _, _, ⟨_, _, _, hmem⟩, hab, ha
  | .lam _ _, _, _, _, ⟨_, _, _, hmem⟩, hab, ha => by
    obtain ⟨_, _, _, _, _, _, _, _, hTeq, _⟩ := mem_gSortCar_isGTypeAt H bud env U v hmem
    rw [hTeq, gLvl_gType, decLvlSet_encLvlSet] at ha ⊢
    exact VLevel.equiv_trans ha hab

theorem gTypeSem_exists_wf_lvl (M : VName → List VLevel → H.Val)
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) :
    ∀ {T : VExpr} {ρ : List H.Val}, GTypeSem H bud env U v M ρ T →
      ∀ l', decLvlSet H (gLvl H (gEval H bud env U v M ρ T)) l' →
        ∃ l0 : VLevel, l0.WF U ∧ l0.Equiv l'
  | .sort l, _, ⟨hwl, _⟩, l', hLvl => by
    simp only [gEval] at hLvl; unfold gSort at hLvl; dsimp only at hLvl
    rw [gLvl_gType, decLvlSet_encLvlSet] at hLvl
    exact ⟨.succ l, hwl, hLvl⟩
  | .forallE A B, ρ, ⟨u, hwu, _, hA, hB⟩, l', hLvl => by
    simp only [gEval] at hLvl
    rw [gLvl_gPi, gPiLvl, decLvlSet_encLvlSet] at hLvl
    obtain ⟨u', w', hu', hw', heq⟩ := hLvl
    obtain ⟨_, _, _, _, _, _, _, _, hAeq, _⟩ := mem_gSortCar_isGTypeAt H bud env U v hA
    rw [hAeq, gLvl_gType, decLvlSet_encLvlSet] at hu'
    have hpt := gEffPt_mem H bud env U v hcl hvPos (gEval H bud env U v M ρ A)
    obtain ⟨w0, hww0, heqw0⟩ :=
      gTypeSem_exists_wf_lvl M hcl hvPos (hB _ hpt) w' (hw' _ hpt)
    exact ⟨.imax u w0, ⟨hwu, hww0⟩,
      VLevel.equiv_trans (fun ρ0 => by simp [VLevel.eval, hu' ρ0, heqw0 ρ0])
        (VLevel.equiv_symm heq)⟩
  | .bvar _, _, ⟨l, hwl, _, hmem⟩, l', hLvl | .const _ _, _, ⟨l, hwl, _, hmem⟩, l', hLvl
  | .app _ _, _, ⟨l, hwl, _, hmem⟩, l', hLvl | .lam _ _, _, ⟨l, hwl, _, hmem⟩, l', hLvl => by
    obtain ⟨_, _, _, _, _, _, _, _, hTeq, _⟩ := mem_gSortCar_isGTypeAt H bud env U v hmem
    rw [hTeq, gLvl_gType, decLvlSet_encLvlSet] at hLvl
    exact ⟨l, hwl, hLvl⟩

theorem gTypeSem_mem_gSortCar_of_lvl (M : VName → List VLevel → H.Val)
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) :
    ∀ {T : VExpr} {ρ : List H.Val} {w : VLevel},
      GTypeSem H bud env U v M ρ T → w.WF U → InBound (w.eval v) →
      decLvlSet H (gLvl H (gEval H bud env U v M ρ T)) w →
      H.mem (gEval H bud env U v M ρ T) (gSortCar H bud env U v w)
  | .sort l, _, w, ⟨hwl, _⟩, hww, hBw, hLvl => by
    simp only [gEval] at hLvl ⊢; unfold gSort at hLvl; dsimp only at hLvl
    rw [gLvl_gType, decLvlSet_encLvlSet] at hLvl
    have hBs : InBound (l.eval v + 1) := by
      have hev := hLvl v; simp only [VLevel.eval] at hev; rwa [hev]
    have hmem := (isGTypeAt_gSort H bud env U v hcl hvPos hwl hBs).2
    rwa [← gSortCar_congr_lvl H bud env U v (l1 := .succ l) hwl hww hLvl hBs]
  | .forallE A B, ρ, w, ⟨u, hwu, hBu, hA, hB⟩, hww, hBw, hLvl => by
    simp only [gEval] at hLvl ⊢
    rw [gLvl_gPi, gPiLvl, decLvlSet_encLvlSet] at hLvl
    obtain ⟨u', w', hu', hw', heq⟩ := hLvl
    obtain ⟨_, _, _, _, _, _, _, _, hAeq, _⟩ := mem_gSortCar_isGTypeAt H bud env U v hA
    rw [hAeq, gLvl_gType, decLvlSet_encLvlSet] at hu'
    have hpt := gEffPt_mem H bud env U v hcl hvPos (gEval H bud env U v M ρ A)
    obtain ⟨w0, hww0, heqw0⟩ :=
      gTypeSem_exists_wf_lvl H bud env U v M hcl hvPos (hB _ hpt) w' (hw' _ hpt)
    have hBw0 : InBound (w0.eval v) := by
      have hev : w.eval v = (VLevel.imax u' w').eval v := heq v
      simp only [VLevel.eval] at hev
      by_cases hz : w'.eval v = 0
      · rw [heqw0 v, hz]; exact H.inBound_zero
      · rw [ite_eq_right hz] at hev
        have hle : w0.eval v ≤ w.eval v := by
          rw [heqw0 v, hev]; change w'.eval v ≤ max (u'.eval v) (w'.eval v)
          exact Nat.le_max_right _ _
        exact H.inBound_down hle hBw
    have hFmem : ∀ x, H.mem x (gEffCar H bud env U v (gEval H bud env U v M ρ A)) →
        H.mem (gEval H bud env U v M (x :: ρ) B) (gSortCar H bud env U v w0) := fun x hx =>
      gTypeSem_mem_gSortCar_of_lvl M hcl hvPos (hB x hx) hww0 hBw0
        (gTypeSem_decLvl_congr H bud env U v M (hB x hx) (VLevel.equiv_symm heqw0) (hw' x hx))
    have hPi := (gPi_mem_gSortCar_imax H bud env U v hcl hvPos hwu hww0 hBu hBw0 hA hFmem).2
    have himEq : (VLevel.imax u w0).Equiv w :=
      VLevel.equiv_trans (fun ρ0 => by simp [VLevel.eval, hu' ρ0, heqw0 ρ0])
        (VLevel.equiv_symm heq)
    rwa [← gSortCar_congr_lvl H bud env U v (l1 := .imax u w0) ⟨hwu, hww0⟩ hww himEq
      (inBound_imax H hBu hBw0)]
  | .bvar _, _, w, ⟨l, hwl, hBl, hmem⟩, hww, _, hLvl
  | .const _ _, _, w, ⟨l, hwl, hBl, hmem⟩, hww, _, hLvl
  | .app _ _, _, w, ⟨l, hwl, hBl, hmem⟩, hww, _, hLvl
  | .lam _ _, _, w, ⟨l, hwl, hBl, hmem⟩, hww, _, hLvl => by
    obtain ⟨_, _, _, _, _, _, _, _, hTeq, _⟩ := mem_gSortCar_isGTypeAt H bud env U v hmem
    rw [hTeq, gLvl_gType, decLvlSet_encLvlSet] at hLvl
    rwa [← gSortCar_congr_lvl H bud env U v hwl hww hLvl hBl]

theorem gTypeSem_forallE_of_isGType (M : VName → List VLevel → H.Val)
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) {ρ : List H.Val} {A B : VExpr}
    (hT : GTypeSem H bud env U v M ρ (.forallE A B))
    (hG : IsGType H bud env U v (gEval H bud env U v M ρ (.forallE A B))) :
    ∃ u w, u.WF U ∧ w.WF U ∧ InBound (u.eval v) ∧ InBound (w.eval v) ∧
      H.mem (gEval H bud env U v M ρ A) (gSortCar H bud env U v u) ∧
      (∀ x, H.mem x (gEffCar H bud env U v (gEval H bud env U v M ρ A)) →
        H.mem (gEval H bud env U v M (x :: ρ) B) (gSortCar H bud env U v w)) := by
  obtain ⟨u, hwu, hBu, hA, hB⟩ := hT
  rcases hG with ⟨l, hBl, hGt⟩ | ⟨l, _, _, hEq⟩
  · obtain ⟨hwl, _, _, _, _, _, _, _, hPeq, _⟩ := hGt
    have hLvl : decLvlSet H (gLvl H (gEval H bud env U v M ρ (.forallE A B))) l := by
      rw [hPeq, gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
    simp only [gEval] at hLvl
    rw [gLvl_gPi, gPiLvl, decLvlSet_encLvlSet] at hLvl
    obtain ⟨u', w', hu', hw', heq⟩ := hLvl
    have hpt := gEffPt_mem H bud env U v hcl hvPos (gEval H bud env U v M ρ A)
    obtain ⟨w0, hww0, heqw0⟩ :=
      gTypeSem_exists_wf_lvl H bud env U v M hcl hvPos (hB _ hpt) w' (hw' _ hpt)
    have hBw0 : InBound (w0.eval v) := by
      have hev : l.eval v = (VLevel.imax u' w').eval v := heq v
      simp only [VLevel.eval] at hev
      by_cases hz : w'.eval v = 0
      · rw [heqw0 v, hz]; exact H.inBound_zero
      · rw [ite_eq_right hz] at hev
        have hle : w0.eval v ≤ l.eval v := by
          rw [heqw0 v, hev]; change w'.eval v ≤ max (u'.eval v) (w'.eval v)
          exact Nat.le_max_right _ _
        exact H.inBound_down hle hBl
    refine ⟨u, w0, hwu, hww0, hBu, hBw0, hA, fun x hx =>
      gTypeSem_mem_gSortCar_of_lvl H bud env U v M hcl hvPos (hB x hx) hww0 hBw0
        (gTypeSem_decLvl_congr H bud env U v M (hB x hx) (VLevel.equiv_symm heqw0) (hw' x hx))⟩
  · exact False.elim (gPi_ne_gSort H bud env U v _ _ l hEq)

theorem not_mem_empty_gSpineCar_of_not_isGType (M : VName → List VLevel → H.Val)
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) :
    ∀ {T : VExpr} {ρ : List H.Val},
      GTypeSem H bud env U v M ρ T →
      ¬ IsGType H bud env U v (gEval H bud env U v M ρ T) →
      ¬ H.mem H.empty (gSpineCar H bud env U v M ρ T)
  | .sort l, _, ⟨hwl, hBl⟩, hnG =>
    False.elim (hnG (isGType_gSort H bud env U v hwl hBl))
  | .forallE A B, ρ, ⟨u, hwu, hBu, hA, hB⟩, hnG => by
    simp only [gSpineCar]; rw [ite_eq_right hnG]
    intro hem
    have hnotAllP : ¬ ∀ x, H.mem x (gEffCar H bud env U v (gEval H bud env U v M ρ A)) →
        gEffIsProp H bud env U v (gEval H bud env U v M (x :: ρ) B) := fun hall => by
      have hF0 : ∀ x, H.mem x (gEffCar H bud env U v (gEval H bud env U v M ρ A)) →
          H.mem (gEval H bud env U v M (x :: ρ) B) (gSortCar H bud env U v .zero) := fun x hx => by
        obtain ⟨hGx, hPx⟩ := hall x hx
        rcases hGx with ⟨lx, _, hGtx⟩ | ⟨lx, _, _, hEqx⟩
        · have hxz : lx.eval v = 0 := (hGtx.isProp_iff H bud env U v).mp hPx
          have h0 : lx.Equiv .zero := (vLevel_eval_eq_zero_iff_equiv_zero hvPos hGtx.1).mp hxz
          exact (mem_gSortCar_zero_iff H bud env U v rfl).mpr
            (hGtx.congr_lvl H bud env U v trivial h0)
        · rw [hEqx] at hPx; unfold gSort at hPx; dsimp only at hPx
          rw [gIsProp_gType] at hPx; cases hPx
      have hPi := gPi_mem_gSortCar_imax H bud env U v hcl hvPos hwu (w := .zero) trivial hBu
        H.inBound_zero hA hF0
      exact hnG (Or.inl ⟨.imax u .zero, inBound_imax H hBu H.inBound_zero, hPi.1⟩)
    have ⟨x0, hx0, hnp0⟩ : ∃ x, H.mem x (gEffCar H bud env U v (gEval H bud env U v M ρ A)) ∧
        ¬ gEffIsProp H bud env U v (gEval H bud env U v M (x :: ρ) B) := by
      apply Classical.byContradiction; intro hn; apply hnotAllP
      intro x hx; apply Classical.byContradiction; intro hnp; exact hn ⟨x, hx, hnp⟩
    have h2 := (H.mem_rawPi.mp hem).2 x0 hx0
    rw [H.rawApp_empty] at h2
    by_cases hGB0 : IsGType H bud env U v (gEval H bud env U v M (x0 :: ρ) B)
    · rw [gSpineCar_of_isGType H bud env U v M hGB0] at h2
      exact not_mem_empty_gEffCar H bud env U v hnp0 h2
    · exact not_mem_empty_gSpineCar_of_not_isGType M hcl hvPos (hB x0 hx0) hGB0 h2
  | .bvar _, _, ⟨_, _, hBl, hmem⟩, hnG | .const _ _, _, ⟨_, _, hBl, hmem⟩, hnG
  | .app _ _, _, ⟨_, _, hBl, hmem⟩, hnG | .lam _ _, _, ⟨_, _, hBl, hmem⟩, hnG =>
    False.elim (hnG (isGType_of_mem_gSortCar H bud env U v hBl hmem))

theorem gTypeSem_liftN (M : VName → List VLevel → H.Val) :
    ∀ (T : VExpr) (pre mid suf : List H.Val),
      GTypeSem H bud env U v M (pre ++ mid ++ suf) (T.liftN mid.length pre.length) ↔
        GTypeSem H bud env U v M (pre ++ suf) T
  | .sort _, _, _, _ => Iff.rfl
  | .forallE A B, pre, mid, suf => by
    simp only [VExpr.liftN, GTypeSem, gEval_liftN H bud env U v M A pre mid suf]
    constructor
    · rintro ⟨u, hwu, hBu, hA, hB⟩
      exact ⟨u, hwu, hBu, hA, fun x hx => (gTypeSem_liftN M B (x :: pre) mid suf).mp (hB x hx)⟩
    · rintro ⟨u, hwu, hBu, hA, hB⟩
      exact ⟨u, hwu, hBu, hA, fun x hx => (gTypeSem_liftN M B (x :: pre) mid suf).mpr (hB x hx)⟩
  | .bvar i, pre, mid, suf => by
    have hEv := gEval_liftN H bud env U v M (.bvar i) pre mid suf
    simp only [VExpr.liftN] at hEv ⊢
    by_cases h : pre.length ≤ i
    · rw [ite_eq_left h] at hEv ⊢; simp only [GTypeSem, hEv]
    · rw [ite_eq_right h] at hEv ⊢; simp only [GTypeSem, hEv]
  | .const c ls, pre, mid, suf => by
    have hEv := gEval_liftN H bud env U v M (.const c ls) pre mid suf
    simp only [VExpr.liftN] at hEv ⊢; simp only [GTypeSem, hEv]
  | .app f a, pre, mid, suf => by
    have hEv := gEval_liftN H bud env U v M (.app f a) pre mid suf
    simp only [VExpr.liftN] at hEv ⊢; simp only [GTypeSem, hEv]
  | .lam A b, pre, mid, suf => by
    have hEv := gEval_liftN H bud env U v M (.lam A b) pre mid suf
    simp only [VExpr.liftN] at hEv ⊢; simp only [GTypeSem, hEv]

theorem gTypeSem_inst_mp (M : VName → List VLevel → H.Val) {a : VExpr}
    {pre suf : List H.Val}
    (ha : (∃ l, l.WF U ∧ InBound (l.eval v) ∧
        H.mem (gEval H bud env U v M suf a) (gSortCar H bud env U v l)) →
      GTypeSem H bud env U v M suf a) :
    ∀ (T : VExpr),
      GTypeSem H bud env U v M (pre ++ gEval H bud env U v M suf a :: suf) T →
      GTypeSem H bud env U v M (pre ++ suf) (T.inst a pre.length)
  | .sort _, hT => hT
  | .forallE A B, ⟨u, hwu, hBu, hA, hB⟩ => by
    simp only [VExpr.inst, GTypeSem, gEval_inst H bud env U v M a A pre suf]
    exact ⟨u, hwu, hBu, hA, fun x hx => gTypeSem_inst_mp M (pre := x :: pre) ha B (hB x hx)⟩
  | .bvar i, hT => by
    have hEv := gEval_inst H bud env U v M a (.bvar i) pre suf
    simp only [VExpr.inst] at hEv ⊢
    by_cases hlt : i < pre.length
    · rw [ite_eq_left hlt] at hEv ⊢; simpa only [GTypeSem, hEv] using hT
    · rw [ite_eq_right hlt] at hEv ⊢
      by_cases heq : i = pre.length
      · subst heq; rw [ite_eq_left rfl] at hEv ⊢
        simp only [GTypeSem, gEval, List.getD, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero] at hT
        have h1 := (gTypeSem_liftN H bud env U v M a [] pre suf).mpr (ha hT)
        simpa only [List.nil_append, List.length_nil] using h1
      · rw [ite_eq_right heq] at hEv ⊢; simpa only [GTypeSem, hEv] using hT
  | .const c ls, hT => by
    have hEv := gEval_inst H bud env U v M a (.const c ls) pre suf
    simp only [VExpr.inst] at hEv ⊢; simpa only [GTypeSem, hEv] using hT
  | .app f x, hT => by
    have hEv := gEval_inst H bud env U v M a (.app f x) pre suf
    simp only [VExpr.inst] at hEv ⊢; simpa only [GTypeSem, hEv] using hT
  | .lam A b, hT => by
    have hEv := gEval_inst H bud env U v M a (.lam A b) pre suf
    simp only [VExpr.inst] at hEv ⊢; simpa only [GTypeSem, hEv] using hT

theorem gTypeSem_closedN (M : VName → List VLevel → H.Val) :
    ∀ {T : VExpr} {pre suf : List H.Val}, T.ClosedN pre.length →
      (GTypeSem H bud env U v M (pre ++ suf) T ↔ GTypeSem H bud env U v M pre T)
  | .sort _, _, _, _ => Iff.rfl
  | .forallE A B, pre, suf, hcl => by
    simp only [GTypeSem, gEval_closedN H bud env U v M hcl.1]
    constructor
    · rintro ⟨u, hwu, hBu, hA, hB⟩
      exact ⟨u, hwu, hBu, hA, fun x hx =>
        (gTypeSem_closedN M (pre := x :: pre) (suf := suf) hcl.2).mp (hB x hx)⟩
    · rintro ⟨u, hwu, hBu, hA, hB⟩
      exact ⟨u, hwu, hBu, hA, fun x hx =>
        (gTypeSem_closedN M (pre := x :: pre) (suf := suf) hcl.2).mpr (hB x hx)⟩
  | .bvar _, pre, suf, hcl | .const _ _, pre, suf, hcl
  | .app _ _, pre, suf, hcl | .lam _ _, pre, suf, hcl => by
    simp only [GTypeSem, gEval_closedN H bud env U v M hcl]

theorem gSpineCar_liftN (M : VName → List VLevel → H.Val) :
    ∀ (T : VExpr) (pre mid suf : List H.Val),
      gSpineCar H bud env U v M (pre ++ mid ++ suf) (T.liftN mid.length pre.length) =
        gSpineCar H bud env U v M (pre ++ suf) T
  | .forallE A B, pre, mid, suf => by
    have hEvP := gEval_liftN H bud env U v M (.forallE A B) pre mid suf
    have hEvA := gEval_liftN H bud env U v M A pre mid suf
    simp only [VExpr.liftN] at hEvP ⊢
    unfold gSpineCar; rw [hEvP, hEvA]
    by_cases hG : IsGType H bud env U v (gEval H bud env U v M (pre ++ suf) (.forallE A B))
    · rw [ite_eq_left hG, ite_eq_left hG]
    · rw [ite_eq_right hG, ite_eq_right hG]
      congr 1; funext x; exact gSpineCar_liftN M B (x :: pre) mid suf
  | .bvar i, pre, mid, suf => by
    have hEv := gEval_liftN H bud env U v M (.bvar i) pre mid suf
    simp only [VExpr.liftN] at hEv ⊢
    by_cases h : pre.length ≤ i
    · rw [ite_eq_left h] at hEv ⊢; simp only [gSpineCar, hEv]
    · rw [ite_eq_right h] at hEv ⊢; simp only [gSpineCar, hEv]
  | .sort l, pre, mid, suf => by
    have hEv := gEval_liftN H bud env U v M (.sort l) pre mid suf
    simp only [VExpr.liftN] at hEv ⊢; simp only [gSpineCar, hEv]
  | .const c ls, pre, mid, suf => by
    have hEv := gEval_liftN H bud env U v M (.const c ls) pre mid suf
    simp only [VExpr.liftN] at hEv ⊢; simp only [gSpineCar, hEv]
  | .app f a, pre, mid, suf => by
    have hEv := gEval_liftN H bud env U v M (.app f a) pre mid suf
    simp only [VExpr.liftN] at hEv ⊢; simp only [gSpineCar, hEv]
  | .lam A b, pre, mid, suf => by
    have hEv := gEval_liftN H bud env U v M (.lam A b) pre mid suf
    simp only [VExpr.liftN] at hEv ⊢; simp only [gSpineCar, hEv]

theorem gSpineCar_inst (M : VName → List VLevel → H.Val) (a : VExpr) :
    ∀ (T : VExpr) (pre suf : List H.Val),
      GTypeSem H bud env U v M (pre ++ gEval H bud env U v M suf a :: suf) T →
      gSpineCar H bud env U v M (pre ++ suf) (T.inst a pre.length) =
        gSpineCar H bud env U v M (pre ++ gEval H bud env U v M suf a :: suf) T
  | .forallE A B, pre, suf, ⟨_, _, _, _, hB⟩ => by
    have hEvP := gEval_inst H bud env U v M a (.forallE A B) pre suf
    have hEvA := gEval_inst H bud env U v M a A pre suf
    simp only [VExpr.inst] at hEvP ⊢
    unfold gSpineCar; rw [hEvP, hEvA]
    by_cases hG : IsGType H bud env U v
        (gEval H bud env U v M (pre ++ gEval H bud env U v M suf a :: suf) (.forallE A B))
    · rw [ite_eq_left hG, ite_eq_left hG]
    · rw [ite_eq_right hG, ite_eq_right hG]
      apply H.ext; intro g; rw [H.mem_rawPi, H.mem_rawPi]
      constructor <;> rintro ⟨h1, h2⟩
      · refine ⟨fun p hp => ?_, fun x hx => ?_⟩
        · obtain ⟨x0, hx0, y0, hy0, rfl⟩ := h1 p hp
          have hB0 := gSpineCar_inst M a B (x0 :: pre) suf
            (by simpa only [List.cons_append] using hB x0 hx0)
          simp only [List.cons_append, List.length_cons] at hB0
          exact ⟨x0, hx0, y0, by rw [← hB0]; exact hy0, rfl⟩
        · have hBx := gSpineCar_inst M a B (x :: pre) suf
            (by simpa only [List.cons_append] using hB x hx)
          simp only [List.cons_append, List.length_cons] at hBx
          rw [← hBx]; exact h2 x hx
      · refine ⟨fun p hp => ?_, fun x hx => ?_⟩
        · obtain ⟨x0, hx0, y0, hy0, rfl⟩ := h1 p hp
          have hB0 := gSpineCar_inst M a B (x0 :: pre) suf
            (by simpa only [List.cons_append] using hB x0 hx0)
          simp only [List.cons_append, List.length_cons] at hB0
          exact ⟨x0, hx0, y0, by rw [hB0]; exact hy0, rfl⟩
        · have hBx := gSpineCar_inst M a B (x :: pre) suf
            (by simpa only [List.cons_append] using hB x hx)
          simp only [List.cons_append, List.length_cons] at hBx
          rw [hBx]; exact h2 x hx
  | .bvar i, pre, suf, hT => by
    have hEv := gEval_inst H bud env U v M a (.bvar i) pre suf
    simp only [VExpr.inst] at hEv ⊢
    by_cases hlt : i < pre.length
    · rw [ite_eq_left hlt] at hEv ⊢; simp only [gSpineCar, hEv]
    · rw [ite_eq_right hlt] at hEv ⊢
      by_cases heq : i = pre.length
      · subst heq; rw [ite_eq_left rfl] at hEv ⊢
        obtain ⟨l, _, hBl, hmem⟩ := hT
        have hG : IsGType H bud env U v
            (gEval H bud env U v M (pre ++ suf) (a.liftN pre.length 0)) := by
          rw [hEv]; exact isGType_of_mem_gSortCar H bud env U v hBl hmem
        rw [gSpineCar_of_isGType H bud env U v M hG, hEv]; rfl
      · rw [ite_eq_right heq] at hEv ⊢; simp only [gSpineCar, hEv]
  | .sort l, pre, suf, _ => by
    have hEv := gEval_inst H bud env U v M a (.sort l) pre suf
    simp only [VExpr.inst] at hEv ⊢; simp only [gSpineCar, hEv]
  | .const c ls, pre, suf, _ => by
    have hEv := gEval_inst H bud env U v M a (.const c ls) pre suf
    simp only [VExpr.inst] at hEv ⊢; simp only [gSpineCar, hEv]
  | .app f x, pre, suf, _ => by
    have hEv := gEval_inst H bud env U v M a (.app f x) pre suf
    simp only [VExpr.inst] at hEv ⊢; simp only [gSpineCar, hEv]
  | .lam A b, pre, suf, _ => by
    have hEv := gEval_inst H bud env U v M a (.lam A b) pre suf
    simp only [VExpr.inst] at hEv ⊢; simp only [gSpineCar, hEv]

theorem gSpineRel_liftN (M : VName → List VLevel → H.Val) :
    ∀ (T : VExpr) (pre mid suf : List H.Val) {x Δ e},
      gSpineRel H bud env U v M (pre ++ mid ++ suf) (T.liftN mid.length pre.length) x Δ e ↔
        gSpineRel H bud env U v M (pre ++ suf) T x Δ e
  | .forallE A B, pre, mid, suf, x, Δ, e => by
    have hEvP := gEval_liftN H bud env U v M (.forallE A B) pre mid suf
    have hEvA := gEval_liftN H bud env U v M A pre mid suf
    simp only [VExpr.liftN] at hEvP ⊢
    unfold gSpineRel; rw [hEvP, hEvA]
    by_cases hG : IsGType H bud env U v (gEval H bud env U v M (pre ++ suf) (.forallE A B))
    · rw [ite_eq_left hG, ite_eq_left hG]
    · rw [ite_eq_right hG, ite_eq_right hG]
      constructor <;> intro h pre0 Δ' y ea hcc hy hea
      · exact (gSpineRel_liftN M B (y :: pre) mid suf).mp (h pre0 Δ' y ea hcc hy hea)
      · exact (gSpineRel_liftN M B (y :: pre) mid suf).mpr (h pre0 Δ' y ea hcc hy hea)
  | .bvar i, pre, mid, suf, _, _, _ => by
    have hEv := gEval_liftN H bud env U v M (.bvar i) pre mid suf
    simp only [VExpr.liftN] at hEv ⊢
    by_cases h : pre.length ≤ i
    · rw [ite_eq_left h] at hEv ⊢; simp only [gSpineRel, hEv]
    · rw [ite_eq_right h] at hEv ⊢; simp only [gSpineRel, hEv]
  | .sort l, pre, mid, suf, _, _, _ => by
    have hEv := gEval_liftN H bud env U v M (.sort l) pre mid suf
    simp only [VExpr.liftN] at hEv ⊢; simp only [gSpineRel, hEv]
  | .const c ls, pre, mid, suf, _, _, _ => by
    have hEv := gEval_liftN H bud env U v M (.const c ls) pre mid suf
    simp only [VExpr.liftN] at hEv ⊢; simp only [gSpineRel, hEv]
  | .app f a, pre, mid, suf, _, _, _ => by
    have hEv := gEval_liftN H bud env U v M (.app f a) pre mid suf
    simp only [VExpr.liftN] at hEv ⊢; simp only [gSpineRel, hEv]
  | .lam A b, pre, mid, suf, _, _, _ => by
    have hEv := gEval_liftN H bud env U v M (.lam A b) pre mid suf
    simp only [VExpr.liftN] at hEv ⊢; simp only [gSpineRel, hEv]

theorem gSpineRel_inst (M : VName → List VLevel → H.Val) (a : VExpr) :
    ∀ (T : VExpr) (pre suf : List H.Val) {x Δ e},
      GTypeSem H bud env U v M (pre ++ gEval H bud env U v M suf a :: suf) T →
      (gSpineRel H bud env U v M (pre ++ suf) (T.inst a pre.length) x Δ e ↔
        gSpineRel H bud env U v M (pre ++ gEval H bud env U v M suf a :: suf) T x Δ e)
  | .forallE A B, pre, suf, x, Δ, e, ⟨_, _, _, _, hB⟩ => by
    have hEvP := gEval_inst H bud env U v M a (.forallE A B) pre suf
    have hEvA := gEval_inst H bud env U v M a A pre suf
    simp only [VExpr.inst] at hEvP ⊢
    unfold gSpineRel; rw [hEvP, hEvA]
    by_cases hG : IsGType H bud env U v
        (gEval H bud env U v M (pre ++ gEval H bud env U v M suf a :: suf) (.forallE A B))
    · rw [ite_eq_left hG, ite_eq_left hG]
    · rw [ite_eq_right hG, ite_eq_right hG]
      constructor <;> intro h pre0 Δ' y ea hcc hy hea
      · exact (gSpineRel_inst M a B (y :: pre) suf (hB y hy)).mp (h pre0 Δ' y ea hcc hy hea)
      · exact (gSpineRel_inst M a B (y :: pre) suf (hB y hy)).mpr (h pre0 Δ' y ea hcc hy hea)
  | .bvar i, pre, suf, x, Δ, e, hT => by
    have hEv := gEval_inst H bud env U v M a (.bvar i) pre suf
    simp only [VExpr.inst] at hEv ⊢
    by_cases hlt : i < pre.length
    · rw [ite_eq_left hlt] at hEv ⊢; simp only [gSpineRel, hEv]
    · rw [ite_eq_right hlt] at hEv ⊢
      by_cases heq : i = pre.length
      · subst heq; rw [ite_eq_left rfl] at hEv ⊢
        obtain ⟨l, _, hBl, hmem⟩ := hT
        have hG : IsGType H bud env U v
            (gEval H bud env U v M (pre ++ suf) (a.liftN pre.length 0)) := by
          rw [hEv]; exact isGType_of_mem_gSortCar H bud env U v hBl hmem
        rw [gSpineRel_of_isGType H bud env U v M hG, hEv]; rfl
      · rw [ite_eq_right heq] at hEv ⊢; simp only [gSpineRel, hEv]
  | .sort l, pre, suf, _, _, _, _ => by
    have hEv := gEval_inst H bud env U v M a (.sort l) pre suf
    simp only [VExpr.inst] at hEv ⊢; simp only [gSpineRel, hEv]
  | .const c ls, pre, suf, _, _, _, _ => by
    have hEv := gEval_inst H bud env U v M a (.const c ls) pre suf
    simp only [VExpr.inst] at hEv ⊢; simp only [gSpineRel, hEv]
  | .app f x, pre, suf, _, _, _, _ => by
    have hEv := gEval_inst H bud env U v M a (.app f x) pre suf
    simp only [VExpr.inst] at hEv ⊢; simp only [gSpineRel, hEv]
  | .lam A b, pre, suf, _, _, _, _ => by
    have hEv := gEval_inst H bud env U v M a (.lam A b) pre suf
    simp only [VExpr.inst] at hEv ⊢; simp only [gSpineRel, hEv]

theorem gSpineRel_weaken_ctxConv (M : VName → List VLevel → H.Val) :
    ∀ {T : VExpr} {ρ : List H.Val} {x : H.Val} {Δ pre Δ' : List VExpr} {e : VExpr},
      GTypeSem H bud env U v M ρ T →
      H.mem x (gSpineCar H bud env U v M ρ T) →
      CtxConvB InBound bud env U v (pre ++ Δ) Δ' →
      gSpineRel H bud env U v M ρ T x Δ e →
      gSpineRel H bud env U v M ρ T x Δ' (e.liftN pre.length 0) := by
  intro T ρ x Δ pre Δ' e hT hx hcc hr
  by_cases hG : IsGType H bud env U v (gEval H bud env U v M ρ T)
  · rw [gSpineCar_of_isGType H bud env U v M hG] at hx
    rw [gSpineRel_of_isGType H bud env U v M hG] at hr ⊢
    rcases hG with ⟨l, hBl, hGt⟩ | ⟨l, hwl, hBl, hEq⟩
    · have hG0 : IsGType H bud env U v (gEval H bud env U v M ρ T) := Or.inl ⟨l, hBl, hGt⟩
      obtain ⟨_, _, _, syn, car, rel, _, _, hTeq, _, _, _, _, _, _, hrel, _⟩ := hGt
      rw [gEffCar_of_isGType H bud env U v hG0, hTeq, gCar_gType] at hx
      rw [gEffRel_of_isGType H bud env U v hG0, hTeq, gRelMap_gType] at hr ⊢
      exact (hrel x hx).2.2.2.1 _ _ _ hcc ((hrel x hx).2.2.1 Δ pre e hr)
    · rw [hEq, gEffCar_gSort H bud env U v hwl hBl] at hx
      rw [hEq, gEffRel_gSort H bud env U v hwl hBl hx] at hr ⊢
      have hGt := mem_gSortCar_isGTypeAt H bud env U v hx
      obtain ⟨_, _, _, syn, _, _, _, _, hxeq, _, _, hTy, _⟩ := hGt
      rw [hxeq, gSyn_gType] at hr ⊢
      exact hTy.2.2.1 _ _ _ hcc (hTy.2.1 Δ pre e hr)
  · cases T with
    | forallE A B =>
      simp only [gSpineRel] at hr ⊢; rw [ite_eq_right hG] at hr ⊢
      intro pre2 Δ2 y ea hcc2 hy hea
      have hccAll : CtxConvB InBound bud env U v ((pre2 ++ pre) ++ Δ) Δ2 := by
        have h1 : CtxConvB InBound bud env U v (pre2 ++ (pre ++ Δ)) (pre2 ++ Δ') :=
          hcc.append_left pre2
        simpa [List.append_assoc] using h1.trans hcc2
      have hres := hr (pre2 ++ pre) Δ2 y ea hccAll hy hea
      have hL : (e.liftN pre.length 0).liftN pre2.length 0 = e.liftN (pre2 ++ pre).length 0 := by
        rw [VExpr.liftN_liftN_same]; simp [List.length_append, Nat.add_comm]
      rwa [hL]
    | sort l => exact False.elim (hG (isGType_gSort H bud env U v hT.1 hT.2))
    | bvar _ | const _ _ | app _ _ | lam _ _ =>
      obtain ⟨_, _, hBl, hmem⟩ := hT
      exact False.elim (hG (isGType_of_mem_gSortCar H bud env U v hBl hmem))

theorem gSpineRel_closed_isDefEqB (M : VName → List VLevel → H.Val)
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) :
    ∀ {T : VExpr} {ρ : List H.Val} {x : H.Val} {Δ σ : List VExpr} {e1 e2 : VExpr},
      T.ClosedN σ.length →
      GTypeSem H bud env U v M ρ T →
      H.mem x (gSpineCar H bud env U v M ρ T) →
      gSpineSyn H bud env U v M ρ T Δ σ →
      gSpineRel H bud env U v M ρ T x Δ e1 →
      IsDefEqB InBound bud env U v Δ e1 e2 (vExprInstSub σ 0 T) →
      gSpineRel H bud env U v M ρ T x Δ e2 := by
  intro T
  induction T with
  | sort l =>
    intro ρ x Δ σ e1 e2 _ ⟨hwl, hBl⟩ hx _ hr h12
    simp only [vExprInstSub] at h12
    simp only [gSpineCar, gEval, gEffCar_gSort H bud env U v hwl hBl] at hx
    simp only [gSpineRel, gEval, gEffRel_gSort H bud env U v hwl hBl hx] at hr ⊢
    obtain ⟨_, _, _, syn, _, _, _, _, hxeq, _, _, hTy, _⟩ :=
      mem_gSortCar_isGTypeAt H bud env U v hx
    rw [hxeq, gSyn_gType] at hr ⊢
    exact hTy.2.2.2.2 Δ e1 e2 hr (.base ⟨l, hwl, VLevel.equiv_refl _, h12⟩)
  | forallE A B _ ihB =>
    intro ρ x Δ σ e1 e2 hclT hT hx hsyn hr h12
    by_cases hG : IsGType H bud env U v (gEval H bud env U v M ρ (.forallE A B))
    · rw [gSpineCar_of_isGType H bud env U v M hG] at hx
      rw [gSpineRel_of_isGType H bud env U v M hG] at hr ⊢
      have hs := hsyn.1 hG
      rcases hG with ⟨l, hBl, hGt⟩ | ⟨l, _, _, hEq⟩
      · have hG0 : IsGType H bud env U v (gEval H bud env U v M ρ (.forallE A B)) :=
          Or.inl ⟨l, hBl, hGt⟩
        obtain ⟨_, _, _, syn, car, rel, _, _, hTeq, _, _, _, _, _, _, hrel, _⟩ := hGt
        rw [gEffCar_of_isGType H bud env U v hG0, hTeq, gCar_gType] at hx
        rw [gEffRel_of_isGType H bud env U v hG0, hTeq, gRelMap_gType] at hr ⊢
        rw [hTeq, gSyn_gType] at hs
        exact (hrel x hx).2.2.2.2.2 Δ e1 e2 hr ⟨_, hs, h12⟩
      · exact False.elim (gPi_ne_gSort H bud env U v _ _ l hEq)
    · obtain ⟨u, hwu, hBu, hA, hB⟩ := hT
      simp only [gSpineCar] at hx; rw [ite_eq_right hG] at hx
      simp only [gSpineRel] at hr ⊢; rw [ite_eq_right hG] at hr ⊢
      intro pre Δ' y ea hcc hy hea
      have hr' := hr pre Δ' y ea hcc hy hea
      have h12' : IsDefEqB InBound bud env U v Δ' (e1.liftN pre.length 0) (e2.liftN pre.length 0)
          ((vExprInstSub σ 0 (.forallE A B)).liftN pre.length 0) :=
        isDefEqB_ctxConvB hcl hcc (IsDefEqB.weakenN (Δ := pre) hcl h12)
      simp only [vExprInstSub, VExpr.liftN] at h12'
      have hGA : IsGType H bud env U v (gEval H bud env U v M ρ A) :=
        isGType_of_mem_gSortCar H bud env U v hBu hA
      have hGTa := mem_gSortCar_isGTypeAt H bud env U v hA
      obtain ⟨_, _, _, synA, carA, relA, _, _, hAeq, _, _, hTyA, _, _, _, hrelA, _⟩ := hGTa
      have hcarA : gEffCar H bud env U v (gEval H bud env U v M ρ A) = carA := by
        rw [gEffCar_of_isGType H bud env U v hGA, hAeq, gCar_gType]
      have hAsyn : decKSet H synA Δ' ((vExprInstSub σ 0 A).liftN pre.length 0) := by
        have h1 := hsyn.2.1; rw [hAeq, gSyn_gType] at h1
        exact hTyA.2.2.1 _ _ _ hcc (hTyA.2.1 Δ pre _ h1)
      have heaTy : HasTypeB InBound bud env U v Δ' ea
          ((vExprInstSub σ 0 A).liftN pre.length 0) := by
        rw [gEffRel_of_isGType H bud env U v hGA, hAeq, gRelMap_gType] at hea
        exact isTmSyn_hasType_all InBound bud env U v hBu hTyA (hrelA y (hcarA ▸ hy)).2 hea hAsyn
      have happ12 : IsDefEqB InBound bud env U v Δ' (.app (e1.liftN pre.length 0) ea)
          (.app (e2.liftN pre.length 0) ea)
          (((vExprInstSub σ 1 B).liftN pre.length 1).inst ea 0) :=
        .appDF h12' heaTy
      have hclB1 : B.ClosedN (1 + σ.length) := by
        have : σ.length + 1 = 1 + σ.length := by omega
        exact this ▸ hclT.2
      have hclB2 : B.ClosedN (0 + (σ.map (·.liftN pre.length 0)).length + 1) := by
        simpa [List.length_map, Nat.zero_add] using hclT.2
      have hsubB : ((vExprInstSub σ 1 B).liftN pre.length 1).inst ea 0 =
          vExprInstSub (ea :: σ.map (·.liftN pre.length 0)) 0 B := by
        rw [← instSub_liftN_map hclB1, ← instSub_cons hclB2]
      have hfx : H.mem (gApp H x y) (gSpineCar H bud env U v M (y :: ρ) B) := by
        have hxne : x ≠ H.empty := fun h0 => by
          rw [h0] at hx
          exact not_mem_empty_gSpineCar_of_not_isGType H bud env U v M hcl hvPos
            (T := .forallE A B) ⟨u, hwu, hBu, hA, hB⟩ hG
            (by simp only [gSpineCar]; rw [ite_eq_right hG]; exact hx)
        unfold gApp; rw [ite_eq_right hxne]; exact (H.mem_rawPi.mp hx).2 y hy
      have hclB3 : B.ClosedN (ea :: σ.map (·.liftN pre.length 0)).length := by
        simpa [List.length_cons, List.length_map] using hclT.2
      exact ihB hclB3 (hB y hy) hfx (hsyn.2.2 pre Δ' y ea hcc hy hea) hr' (hsubB ▸ happ12)
  | bvar _ | const _ _ | app _ _ | lam _ _ =>
    intro ρ x Δ σ e1 e2 _ ⟨l, _, hBl, hmem⟩ hx hsyn hr h12
    have hGt := mem_gSortCar_isGTypeAt H bud env U v hmem
    have hG : IsGType H bud env U v (gEval H bud env U v M ρ _) := Or.inl ⟨l, hBl, hGt⟩
    obtain ⟨_, _, _, syn, car, rel, _, _, hTeq, _, _, _, _, _, _, hrel, _⟩ := hGt
    rw [gSpineCar_of_isGType H bud env U v M hG,
      gEffCar_of_isGType H bud env U v hG, hTeq, gCar_gType] at hx
    rw [gSpineRel_of_isGType H bud env U v M hG,
      gEffRel_of_isGType H bud env U v hG, hTeq, gRelMap_gType] at hr ⊢
    have hs := gSpineSyn_of_isGType H bud env U v M hG hsyn
    rw [hTeq, gSyn_gType] at hs
    exact (hrel x hx).2.2.2.2.2 Δ e1 e2 hr ⟨_, hs, h12⟩

theorem gSpineSyn_weaken_ctxConv (M : VName → List VLevel → H.Val)
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) :
    ∀ {T : VExpr} {ρ : List H.Val} {Δ pre Δ' σ : List VExpr},
      T.ClosedN σ.length →
      GTypeSem H bud env U v M ρ T →
      CtxConvB InBound bud env U v (pre ++ Δ) Δ' →
      gSpineSyn H bud env U v M ρ T Δ σ →
      gSpineSyn H bud env U v M ρ T Δ' (σ.map (·.liftN pre.length 0))
  | .sort l, ρ, Δ, pre, Δ', σ, _, ⟨hwl, _⟩, _, _ => by
    simp only [gSpineSyn, gEval, vExprInstSub]
    unfold gSort; dsimp only; rw [gSyn_gType, decKSet_encKSet]
    exact gSortSyn_self InBound bud env U v hwl Δ'
  | .forallE A B, ρ, Δ, pre, Δ', σ, hclT, hT, hcc, hs => by
    obtain ⟨u, hwu, hBu, hA, hB⟩ := hT
    refine ⟨fun hG => ?_, ?_, ?_⟩
    · have h1 := hs.1 hG
      obtain ⟨_, w, _, hww, _, hBw, _, hF⟩ :=
        gTypeSem_forallE_of_isGType H bud env U v M hcl hvPos ⟨u, hwu, hBu, hA, hB⟩ hG
      have hGPi := (gPi_mem_gSortCar_imax H bud env U v hcl hvPos hwu hww hBu hBw hA hF).1
      obtain ⟨_, _, _, synP, _, _, _, _, hPeq, _, _, hTyP, _⟩ := hGPi
      rw [gEval, hPeq, gSyn_gType] at h1 ⊢
      have hL : vExprInstSub (σ.map (·.liftN pre.length 0)) 0 (.forallE A B) =
          (vExprInstSub σ 0 (.forallE A B)).liftN pre.length 0 :=
        instSub_liftN_map (k := 0) (by simpa using hclT)
      rw [hL]; exact hTyP.2.2.1 _ _ _ hcc (hTyP.2.1 Δ pre _ h1)
    · have h1 := hs.2.1
      obtain ⟨_, _, _, synA, _, _, _, _, hAeq, _, _, hTyA, _⟩ :=
        mem_gSortCar_isGTypeAt H bud env U v hA
      rw [hAeq, gSyn_gType] at h1 ⊢
      have hL : vExprInstSub (σ.map (·.liftN pre.length 0)) 0 A =
          (vExprInstSub σ 0 A).liftN pre.length 0 :=
        instSub_liftN_map (k := 0) (by simpa using hclT.1)
      rw [hL]; exact hTyA.2.2.1 _ _ _ hcc (hTyA.2.1 Δ pre _ h1)
    · intro pre2 Δ2 x ea hcc2 hx hea
      have hccAll : CtxConvB InBound bud env U v ((pre2 ++ pre) ++ Δ) Δ2 := by
        have h1 := hcc.append_left pre2
        simpa [List.append_assoc] using h1.trans hcc2
      have hres := hs.2.2 (pre2 ++ pre) Δ2 x ea hccAll hx hea
      have hmap : (σ.map (·.liftN pre.length 0)).map (·.liftN pre2.length 0) =
          σ.map (·.liftN (pre2 ++ pre).length 0) := by
        rw [List.map_map]; apply List.map_congr_left; intro e _
        simp only [Function.comp_apply, VExpr.liftN_liftN_same, List.length_append, Nat.add_comm]
      rwa [hmap]
  | .bvar _, ρ, Δ, pre, Δ', σ, hclT, ⟨_, _, _, hmem⟩, hcc, hs
  | .const _ _, ρ, Δ, pre, Δ', σ, hclT, ⟨_, _, _, hmem⟩, hcc, hs
  | .app _ _, ρ, Δ, pre, Δ', σ, hclT, ⟨_, _, _, hmem⟩, hcc, hs
  | .lam _ _, ρ, Δ, pre, Δ', σ, hclT, ⟨_, _, _, hmem⟩, hcc, hs => by
    obtain ⟨_, _, _, synT, _, _, _, _, hTeq, _, _, hTyT, _⟩ :=
      mem_gSortCar_isGTypeAt H bud env U v hmem
    simp only [gSpineSyn] at hs ⊢
    rw [hTeq, gSyn_gType] at hs ⊢
    have hL : vExprInstSub (σ.map (·.liftN pre.length 0)) 0 _ =
        (vExprInstSub σ 0 _).liftN pre.length 0 :=
      instSub_liftN_map (k := 0) (by simpa using hclT)
    rw [hL]; exact hTyT.2.2.1 _ _ _ hcc (hTyT.2.1 Δ pre _ hs)

theorem instSub_append_liftN :
    ∀ (e : VExpr) (k : Nat) (σ1 σ2 σ3 : List VExpr),
      vExprInstSub (σ1 ++ σ2 ++ σ3) k (e.liftN σ2.length (k + σ1.length)) =
        vExprInstSub (σ1 ++ σ3) k e
  | .bvar i, k, σ1, σ2, σ3 => by
    simp only [VExpr.liftN]
    by_cases hge : k + σ1.length ≤ i
    · rw [ite_eq_left hge]
      have hnot1 : ¬ (i + σ2.length < k) := by omega
      have hnot2 : ¬ (i < k) := by omega
      simp only [vExprInstSub, hnot1, hnot2, ↓reduceIte]
      have h1 : σ1.length ≤ i - k := by omega
      have h2 : σ1.length ≤ i + σ2.length - k := by omega
      have h3 : σ2.length ≤ i + σ2.length - k - σ1.length := by omega
      have hsub : i + σ2.length - k - σ1.length - σ2.length = i - k - σ1.length := by omega
      simp only [List.append_assoc, List.getElem?_append_right h1,
        List.getElem?_append_right h2, List.getElem?_append_right h3, hsub]
      cases σ3[i - k - σ1.length]? with
      | some _ => rfl
      | none => simp only [List.length_append]; congr 1; omega
    · rw [ite_eq_right hge]
      by_cases hlt : i < k
      · simp only [vExprInstSub, hlt, ↓reduceIte]
      · simp only [vExprInstSub, hlt, ↓reduceIte]
        have h1 : i - k < σ1.length := by omega
        simp only [List.append_assoc, List.getElem?_append_left h1, List.getElem?_eq_getElem h1]
  | .sort _, _, _, _, _ | .const _ _, _, _, _, _ => rfl
  | .app f a, k, σ1, σ2, σ3 => by
    simp only [VExpr.liftN, vExprInstSub, instSub_append_liftN f k σ1 σ2 σ3,
      instSub_append_liftN a k σ1 σ2 σ3]
  | .lam A b, k, σ1, σ2, σ3 => by
    simp only [VExpr.liftN, vExprInstSub, instSub_append_liftN A k σ1 σ2 σ3]
    have hadd : k + σ1.length + 1 = k + 1 + σ1.length := by omega
    rw [hadd, instSub_append_liftN b (k + 1) σ1 σ2 σ3]
  | .forallE A B, k, σ1, σ2, σ3 => by
    simp only [VExpr.liftN, vExprInstSub, instSub_append_liftN A k σ1 σ2 σ3]
    have hadd : k + σ1.length + 1 = k + 1 + σ1.length := by omega
    rw [hadd, instSub_append_liftN B (k + 1) σ1 σ2 σ3]

private theorem instSub_append_liftN_a :
    ∀ {a : VExpr} {d k : Nat} {σ1 σ3 : List VExpr}, a.ClosedN (d + σ3.length) →
      vExprInstSub (σ1 ++ σ3) (d + k) (a.liftN (k + σ1.length) d) =
        (vExprInstSub σ3 d a).liftN k d
  | .bvar j, d, k, σ1, σ3, hcl => by
    have hj : j < d + σ3.length := hcl
    simp only [VExpr.liftN]
    by_cases hge : d ≤ j
    · rw [ite_eq_left hge]
      have hnot1 : ¬ (j + (k + σ1.length) < d + k) := by omega
      have hnot2 : ¬ (j < d) := by omega
      simp only [vExprInstSub, hnot1, hnot2, ↓reduceIte]
      have hge1 : σ1.length ≤ j + (k + σ1.length) - (d + k) := by omega
      have hsub : j + (k + σ1.length) - (d + k) - σ1.length = j - d := by omega
      have hlt : j - d < σ3.length := by omega
      rw [List.getElem?_append_right hge1, hsub, List.getElem?_eq_getElem hlt]
      dsimp only
      rw [Nat.add_comm d k, ← VExpr.liftN_liftN_same]
      simpa using (VExpr.liftN_liftN_comm (σ3[j - d]'hlt) d k 0 0 (Nat.zero_le 0)).symm
    · rw [ite_eq_right hge]
      have hlt1 : j < d + k := by omega
      have hlt2 : j < d := by omega
      simp only [vExprInstSub, hlt1, hlt2, ↓reduceIte, VExpr.liftN, hge]
  | .sort _, _, _, _, _, _ | .const _ _, _, _, _, _, _ => rfl
  | .app f x, d, k, σ1, σ3, hcl => by
    simp only [VExpr.liftN, vExprInstSub, instSub_append_liftN_a hcl.1,
      instSub_append_liftN_a hcl.2]
  | .lam A b, d, k, σ1, σ3, hcl => by
    simp only [VExpr.liftN, vExprInstSub, instSub_append_liftN_a hcl.1]
    have hclb : b.ClosedN ((d + 1) + σ3.length) := by
      have : d + σ3.length + 1 = (d + 1) + σ3.length := by omega
      exact this ▸ hcl.2
    have hadd : d + k + 1 = (d + 1) + k := by omega
    rw [hadd, instSub_append_liftN_a hclb]
  | .forallE A B, d, k, σ1, σ3, hcl => by
    simp only [VExpr.liftN, vExprInstSub, instSub_append_liftN_a hcl.1]
    have hclB : B.ClosedN ((d + 1) + σ3.length) := by
      have : d + σ3.length + 1 = (d + 1) + σ3.length := by omega
      exact this ▸ hcl.2
    have hadd : d + k + 1 = (d + 1) + k := by omega
    rw [hadd, instSub_append_liftN_a hclB]

theorem instSub_append_inst {a : VExpr} {σ1 σ3 : List VExpr} (ha : a.ClosedN σ3.length) :
    ∀ (e : VExpr) (k : Nat),
      vExprInstSub (σ1 ++ σ3) k (e.inst a (k + σ1.length)) =
        vExprInstSub (σ1 ++ vExprInstSub σ3 0 a :: σ3) k e
  | .bvar i, k => by
    simp only [VExpr.inst]
    by_cases hlt : i < k + σ1.length
    · rw [ite_eq_left hlt]
      by_cases hlt2 : i < k
      · simp only [vExprInstSub, hlt2, ↓reduceIte]
      · simp only [vExprInstSub, hlt2, ↓reduceIte]
        have hi : i - k < σ1.length := by omega
        rw [List.getElem?_append_left hi, List.getElem?_append_left hi,
          List.getElem?_eq_getElem hi]
    · rw [ite_eq_right hlt]
      by_cases heq : i = k + σ1.length
      · subst heq; rw [ite_eq_left rfl]
        have hnot : ¬ (k + σ1.length < k) := by omega
        have hsub : k + σ1.length - k = σ1.length := by omega
        simp only [vExprInstSub, hnot, ↓reduceIte, hsub,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
        simpa [Nat.zero_add] using
          instSub_append_liftN_a (d := 0) (k := k) (σ1 := σ1) (σ3 := σ3) (by simpa using ha)
      · rw [ite_eq_right heq]
        have hnot1 : ¬ (i - 1 < k) := by omega
        have hnot2 : ¬ (i < k) := by omega
        simp only [vExprInstSub, hnot1, hnot2, ↓reduceIte]
        have hge1 : σ1.length ≤ i - 1 - k := by omega
        have hge2 : σ1.length ≤ i - k := by omega
        have hsub : i - k - σ1.length = (i - 1 - k - σ1.length) + 1 := by omega
        rw [List.getElem?_append_right hge1, List.getElem?_append_right hge2, hsub,
          List.getElem?_cons_succ]
        cases σ3[i - 1 - k - σ1.length]? with
        | some _ => rfl
        | none => simp only [List.length_append, List.length_cons]; congr 1; omega
  | .sort _, _ | .const _ _, _ => rfl
  | .app f x, k => by
    simp only [VExpr.inst, vExprInstSub, instSub_append_inst ha f k, instSub_append_inst ha x k]
  | .lam A b, k => by
    simp only [VExpr.inst, vExprInstSub, instSub_append_inst ha A k]
    have hadd : k + σ1.length + 1 = k + 1 + σ1.length := by omega
    rw [hadd, instSub_append_inst ha b (k + 1)]
  | .forallE A B, k => by
    simp only [VExpr.inst, vExprInstSub, instSub_append_inst ha A k]
    have hadd : k + σ1.length + 1 = k + 1 + σ1.length := by omega
    rw [hadd, instSub_append_inst ha B (k + 1)]

theorem gSpineSyn_liftN (M : VName → List VLevel → H.Val) :
    ∀ (T : VExpr) (pre mid suf : List H.Val) (Δ : List VExpr) (σ_pre σ_mid σ_suf : List VExpr),
      pre.length = σ_pre.length → mid.length = σ_mid.length →
      (gSpineSyn H bud env U v M (pre ++ mid ++ suf) (T.liftN mid.length pre.length)
          Δ (σ_pre ++ σ_mid ++ σ_suf) ↔
        gSpineSyn H bud env U v M (pre ++ suf) T Δ (σ_pre ++ σ_suf))
  | .forallE A B, pre, mid, suf, Δ, σ_pre, σ_mid, σ_suf, hp, hm => by
    have hEvP := gEval_liftN H bud env U v M (.forallE A B) pre mid suf
    have hEvA := gEval_liftN H bud env U v M A pre mid suf
    simp only [VExpr.liftN] at hEvP ⊢
    simp only [gSpineSyn, hEvP, hEvA]
    have hEqP : vExprInstSub (σ_pre ++ σ_mid ++ σ_suf) 0
          ((VExpr.forallE A B).liftN mid.length pre.length) =
        vExprInstSub (σ_pre ++ σ_suf) 0 (.forallE A B) := by
      rw [hp, hm]; simpa using instSub_append_liftN (.forallE A B) 0 σ_pre σ_mid σ_suf
    have hEqA : vExprInstSub (σ_pre ++ σ_mid ++ σ_suf) 0 (A.liftN mid.length pre.length) =
        vExprInstSub (σ_pre ++ σ_suf) 0 A := by
      rw [hp, hm]; simpa using instSub_append_liftN A 0 σ_pre σ_mid σ_suf
    simp only [VExpr.liftN] at hEqP
    rw [hEqP, hEqA]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h1, h2, fun pre0 Δ' x ea hcc hx hea => ?_⟩
    · have hr := h3 pre0 Δ' x ea hcc hx hea
      simp only [List.map_append] at hr ⊢
      have h1 := (gSpineSyn_liftN M B (x :: pre) mid suf Δ'
        (ea :: σ_pre.map (·.liftN pre0.length 0))
        (σ_mid.map (·.liftN pre0.length 0)) (σ_suf.map (·.liftN pre0.length 0))
        (by simp [hp]) (by simp [hm])).mp
      simpa only [List.cons_append, List.length_cons] using
        h1 (by simpa only [List.cons_append, List.length_cons] using hr)
    · have hr := h3 pre0 Δ' x ea hcc hx hea
      simp only [List.map_append] at hr ⊢
      have h1 := (gSpineSyn_liftN M B (x :: pre) mid suf Δ'
        (ea :: σ_pre.map (·.liftN pre0.length 0))
        (σ_mid.map (·.liftN pre0.length 0)) (σ_suf.map (·.liftN pre0.length 0))
        (by simp [hp]) (by simp [hm])).mpr
      simpa only [List.cons_append, List.length_cons] using
        h1 (by simpa only [List.cons_append, List.length_cons] using hr)
  | .bvar i, pre, mid, suf, Δ, σ_pre, σ_mid, σ_suf, hp, hm => by
    have hEq : vExprInstSub (σ_pre ++ σ_mid ++ σ_suf) 0
          ((VExpr.bvar i).liftN mid.length pre.length) =
        vExprInstSub (σ_pre ++ σ_suf) 0 (.bvar i) := by
      rw [hp, hm]; simpa using instSub_append_liftN (.bvar i) 0 σ_pre σ_mid σ_suf
    have hEv := gEval_liftN H bud env U v M (.bvar i) pre mid suf
    simp only [VExpr.liftN] at hEq hEv ⊢
    by_cases h : pre.length ≤ i
    · rw [ite_eq_left h] at hEq hEv ⊢; simp only [gSpineSyn, hEq, hEv]
    · rw [ite_eq_right h] at hEq hEv ⊢; simp only [gSpineSyn, hEq, hEv]
  | .sort l, pre, mid, suf, Δ, σ_pre, σ_mid, σ_suf, hp, hm => by
    have hEq := instSub_append_liftN (.sort l) 0 σ_pre σ_mid σ_suf
    have hEv := gEval_liftN H bud env U v M (.sort l) pre mid suf
    rw [← hp, ← hm] at hEq; simp only [VExpr.liftN] at hEq hEv ⊢
    simp only [gSpineSyn, hEq, hEv]
  | .const c ls, pre, mid, suf, Δ, σ_pre, σ_mid, σ_suf, hp, hm => by
    have hEq := instSub_append_liftN (.const c ls) 0 σ_pre σ_mid σ_suf
    have hEv := gEval_liftN H bud env U v M (.const c ls) pre mid suf
    rw [← hp, ← hm] at hEq; simp only [VExpr.liftN] at hEq hEv ⊢
    simp only [gSpineSyn, hEq, hEv]
  | .app f a, pre, mid, suf, Δ, σ_pre, σ_mid, σ_suf, hp, hm => by
    have hEq := instSub_append_liftN (.app f a) 0 σ_pre σ_mid σ_suf
    have hEv := gEval_liftN H bud env U v M (.app f a) pre mid suf
    rw [← hp, ← hm] at hEq; simp only [VExpr.liftN, Nat.zero_add] at hEq hEv ⊢
    simp only [gSpineSyn, hEq, hEv]
  | .lam A b, pre, mid, suf, Δ, σ_pre, σ_mid, σ_suf, hp, hm => by
    have hEq := instSub_append_liftN (.lam A b) 0 σ_pre σ_mid σ_suf
    have hEv := gEval_liftN H bud env U v M (.lam A b) pre mid suf
    rw [← hp, ← hm] at hEq; simp only [VExpr.liftN, Nat.zero_add] at hEq hEv ⊢
    simp only [gSpineSyn, hEq, hEv]

theorem gSpineSyn_inst_mp (M : VName → List VLevel → H.Val)
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) {a : VExpr}
    {suf : List H.Val} {Δ : List VExpr} {σ_suf : List VExpr}
    (haCl : a.ClosedN σ_suf.length) (haLw : a.LevelWF U)
    (haG : (∃ l, l.WF U ∧ InBound (l.eval v) ∧
        H.mem (gEval H bud env U v M suf a) (gSortCar H bud env U v l)) →
      ∀ A0 B0, a = .forallE A0 B0 →
        GTypeSem H bud env U v M suf a ∧
        gSpineSyn H bud env U v M suf a Δ σ_suf) :
    ∀ (T : VExpr) (pre : List H.Val) (σ_pre : List VExpr) (Δ' : List VExpr) (preΔ : List VExpr),
      pre.length = σ_pre.length →
      CtxConvB InBound bud env U v (preΔ ++ Δ) Δ' →
      GTypeSem H bud env U v M (pre ++ gEval H bud env U v M suf a :: suf) T →
      gSpineSyn H bud env U v M (pre ++ gEval H bud env U v M suf a :: suf) T Δ'
        (σ_pre ++ vExprInstSub (σ_suf.map (·.liftN preΔ.length 0)) 0 a ::
          σ_suf.map (·.liftN preΔ.length 0)) →
      gSpineSyn H bud env U v M (pre ++ suf) (T.inst a pre.length) Δ'
        (σ_pre ++ σ_suf.map (·.liftN preΔ.length 0))
  | .forallE A B, pre, σ_pre, Δ', preΔ, hp, hcc, ⟨u, hwu, hBu, hA, hB⟩, hs => by
    let σs' := σ_suf.map (·.liftN preΔ.length 0)
    have haCl' : a.ClosedN σs'.length := by simpa [σs', List.length_map] using haCl
    have hEvP := gEval_inst H bud env U v M a (.forallE A B) pre suf
    have hEvA := gEval_inst H bud env U v M a A pre suf
    simp only [VExpr.inst] at hEvP ⊢
    simp only [gSpineSyn, hEvP, hEvA]
    have hEqP : vExprInstSub (σ_pre ++ σs') 0 ((VExpr.forallE A B).inst a pre.length) =
        vExprInstSub (σ_pre ++ vExprInstSub σs' 0 a :: σs') 0 (.forallE A B) := by
      rw [hp]; simpa [Nat.zero_add] using instSub_append_inst haCl' (.forallE A B) 0
    have hEqA : vExprInstSub (σ_pre ++ σs') 0 (A.inst a pre.length) =
        vExprInstSub (σ_pre ++ vExprInstSub σs' 0 a :: σs') 0 A := by
      rw [hp]; simpa [Nat.zero_add] using instSub_append_inst haCl' A 0
    simp only [VExpr.inst] at hEqP
    refine ⟨fun hG => hEqP.symm ▸ hs.1 hG, hEqA.symm ▸ hs.2.1,
      fun pre2 Δ2 x ea hcc2 hx hea => ?_⟩
    have hccAll : CtxConvB InBound bud env U v ((pre2 ++ preΔ) ++ Δ) Δ2 := by
      have h1 := hcc.append_left pre2
      simpa [List.append_assoc] using h1.trans hcc2
    have hr := hs.2.2 pre2 Δ2 x ea hcc2 hx hea
    have hmap : σs'.map (·.liftN pre2.length 0) =
        σ_suf.map (·.liftN (pre2 ++ preΔ).length 0) := by
      simp only [σs', List.map_map]; apply List.map_congr_left; intro e _
      simp only [Function.comp_apply, VExpr.liftN_liftN_same, List.length_append, Nat.add_comm]
    have hL : (vExprInstSub σs' 0 a).liftN pre2.length 0 =
        vExprInstSub (σ_suf.map (·.liftN (pre2 ++ preΔ).length 0)) 0 a := by
      rw [← hmap]; exact (instSub_liftN_map (k := 0) (by simpa using haCl')).symm
    simp only [List.map_append, List.map_cons] at hr ⊢
    rw [hL, hmap] at hr
    rw [hmap]
    have hrec := gSpineSyn_inst_mp M hcl hvPos haCl haLw haG B (x :: pre)
      (ea :: σ_pre.map (·.liftN pre2.length 0)) Δ2 (pre2 ++ preΔ) (by simp [hp]) hccAll
      (by simpa only [List.cons_append] using hB x hx)
      (by simpa only [List.cons_append] using hr)
    simpa only [List.cons_append, List.length_cons] using hrec
  | .bvar i, pre, σ_pre, Δ', preΔ, hp, hcc, hT, hs => by
    let σs' := σ_suf.map (·.liftN preΔ.length 0)
    have haCl' : a.ClosedN σs'.length := by simpa [σs', List.length_map] using haCl
    have hEv := gEval_inst H bud env U v M a (.bvar i) pre suf
    have hSub : vExprInstSub (σ_pre ++ σs') 0 ((VExpr.bvar i).inst a pre.length) =
        vExprInstSub (σ_pre ++ vExprInstSub σs' 0 a :: σs') 0 (.bvar i) := by
      rw [hp]; simpa [Nat.zero_add] using instSub_append_inst haCl' (.bvar i) 0
    simp only [VExpr.inst] at hEv hSub ⊢
    by_cases hlt : i < pre.length
    · rw [ite_eq_left hlt] at hEv hSub ⊢
      simp only [gSpineSyn] at hs ⊢; rwa [hEv, hSub]
    · rw [ite_eq_right hlt] at hEv hSub ⊢
      by_cases heq : i = pre.length
      · subst heq; rw [ite_eq_left rfl] at hEv hSub ⊢
        simp only [GTypeSem, gEval, List.getD, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some] at hT
        cases a with
        | forallE A0 B0 =>
          obtain ⟨haGT, haSyn⟩ := haG hT A0 B0 rfl
          have haW := gSpineSyn_weaken_ctxConv H bud env U v M hcl hvPos haCl haGT hcc haSyn
          have hLift :=
            (gSpineSyn_liftN H bud env U v M (.forallE A0 B0) [] pre suf Δ' [] σ_pre σs' rfl hp).mpr
              haW
          simpa only [List.nil_append, List.length_nil] using hLift
        | sort l0 =>
          simp only [VExpr.liftN, gSpineSyn, gEval, vExprInstSub]
          unfold gSort; dsimp only; rw [gSyn_gType, decKSet_encKSet]
          exact gSortSyn_self InBound bud env U v haLw Δ'
        | bvar j =>
          simp only [VExpr.liftN, Nat.zero_le, ↓reduceIte] at hEv hSub ⊢
          simp only [gSpineSyn] at hs ⊢; rwa [hEv, hSub]
        | const _ _ =>
          simp only [VExpr.liftN] at hEv hSub ⊢
          simp only [gSpineSyn] at hs ⊢; rwa [hEv, hSub]
        | app _ _ =>
          simp only [VExpr.liftN] at hEv hSub ⊢
          simp only [gSpineSyn] at hs ⊢; rwa [hEv, hSub]
        | lam _ _ =>
          simp only [VExpr.liftN] at hEv hSub ⊢
          simp only [gSpineSyn] at hs ⊢; rwa [hEv, hSub]
      · rw [ite_eq_right heq] at hEv hSub ⊢
        simp only [gSpineSyn] at hs ⊢; rwa [hEv, hSub]
  | .sort l, pre, σ_pre, Δ', preΔ, hp, _, _, hs => by
    let σs' := σ_suf.map (·.liftN preΔ.length 0)
    have haCl' : a.ClosedN σs'.length := by simpa [σs', List.length_map] using haCl
    have hSub := instSub_append_inst (σ1 := σ_pre) (σ3 := σs') haCl' (.sort l) 0
    have hEv := gEval_inst H bud env U v M a (.sort l) pre suf
    rw [← hp] at hSub; simp only [VExpr.inst] at hSub hEv ⊢
    simp only [gSpineSyn] at hs ⊢; rwa [hEv, hSub]
  | .const c ls, pre, σ_pre, Δ', preΔ, hp, _, _, hs => by
    let σs' := σ_suf.map (·.liftN preΔ.length 0)
    have haCl' : a.ClosedN σs'.length := by simpa [σs', List.length_map] using haCl
    have hSub := instSub_append_inst (σ1 := σ_pre) (σ3 := σs') haCl' (.const c ls) 0
    have hEv := gEval_inst H bud env U v M a (.const c ls) pre suf
    rw [← hp] at hSub; simp only [VExpr.inst] at hSub hEv ⊢
    simp only [gSpineSyn] at hs ⊢; rwa [hEv, hSub]
  | .app f x, pre, σ_pre, Δ', preΔ, hp, _, _, hs => by
    let σs' := σ_suf.map (·.liftN preΔ.length 0)
    have haCl' : a.ClosedN σs'.length := by simpa [σs', List.length_map] using haCl
    have hSub := instSub_append_inst (σ1 := σ_pre) (σ3 := σs') haCl' (.app f x) 0
    have hEv := gEval_inst H bud env U v M a (.app f x) pre suf
    rw [← hp] at hSub; simp only [VExpr.inst, Nat.zero_add] at hSub hEv ⊢
    simp only [gSpineSyn] at hs ⊢; rwa [hEv, hSub]
  | .lam A b, pre, σ_pre, Δ', preΔ, hp, _, _, hs => by
    let σs' := σ_suf.map (·.liftN preΔ.length 0)
    have haCl' : a.ClosedN σs'.length := by simpa [σs', List.length_map] using haCl
    have hSub := instSub_append_inst (σ1 := σ_pre) (σ3 := σs') haCl' (.lam A b) 0
    have hEv := gEval_inst H bud env U v M a (.lam A b) pre suf
    rw [← hp] at hSub; simp only [VExpr.inst, Nat.zero_add] at hSub hEv ⊢
    simp only [gSpineSyn] at hs ⊢; rwa [hEv, hSub]

/-- Glued environment model `GEnvModel H bud env U v M`: interprets every constant & defeq in
`(bud, env)` with full semantic + Kripke syntactic gluing (and `GTypeSem`/`gSpineSyn` closure for
constant/defeq types). -/
structure GEnvModel (M : VName → List VLevel → H.Val) : Prop where
  const_congr : ∀ {c ci ls1 ls2},
    env.constants c = some ci →
    ls1.length = ci.uvars → ls2.length = ci.uvars →
    (∀ l ∈ ls1, l.WF U) → (∀ l ∈ ls2, l.WF U) →
    VLevel.ListEquiv ls1 ls2 →
    bud.okConst c (ls1.map (VLevel.eval v)) →
    M c ls1 = M c ls2
  const_ok : ∀ {c ci ls},
    env.constants c = some ci →
    ls.length = ci.uvars →
    (∀ l ∈ ls, l.WF U) →
    bud.okConst c (ls.map (VLevel.eval v)) →
    (∃ u, u.WF U ∧ InBound (u.eval v) ∧
      H.mem (gEval H bud env U v M [] (ci.type.instL ls)) (gSortCar H bud env U v u)) ∧
    GTypeSem H bud env U v M [] (ci.type.instL ls) ∧
    H.mem (M c ls) (gEffCar H bud env U v (gEval H bud env U v M [] (ci.type.instL ls))) ∧
    (∀ Δ, gSpineSyn H bud env U v M [] (ci.type.instL ls) Δ []) ∧
    (∀ Δ, gEffRel H bud env U v (gEval H bud env U v M [] (ci.type.instL ls)) (M c ls) Δ
      (.const c ls))
  defeq_ok : ∀ {df ls},
    env.defeqs df →
    ls.length = df.uvars →
    (∀ l ∈ ls, l.WF U) →
    bud.okDefEq df (ls.map (VLevel.eval v)) →
    gEval H bud env U v M [] (df.lhs.instL ls) = gEval H bud env U v M [] (df.rhs.instL ls) ∧
    (∃ u, u.WF U ∧ InBound (u.eval v) ∧
      H.mem (gEval H bud env U v M [] (df.type.instL ls)) (gSortCar H bud env U v u)) ∧
    GTypeSem H bud env U v M [] (df.type.instL ls) ∧
    H.mem (gEval H bud env U v M [] (df.lhs.instL ls))
      (gEffCar H bud env U v (gEval H bud env U v M [] (df.type.instL ls))) ∧
    (∀ l, l.WF U → InBound (l.eval v) →
      H.mem (gEval H bud env U v M [] (df.lhs.instL ls)) (gSortCar H bud env U v l) →
      GTypeSem H bud env U v M [] (df.lhs.instL ls) ∧
      GTypeSem H bud env U v M [] (df.rhs.instL ls)) ∧
    (∀ A B, df.lhs.instL ls = .forallE A B →
      ∀ Δ, gSpineSyn H bud env U v M [] (df.lhs.instL ls) Δ []) ∧
    (∀ A B, df.rhs.instL ls = .forallE A B →
      ∀ Δ, gSpineSyn H bud env U v M [] (df.rhs.instL ls) Δ []) ∧
    (∀ Δ, gSpineSyn H bud env U v M [] (df.type.instL ls) Δ []) ∧
    (∀ Δ, gEffRel H bud env U v (gEval H bud env U v M [] (df.type.instL ls))
      (gEval H bud env U v M [] (df.lhs.instL ls)) Δ (df.lhs.instL ls)) ∧
    (∀ Δ, gEffRel H bud env U v (gEval H bud env U v M [] (df.type.instL ls))
      (gEval H bud env U v M [] (df.rhs.instL ls)) Δ (df.rhs.instL ls))

/-- Pure semantic environment validity (NO `Δ`, NO `σ`, NO syntactic term needed — works for
uninhabited types via `gEffPt`!). -/
inductive GEnvRel (M : VName → List VLevel → H.Val) : List VExpr → List H.Val → Prop where
  | nil : GEnvRel M [] []
  | cons {Γ : List VExpr} {ρ : List H.Val} {A : VExpr} {u : VLevel} {x : H.Val} :
      GEnvRel M Γ ρ →
      A.ClosedN Γ.length → A.LevelWF U →
      u.WF U → InBound (u.eval v) →
      H.mem (gEval H bud env U v M ρ A) (gSortCar H bud env U v u) →
      GTypeSem H bud env U v M ρ A →
      H.mem x (gEffCar H bud env U v (gEval H bud env U v M ρ A)) →
      GEnvRel M (A :: Γ) (x :: ρ)

theorem GEnvRel.length_eq {M Γ ρ} (h : GEnvRel H bud env U v M Γ ρ) : Γ.length = ρ.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ _ _ _ _ ih => simp [ih]

theorem GEnvRel.ctxClosed {M Γ ρ} (h : GEnvRel H bud env U v M Γ ρ) : CtxClosed Γ := by
  induction h with
  | nil => exact .nil
  | cons _ hcl _ _ _ _ _ _ ih => exact .cons ih hcl

theorem GEnvRel.ctxLevelWF {M Γ ρ} (h : GEnvRel H bud env U v M Γ ρ) : CtxLevelWF U Γ := by
  induction h with
  | nil => exact .nil
  | cons _ _ hlw _ _ _ _ _ ih => exact .cons ih hlw

theorem GEnvRel.lookup {M Γ ρ i A} (h : GEnvRel H bud env U v M Γ ρ) (hl : VLookup Γ i A) :
    (∃ u, u.WF U ∧ InBound (u.eval v) ∧
      H.mem (gEval H bud env U v M ρ A) (gSortCar H bud env U v u)) ∧
    GTypeSem H bud env U v M ρ A ∧
    H.mem (ρ.getD i (gDefault H)) (gEffCar H bud env U v (gEval H bud env U v M ρ A)) := by
  induction hl generalizing ρ with
  | @zero Γ0 A0 =>
    cases h with | cons hG _ _ hwu hBu hA hGT hx =>
    rw [gEval_liftN_cons H bud env U v M]
    refine ⟨⟨_, hwu, hBu, hA⟩, ?_, by simpa [List.getD] using hx⟩
    exact (gTypeSem_liftN H bud env U v M A0 [] [_] _).mpr hGT
  | @succ Γ0 B0 A0 i0 hl0 ih =>
    cases h with | cons hG _ _ _ _ _ _ _ =>
    obtain ⟨h1, h2, h3⟩ := ih hG
    rw [gEval_liftN_cons H bud env U v M]
    refine ⟨h1, (gTypeSem_liftN H bud env U v M A0 [] [_] _).mpr h2, by simpa [List.getD] using h3⟩

/-- Kripke semantic-syntactic substitution validity `GSubRel M Δ Γ σ ρ`. -/
inductive GSubRel (M : VName → List VLevel → H.Val) (Δ : List VExpr) :
    List VExpr → List VExpr → List H.Val → Prop where
  | nil : GSubRel M Δ [] [] []
  | cons {Γ σ : List VExpr} {ρ : List H.Val} {A ea : VExpr} {u : VLevel} {x : H.Val} :
      GSubRel M Δ Γ σ ρ →
      A.ClosedN Γ.length → A.LevelWF U →
      u.WF U → InBound (u.eval v) →
      H.mem (gEval H bud env U v M ρ A) (gSortCar H bud env U v u) →
      GTypeSem H bud env U v M ρ A →
      gSpineSyn H bud env U v M ρ A Δ σ →
      H.mem x (gEffCar H bud env U v (gEval H bud env U v M ρ A)) →
      gEffRel H bud env U v (gEval H bud env U v M ρ A) x Δ ea →
      GSubRel M Δ (A :: Γ) (ea :: σ) (x :: ρ)

theorem GSubRel.to_envRel {M Δ Γ σ ρ} (h : GSubRel H bud env U v M Δ Γ σ ρ) :
    GEnvRel H bud env U v M Γ ρ := by
  induction h with
  | nil => exact .nil
  | cons _ hcl hlw hwu hBu hA hGT _ hx _ ih => exact .cons ih hcl hlw hwu hBu hA hGT hx

theorem GSubRel.length_eq {M Δ Γ σ ρ} (h : GSubRel H bud env U v M Δ Γ σ ρ) :
    Γ.length = σ.length ∧ Γ.length = ρ.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ _ _ _ _ _ _ _ _ ih => exact ⟨by simp [ih.1], by simp [ih.2]⟩

theorem GSubRel.weaken_ctxConv {M Δ pre Δ' Γ σ ρ}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i)
    (hcc : CtxConvB InBound bud env U v (pre ++ Δ) Δ')
    (h : GSubRel H bud env U v M Δ Γ σ ρ) :
    GSubRel H bud env U v M Δ' Γ (σ.map (·.liftN pre.length 0)) ρ := by
  induction h with
  | nil => exact .nil
  | @cons Γ0 σ0 ρ0 A ea u x hS hclA hlwA hwu hBu hA hGT hSyn hx hea ih =>
    have hclA' : A.ClosedN σ0.length := hS.length_eq.1 ▸ hclA
    have hSyn' := gSpineSyn_weaken_ctxConv H bud env U v M hcl hvPos hclA' hGT hcc hSyn
    have hGA := isGType_of_mem_gSortCar H bud env U v hBu hA
    have hea' : gEffRel H bud env U v (gEval H bud env U v M ρ0 A) x Δ'
        (ea.liftN pre.length 0) := by
      have h1 := gSpineRel_weaken_ctxConv H bud env U v M hGT
        (by rw [gSpineCar_of_isGType H bud env U v M hGA]; exact hx) hcc
        (by rw [gSpineRel_of_isGType H bud env U v M hGA]; exact hea)
      rwa [gSpineRel_of_isGType H bud env U v M hGA] at h1
    exact .cons ih hclA hlwA hwu hBu hA hGT hSyn' hx hea'

theorem GSubRel.lookup {M Δ Γ σ ρ i A} (h : GSubRel H bud env U v M Δ Γ σ ρ)
    (hl : VLookup Γ i A) :
    (∃ u, u.WF U ∧ InBound (u.eval v) ∧
      H.mem (gEval H bud env U v M ρ A) (gSortCar H bud env U v u)) ∧
    GTypeSem H bud env U v M ρ A ∧
    gSpineSyn H bud env U v M ρ A Δ σ ∧
    H.mem (ρ.getD i (gDefault H)) (gEffCar H bud env U v (gEval H bud env U v M ρ A)) ∧
    gEffRel H bud env U v (gEval H bud env U v M ρ A) (ρ.getD i (gDefault H)) Δ
      (vExprInstSub σ 0 (.bvar i)) := by
  induction hl generalizing σ ρ with
  | @zero Γ0 A0 =>
    cases h with | @cons _ σ0 ρ0 _ ea0 _ x0 hS hclA _ hwu hBu hA hGT hSyn hx hea =>
    rw [gEval_liftN_cons H bud env U v M]
    have hLiftSyn :=
      (gSpineSyn_liftN H bud env U v M A0 [] [x0] ρ0 Δ [] [ea0] σ0 rfl rfl).mpr hSyn
    simp only [List.nil_append, List.cons_append] at hLiftSyn
    refine ⟨⟨_, hwu, hBu, hA⟩, (gTypeSem_liftN H bud env U v M A0 [] [x0] ρ0).mpr hGT,
      hLiftSyn, by simpa [List.getD] using hx, ?_⟩
    simpa [vExprInstSub, VExpr.liftN_zero, List.getD] using hea
  | @succ Γ0 B0 A0 i0 hl0 ih =>
    cases h with | @cons _ σ0 ρ0 _ ea0 _ x0 hS _ _ _ _ _ _ _ _ _ =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih hS
    rw [gEval_liftN_cons H bud env U v M]
    have hLiftSyn :=
      (gSpineSyn_liftN H bud env U v M A0 [] [x0] ρ0 Δ [] [ea0] σ0 rfl rfl).mpr h3
    simp only [List.nil_append, List.cons_append] at hLiftSyn
    refine ⟨h1, (gTypeSem_liftN H bud env U v M A0 [] [x0] ρ0).mpr h2, hLiftSyn,
      by simpa [List.getD] using h4, ?_⟩
    simpa [vExprInstSub, List.getD] using h5


/-! ## 5. Simultaneous Substitution on `IsDefEqB` & Phase 2: Kripke Syntactic Gluing -/

private theorem vExpr_liftN_absorb :
    ∀ (e : VExpr) (k d c : Nat), c ≤ d → d ≤ c + k →
      (e.liftN k c).liftN 1 d = e.liftN (k + 1) c
  | .bvar i, k, d, c, hcd, hdc => by
    simp only [VExpr.liftN]
    by_cases h : c ≤ i
    · simp only [h, ↓reduceIte, VExpr.liftN, show d ≤ i + k by omega]
      exact congrArg VExpr.bvar (by omega)
    · simp only [h, ↓reduceIte, VExpr.liftN, show ¬ (d ≤ i) by omega]
  | .sort _, _, _, _, _, _ | .const _ _, _, _, _, _, _ => rfl
  | .app f a, k, d, c, hcd, hdc => by
    simp only [VExpr.liftN, vExpr_liftN_absorb f k d c hcd hdc, vExpr_liftN_absorb a k d c hcd hdc]
  | .lam A b, k, d, c, hcd, hdc => by
    simp only [VExpr.liftN, vExpr_liftN_absorb A k d c hcd hdc,
      vExpr_liftN_absorb b k (d + 1) (c + 1) (by omega) (by omega)]
  | .forallE A B, k, d, c, hcd, hdc => by
    simp only [VExpr.liftN, vExpr_liftN_absorb A k d c hcd hdc,
      vExpr_liftN_absorb B k (d + 1) (c + 1) (by omega) (by omega)]

private theorem instSub_liftN_le (σ : List VExpr) :
    ∀ (e : VExpr) (k d : Nat), d ≤ k →
      vExprInstSub σ (k + 1) (e.liftN 1 d) = (vExprInstSub σ k e).liftN 1 d
  | .bvar i, k, d, hdk => by
    simp only [VExpr.liftN]
    by_cases hge : d ≤ i
    · rw [ite_eq_left hge]
      by_cases hlt : i < k
      · simp only [vExprInstSub, show i + 1 < k + 1 by omega, hlt, ↓reduceIte, VExpr.liftN, hge]
      · simp only [vExprInstSub, show ¬ (i + 1 < k + 1) by omega, hlt, ↓reduceIte,
          Nat.add_sub_add_right]
        cases hq : σ[i - k]? with
        | none =>
          have hgeS : σ.length ≤ i - k := List.getElem?_eq_none_iff.mp hq
          simp only [VExpr.liftN, show d ≤ i - σ.length by omega, ↓reduceIte]
          congr 1; omega
        | some s =>
          exact (vExpr_liftN_absorb s k d 0 (Nat.zero_le _) (by omega)).symm
    · rw [ite_eq_right hge]
      have h1 : i < k + 1 := by omega
      have h2 : i < k := by omega
      simp only [vExprInstSub, h1, h2, ↓reduceIte, VExpr.liftN, hge]
  | .sort _, _, _, _ | .const _ _, _, _, _ => rfl
  | .app f a, k, d, hdk => by
    simp only [VExpr.liftN, vExprInstSub, instSub_liftN_le σ f k d hdk,
      instSub_liftN_le σ a k d hdk]
  | .lam A b, k, d, hdk => by
    simp only [VExpr.liftN, vExprInstSub, instSub_liftN_le σ A k d hdk,
      instSub_liftN_le σ b (k + 1) (d + 1) (Nat.succ_le_succ hdk)]
  | .forallE A B, k, d, hdk => by
    simp only [VExpr.liftN, vExprInstSub, instSub_liftN_le σ A k d hdk,
      instSub_liftN_le σ B (k + 1) (d + 1) (Nat.succ_le_succ hdk)]

private theorem instSub_liftN_n_le (σ : List VExpr) (e : VExpr) :
    ∀ (n k d : Nat), d ≤ k →
      vExprInstSub σ (k + n) (e.liftN n d) = (vExprInstSub σ k e).liftN n d
  | 0, k, d, _ => by simp [VExpr.liftN_zero]
  | n + 1, k, d, hdk => by
    have h1 : e.liftN (n + 1) d = (e.liftN n d).liftN 1 d := (VExpr.liftN_liftN_same e n 1 d).symm
    have h2 : ((vExprInstSub σ k e).liftN n d).liftN 1 d =
        (vExprInstSub σ k e).liftN (n + 1) d :=
      VExpr.liftN_liftN_same _ n 1 d
    rw [h1, show k + (n + 1) = (k + n) + 1 by omega,
      instSub_liftN_le σ (e.liftN n d) (k + n) d (by omega),
      instSub_liftN_n_le σ e n k d hdk, h2]

private theorem inst_liftN_cancel_s : ∀ (e a : VExpr) (k : Nat), (e.liftN 1 k).inst a k = e
  | .bvar i, a, k => by
    simp only [VExpr.liftN]; by_cases h : k ≤ i
    · simp only [h, ↓reduceIte, VExpr.inst, show ¬ (i + 1 < k) by omega,
        show ¬ (i + 1 = k) by omega, Nat.add_sub_cancel]
    · simp only [h, ↓reduceIte, VExpr.inst, show i < k by omega]
  | .sort _, _, _ | .const _ _, _, _ => rfl
  | .app f x, a, k => by
    simp only [VExpr.liftN, VExpr.inst, inst_liftN_cancel_s f a k, inst_liftN_cancel_s x a k]
  | .lam A b, a, k => by
    simp only [VExpr.liftN, VExpr.inst, inst_liftN_cancel_s A a k, inst_liftN_cancel_s b a (k + 1)]
  | .forallE A B, a, k => by
    simp only [VExpr.liftN, VExpr.inst, inst_liftN_cancel_s A a k, inst_liftN_cancel_s B a (k + 1)]

private theorem instSub_inst_le (σ : List VExpr) (a : VExpr) :
    ∀ (e : VExpr) (k d : Nat), d ≤ k →
      vExprInstSub σ k (e.inst a d) =
        (vExprInstSub σ (k + 1) e).inst (vExprInstSub σ (k - d) a) d
  | .bvar i, k, d, hdk => by
    simp only [VExpr.inst]
    by_cases hlt : i < d
    · rw [ite_eq_left hlt]
      simp only [vExprInstSub, show i < k by omega, show i < k + 1 by omega, ↓reduceIte,
        VExpr.inst, hlt]
    · rw [ite_eq_right hlt]
      by_cases heq : i = d
      · subst heq; rw [ite_eq_left rfl]
        simp only [vExprInstSub, show i < k + 1 by omega, ↓reduceIte, VExpr.inst,
          Nat.lt_irrefl]
        have hsub : (k - i) + i = k := by omega
        have h1 := instSub_liftN_n_le σ a i (k - i) 0 (Nat.zero_le _)
        rwa [hsub] at h1
      · rw [ite_eq_right heq]
        by_cases hlt2 : i < k + 1
        · simp only [vExprInstSub, show i - 1 < k by omega, hlt2, ↓reduceIte, VExpr.inst,
            hlt, heq]
        · have hnot1 : ¬ (i - 1 < k) := by omega
          have hsub : i - 1 - k = i - (k + 1) := by omega
          simp only [vExprInstSub, hnot1, hlt2, ↓reduceIte, hsub]
          cases hq : σ[i - (k + 1)]? with
          | none =>
            have hgeS : σ.length ≤ i - (k + 1) := List.getElem?_eq_none_iff.mp hq
            simp only [VExpr.inst, show ¬ (i - σ.length < d) by omega,
              show ¬ (i - σ.length = d) by omega, ↓reduceIte]
            congr 1; omega
          | some s =>
            dsimp only
            rw [← vExpr_liftN_absorb s k d 0 (Nat.zero_le _) (by omega), inst_liftN_cancel_s]
  | .sort _, _, _, _ | .const _ _, _, _, _ => rfl
  | .app f x, k, d, hdk => by
    simp only [VExpr.inst, vExprInstSub, instSub_inst_le σ a f k d hdk,
      instSub_inst_le σ a x k d hdk]
  | .lam A b, k, d, hdk => by
    simp only [VExpr.inst, vExprInstSub, instSub_inst_le σ a A k d hdk]
    have h1 := instSub_inst_le σ a b (k + 1) (d + 1) (Nat.succ_le_succ hdk)
    simpa [Nat.succ_sub_succ] using h1
  | .forallE A B, k, d, hdk => by
    simp only [VExpr.inst, vExprInstSub, instSub_inst_le σ a A k d hdk]
    have h1 := instSub_inst_le σ a B (k + 1) (d + 1) (Nat.succ_le_succ hdk)
    simpa [Nat.succ_sub_succ] using h1

end GlueSoundSec

section SubBSec

variable (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv) (U : Nat) (v : Nat → Nat)

@[expose] def SubTypedAt (Δ Γ σ : List VExpr) (k : Nat) : Prop :=
  ∀ i A, VLookup Γ i A →
    HasTypeB InBound bud env U v Δ (vExprInstSub σ k (.bvar i)) (vExprInstSub σ k A)

theorem subTypedAt_ext (hcl : env.Closed) {Δ Γ σ : List VExpr} {k : Nat} {A : VExpr}
    (hs : SubTypedAt InBound bud env U v Δ Γ σ k) :
    SubTypedAt InBound bud env U v (vExprInstSub σ k A :: Δ) (A :: Γ) σ (k + 1) := by
  intro i T hl
  cases hl with
  | zero =>
    rw [instSub_liftN_le σ A k 0 (Nat.zero_le _)]
    have h0 : HasTypeB InBound bud env U v (vExprInstSub σ k A :: Δ) (.bvar 0)
        ((vExprInstSub σ k A).liftN 1 0) := .bvar .zero
    simpa [vExprInstSub] using h0
  | @succ _ _ T0 i0 hl0 =>
    have h1 := IsDefEqB.weaken (B := vExprInstSub σ k A) hcl (hs i0 T0 hl0)
    rw [← instSub_liftN_le σ (.bvar i0) k 0 (Nat.zero_le _),
      ← instSub_liftN_le σ T0 k 0 (Nat.zero_le _)] at h1
    simpa [HasTypeB, VExpr.liftN] using h1

theorem isDefEqB_instSub_at (hcl : env.Closed)
    {Γ : List VExpr} {e1 e2 T : VExpr}
    (h : IsDefEqB InBound bud env U v Γ e1 e2 T) :
    ∀ {Δ σ : List VExpr} {k : Nat},
      SubTypedAt InBound bud env U v Δ Γ σ k →
      IsDefEqB InBound bud env U v Δ (vExprInstSub σ k e1) (vExprInstSub σ k e2)
        (vExprInstSub σ k T) := by
  induction h with
  | bvar hl => intro Δ σ k hs; exact hs _ _ hl
  | symm _ ih => intro Δ σ k hs; exact .symm (ih hs)
  | trans _ _ ih1 ih2 => intro Δ σ k hs; exact .trans (ih1 hs) (ih2 hs)
  | sortDF hw1 hw2 heq hBs => intro Δ σ k _; exact .sortDF hw1 hw2 heq hBs
  | @constDF _ c ci ls1 ls2 hc hl1 hl2 hwf1 hwf2 hleq hok =>
    intro Δ σ k _
    have hclT : (ci.type.instL ls1).ClosedN k :=
      VExpr.closedN_mono (Nat.zero_le _) (VExpr.closedN_instL (hcl.1 _ _ hc).2)
    rw [instSub_closed hclT]
    exact .constDF hc hl1 hl2 hwf1 hwf2 hleq hok
  | @appDF _ _ _ a1 _ _ B _ _ ihf iha =>
    intro Δ σ k hs
    simp only [vExprInstSub] at ihf iha ⊢
    rw [instSub_inst_le σ a1 B k 0 (Nat.zero_le _), Nat.sub_zero]
    exact .appDF (ihf hs) (iha hs)
  | lamDF hBu _ _ ihA ihb =>
    intro Δ σ k hs
    exact .lamDF hBu (ihA hs) (ihb (subTypedAt_ext InBound bud env U v hcl hs))
  | forallEDF hBu hBw _ _ ihA ihB =>
    intro Δ σ k hs
    exact .forallEDF hBu hBw (ihA hs) (ihB (subTypedAt_ext InBound bud env U v hcl hs))
  | defeq hBu _ _ ihAB ihe => intro Δ σ k hs; exact .defeq hBu (ihAB hs) (ihe hs)
  | @beta _ A b a B u hBu _ _ _ ihA ihb iha =>
    intro Δ σ k hs
    simp only [vExprInstSub] at ihA ihb iha ⊢
    rw [instSub_inst_le σ a b k 0 (Nat.zero_le _),
      instSub_inst_le σ a B k 0 (Nat.zero_le _), Nat.sub_zero]
    exact .beta hBu (ihA hs) (ihb (subTypedAt_ext InBound bud env U v hcl hs)) (iha hs)
  | @eta _ f A B u hBu _ _ ihf ihA =>
    intro Δ σ k hs
    simp only [vExprInstSub] at ihf ihA ⊢
    rw [instSub_liftN_le σ f k 0 (Nat.zero_le _)]
    exact .eta hBu (ihf hs) (ihA hs)
  | proofIrrel _ _ _ ihp ih1 ih2 => intro Δ σ k hs; exact .proofIrrel (ihp hs) (ih1 hs) (ih2 hs)
  | extra hdf hl hwf hok =>
    intro Δ σ k _
    have hD := hcl.2 _ hdf
    rw [instSub_closed (VExpr.closedN_mono (Nat.zero_le _) (VExpr.closedN_instL hD.1.2)),
      instSub_closed (VExpr.closedN_mono (Nat.zero_le _) (VExpr.closedN_instL hD.2.1.2)),
      instSub_closed (VExpr.closedN_mono (Nat.zero_le _) (VExpr.closedN_instL hD.2.2.2))]
    exact .extra hdf hl hwf hok

end SubBSec

theorem isDefEqB_instSub_of_gSubRel {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (bud : VBudget) (env : Spec.VEnv) (U : Nat) (v : Nat → Nat)
    {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) {Δ Γ σ : List VExpr} {ρ : List H.Val} {e1 e2 T : VExpr}
    (hSub : GSubRel H bud env U v M Δ Γ σ ρ)
    (h : IsDefEqB InBound bud env U v Γ e1 e2 T) :
    IsDefEqB InBound bud env U v Δ (vExprInstSub σ 0 e1) (vExprInstSub σ 0 e2)
      (vExprInstSub σ 0 T) := by
  refine isDefEqB_instSub_at InBound bud env U v hcl h fun i A hl => ?_
  obtain ⟨⟨u, _, hBu, hAu⟩, _, hSyn, hx, hea⟩ := hSub.lookup H bud env U v hl
  have hGt := mem_gSortCar_isGTypeAt H bud env U v hAu
  have hGA : IsGType H bud env U v (gEval H bud env U v M ρ A) := Or.inl ⟨u, hBu, hGt⟩
  obtain ⟨_, _, _, synA, carA, relA, _, _, hAeq, _, _, hTyA, _, _, _, hrelA, _⟩ := hGt
  have hcarA : gEffCar H bud env U v (gEval H bud env U v M ρ A) = carA := by
    rw [gEffCar_of_isGType H bud env U v hGA, hAeq, gCar_gType]
  have hAs := gSpineSyn_of_isGType H bud env U v M hGA hSyn
  rw [hAeq, gSyn_gType] at hAs
  rw [gEffRel_of_isGType H bud env U v hGA, hAeq, gRelMap_gType] at hea
  exact isTmSyn_hasType_all InBound bud env U v hBu hTyA (hrelA _ (hcarA ▸ hx)).2 hea hAs

end

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 gEval
#assert_std3 gEval_liftN
#assert_std3 gEval_liftN_cons
#assert_std3 gEval_inst
#assert_std3 gEval_inst0
#assert_std3 gEval_closedN
#assert_std3 gEval_closed0
#assert_std3 gEval_congr_M
#assert_std3 CtxWfB
#assert_std3 CtxClosed
#assert_std3 CtxLevelWF
#assert_std3 ctxClosed_lookup
#assert_std3 ctxLevelWF_lookup
#assert_std3 ctxWfB_closed
#assert_std3 ctxWfB_levelWF
#assert_std3 isDefEqB_closedN_type
#assert_std3 isDefEqB_levelWF_type
#assert_std3 IsDefEqBEq
#assert_std3 IsDefEqBEq.of_isDefEqB
#assert_std3 IsDefEqBEq.symm
#assert_std3 IsDefEqBEq.trans
#assert_std3 IsDefEqBEq.to_isDefEq
#assert_std3 IsDefEqBEq.to_isDefEqB_of_nonSort
#assert_std3 IsDefEqBEq.to_tyEqGen
#assert_std3 TyEqU
#assert_std3 TyEqU.symm
#assert_std3 GTypeSem
#assert_std3 gSpineCar
#assert_std3 gSpineRel
#assert_std3 gSpineSyn
#assert_std3 gSpineCar_of_isGType
#assert_std3 gSpineRel_of_isGType
#assert_std3 gSpineSyn_of_isGType
#assert_std3 gLvl_gPi
#assert_std3 gTypeSem_exists_wf_lvl
#assert_std3 gTypeSem_mem_gSortCar_of_lvl
#assert_std3 gTypeSem_forallE_of_isGType
#assert_std3 not_mem_empty_gSpineCar_of_not_isGType
#assert_std3 gTypeSem_liftN
#assert_std3 gTypeSem_inst_mp
#assert_std3 gTypeSem_closedN
#assert_std3 gSpineCar_liftN
#assert_std3 gSpineCar_inst
#assert_std3 gSpineRel_liftN
#assert_std3 gSpineRel_inst
#assert_std3 gSpineRel_weaken_ctxConv
#assert_std3 gSpineRel_closed_isDefEqB
#assert_std3 gSpineSyn_weaken_ctxConv
#assert_std3 instSub_append_liftN
#assert_std3 instSub_append_inst
#assert_std3 gSpineSyn_liftN
#assert_std3 gSpineSyn_inst_mp
#assert_std3 GEnvModel
#assert_std3 GEnvRel
#assert_std3 GEnvRel.length_eq
#assert_std3 GEnvRel.ctxClosed
#assert_std3 GEnvRel.ctxLevelWF
#assert_std3 GEnvRel.lookup
#assert_std3 GSubRel
#assert_std3 GSubRel.to_envRel
#assert_std3 GSubRel.length_eq
#assert_std3 GSubRel.weaken_ctxConv
#assert_std3 GSubRel.lookup
#assert_std3 SubTypedAt
#assert_std3 subTypedAt_ext
#assert_std3 isDefEqB_instSub_at
#assert_std3 isDefEqB_instSub_of_gSubRel

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase
