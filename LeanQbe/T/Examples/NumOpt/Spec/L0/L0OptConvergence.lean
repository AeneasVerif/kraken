/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0MpTreeBound
public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0KktObbt
public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0DepthPsd
public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0RscAndCoercive
import LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanGrind
import Init.Grind
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Spec.L0OptConvergence`: Quantitative Convergence & Strict-Improvement Theory

Pure Tier-0 (`Init`-only, `0` Mathlib, `<= std3`, over `ℚ^p` and EVERY `[ArchimedeanField R]`)
quantitative convergence, strict-improvement, and finite Branch-and-Bound termination theory for
Stage-2 `ℓ₀` optimizations:

1. **Must-Pick Group-Split (`SOS1` Half-Splitting) BnB Tree Potential & Finite Termination:**
   - Re-exported publicly via `L0MpTreeBound` (`MpNode`, `mpNodePotential`, `mpStackPotential`,
     `MpBnbStep`, `mp_bnb_terminates_within_bound`, `mp_bnb_root_terminates_within_bound`).
2. **Signed-Residual KKT `OBBT` Quantitative Tightening (`ℚ` & `[ArchimedeanField R]`):**
   - Multi-round monotonicity of upper bounds and coordinate conjugates (`kkt_obbt_iter_monotone`,
     `unified_kkt_obbt_iter_monotone`).
   - Strict improvement over positive-clamped residuals (`kkt_obbt_strict_beats_pos_clamp` & `_R`),
     propagating to strictly tighter pure-BSS coordinate conjugates via
     `l0_obbt_strict_conj_tightening`.
   - Explicit Cauchy-Schwarz defect sufficient condition where `signedKktWitness xj yhHi τ`
     strictly beats the baseline column witness `u = X_j` (`kkt_obbt_strict_beats_col_witness` &
     `_R`), plus a concrete Pythagorean rational witness
     (`kkt_obbt_strict_beats_col_witness_concrete`) certifying non-vacuity.
3. **Depth-Triggered Subspace PSD Curvature Lifting (`ℚ` & `[ArchimedeanField R]`):**
   - Strict `ρ`-antitonicity of `halfConjHi` (`halfConjHi_strict_anti_mono_rho`) and
     `coordConjHiWithRho` (`coordConjHiWithRho_strict_anti_mono_rho_nonneg`).
   - Strict dual-bound improvement at the same dual vector under certified curvature lifting
     (`depth_psd_strict_dual_improvement` & `_R`).
   - Certified subspace PSD split implies subspace Restricted Strong Convexity
     (`depth_psd_implies_subspace_rsc` & `_R`) and bridges directly to `L0RscAndCoercive` to
     certify strong convexity, quadratic growth, cyclic-CD contraction, and geometric
     `O(log(1 / ε))` leaf dual-gap closure on every descendant leaf of a `ρ = 0` pure best-subset
     subproblem (`depth_psd_zero_rho_leaf_geom_convergence`).
-/

set_option autoImplicit false

universe u

namespace LeanQbe.T.Examples.NumOpt.Spec

open ArchimedeanField
open scoped ArchimedeanGrind

/-! ## 0. Private Helpers -/

private theorem finSumR_lt_of_le_of_lt {R : Type u} [ArchimedeanField R] {n : Nat}
    {f g : Fin n → R} (hle : ∀ i, f i ≤ g i) {i₀ : Fin n} (hlt : f i₀ < g i₀) :
    finSumR f < finSumR g := by
  have hdiff : finSumR (fun i => g i - f i) = finSumR g - finSumR f := finSumR_sub g f
  have hge := finSumR_le_of_nonneg_single (f := fun i => g i - f i)
    (fun i => by have := hle i; grind) i₀
  have hpos : (0 : R) < g i₀ - f i₀ := by grind
  grind

private theorem finSum_lt_of_le_of_lt {n : Nat} {f g : Fin n → Rat}
    (hle : ∀ i, f i ≤ g i) {i₀ : Fin n} (hlt : f i₀ < g i₀) :
    finSum f < finSum g :=
  finSumR_lt_of_le_of_lt (R := Rat) hle hlt

private theorem finSum_add_split {n p : Nat} (f : Fin (n + p) → Rat) :
    finSum f =
      finSum (fun i : Fin n => f ⟨i.val, by omega⟩) +
      finSum (fun k : Fin p => f ⟨n + k.val, by omega⟩) := by
  let f1 : Fin (n + p) → Rat := fun t => if t.val < n then f t else 0
  let f2 : Fin (n + p) → Rat := fun t => if t.val < n then 0 else f t
  have hf : finSum f = finSum f1 + finSum f2 := by
    rw [← finSum_add]
    exact finSum_congr fun t => by dsimp only [f1, f2]; split <;> grind
  have h1 : finSum f1 = finSum (fun i : Fin n => f ⟨i.val, by omega⟩) := by
    rw [finSum_eq_subSum_of_supp (cols := fun i : Fin n => ⟨i.val, by omega⟩)
      (fun a b h => Fin.ext (by have := congrArg Fin.val h; exact this)) f1
      (fun t ht => by
        dsimp only [f1]; split
        · rename_i hlt; exact False.elim (ht ⟨t.val, hlt⟩ (Fin.ext rfl))
        · rfl)]
    exact finSum_congr fun i => by dsimp only [f1]; simp [i.isLt]
  have h2 : finSum f2 = finSum (fun k : Fin p => f ⟨n + k.val, by omega⟩) := by
    rw [finSum_eq_subSum_of_supp (cols := fun k : Fin p => ⟨n + k.val, by omega⟩)
      (fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)) f2
      (fun t ht => by
        dsimp only [f2]; split
        · rfl
        · rename_i hge
          exact False.elim (ht ⟨t.val - n, by omega⟩ (Fin.ext (by dsimp only; omega))))]
    exact finSum_congr fun k => by
      dsimp only [f2]
      have hnot : ¬(n + k.val < n) := by omega
      simp [hnot]
  rw [hf, h1, h2]

private theorem maxR_rat_eq (a b : Rat) : maxR (R := Rat) a b = max a b := by
  unfold maxR
  by_cases h : a ≤ b
  · rw [ite_eq_left h]
    change b = if a ≤ b then b else a
    simp [h]
  · rw [ite_eq_right h]
    change a = if a ≤ b then b else a
    simp [h]

private theorem finSum_fin2 (f : Fin 2 → Rat) : finSum f = f 0 + f 1 := by
  unfold finSum; simp [List.finRange]; grind

public section

/-- Nonnegativity of `max 0 a` on `ℚ`. -/
public theorem rat_max_zero_nonneg (a : Rat) : 0 ≤ max 0 a := by
  change (0 : Rat) ≤ if (0 : Rat) ≤ a then a else 0; split <;> grind

/-! ## 1. Signed-Residual KKT Bound Tightening Quantitative Theorems -/

/-- Coordinate conjugate monotonicity in the upper box bound on `L0BwenProb`:
shrinking `hi₂ j ≤ hi₁ j` (with `0 ≤ hi₂ j`) monotonically decreases `conjCoord j v`. -/
public theorem bwen_conjCoord_mono_hi {m p : Nat} (P : L0BwenProb m p)
    {hi₁ hi₂ : RVec p} (hnn₁ : ∀ k, 0 ≤ hi₁ k) (hnn₂ : ∀ k, 0 ≤ hi₂ k)
    (j : Fin p) (hle : hi₂ j ≤ hi₁ j) (v : Rat) :
    (obbtTightenProb P hi₂ hnn₂).conjCoord j v ≤ (obbtTightenProb P hi₁ hnn₁).conjCoord j v := by
  let P₁ := obbtTightenProb P hi₁ hnn₁
  let P₂ := obbtTightenProb P hi₂ hnn₂
  obtain ⟨z, hz, hval⟩ := P₂.toBwenProblem.conjCoord_attained j v
  have hz1 : P₁.lo j ≤ z ∧ z ≤ P₁.hi j := ⟨hz.1, Rat.le_trans hz.2 hle⟩
  have hf := P₁.toBwenProblem.penCoord_fenchel_ineq j v hz1
  have hpen : P₁.penCoord j z = P₂.penCoord j z := rfl
  rw [hval, ← hpen]; grind

/-- Half-line conjugate monotonicity in the upper bound `b`:
tightening `hiOptLeSpec b₂ b₁` monotonically decreases `halfConjHi`. -/
public theorem halfConjHi_mono_b {c_hi rho a C₁ C₂ : Rat} {b₁ b₂ : Option Rat}
    (hρ : 0 ≤ rho) (ha : 0 ≤ a) (hle : hiOptLeSpec b₂ b₁) (hab₂ : hiSat b₂ a)
    (h1 : halfConjHi c_hi rho a b₁ = some C₁) (h2 : halfConjHi c_hi rho a b₂ = some C₂) :
    C₂ ≤ C₁ := by
  have hsat1 : ∀ x : Rat, hiSat b₂ x → hiSat b₁ x := fun x hx => by
    cases b₂ <;> cases b₁ <;> simp only [hiOptLeSpec, hiSat] at hle hx ⊢ <;>
      first | trivial | exact False.elim hle | exact Rat.le_trans hx hle
  unfold halfConjHi at h2
  by_cases hr0 : rho = 0
  · subst hr0
    simp only [beq_self_eq_true, ↓reduceIte] at h2
    have hq0 : ∀ x : Rat, ((0 : Rat) / 2) * ratSq x = 0 := fun _ => by grind
    cases b₂ with
    | none =>
      by_cases hc0 : c_hi ≤ 0
      · simp only [hc0, ↓reduceIte, Option.some.injEq] at h2; subst h2
        have hs := halfConjHi_sound hρ Rat.le_refl ha h1 a Rat.le_refl (hsat1 a hab₂)
        rw [hq0] at hs; grind
      · simp [hc0] at h2
    | some bVal =>
      dsimp only [hiSat] at hab₂
      by_cases hc0 : 0 ≤ c_hi
      · simp only [hc0, ↓reduceIte, Option.some.injEq] at h2; subst h2
        have hs := halfConjHi_sound hρ Rat.le_refl ha h1 bVal hab₂ (hsat1 bVal Rat.le_refl)
        rw [hq0] at hs; grind
      · simp only [hc0, ↓reduceIte, Option.some.injEq] at h2; subst h2
        have hs := halfConjHi_sound hρ Rat.le_refl ha h1 a Rat.le_refl (hsat1 a hab₂)
        rw [hq0] at hs; grind
  · have hr0b : (rho == 0) = false := beq_false_of_ne hr0
    have hrpos : 0 < rho := by grind
    simp only [hr0b, Bool.false_eq_true, ↓reduceIte] at h2
    by_cases hlo : c_hi ≤ rho * a
    · simp only [hlo, ↓reduceIte, Option.some.injEq] at h2; subst h2
      exact halfConjHi_sound hρ Rat.le_refl ha h1 a Rat.le_refl (hsat1 a hab₂)
    · simp only [hlo, ↓reduceIte] at h2
      have hEvalStar : c_hi * (c_hi / rho) - (rho / 2) * ratSq (c_hi / rho) =
          ratSq c_hi / (2 * rho) := by unfold ratSq; grind
      have haLe : a ≤ c_hi / rho := (rat_le_div_iff hrpos).mpr (by grind)
      cases b₂ with
      | none =>
        simp only [Option.some.injEq] at h2; subst h2
        rw [← hEvalStar]
        exact halfConjHi_sound hρ Rat.le_refl ha h1 (c_hi / rho) haLe (hsat1 _ trivial)
      | some bVal =>
        dsimp only [hiSat] at hab₂
        by_cases hhi : rho * bVal ≤ c_hi
        · simp only [hhi, ↓reduceIte, Option.some.injEq] at h2; subst h2
          exact halfConjHi_sound hρ Rat.le_refl ha h1 bVal hab₂ (hsat1 bVal Rat.le_refl)
        · simp only [hhi, ↓reduceIte, Option.some.injEq] at h2; subst h2
          have hbLe : c_hi / rho ≤ bVal := (rat_div_le_iff hrpos).mpr (by grind)
          rw [← hEvalStar]
          exact halfConjHi_sound hρ Rat.le_refl ha h1 (c_hi / rho) haLe (hsat1 _ hbLe)

/-- Half-line conjugate anti-monotonicity in the lower bound `a`:
raising `0 ≤ a₁ ≤ a₂` shrinks `[a, b]` and monotonically decreases `halfConjHi`. -/
public theorem halfConjHi_anti_mono_a {c_hi rho a₁ a₂ C₁ C₂ : Rat} {b : Option Rat}
    (hρ : 0 ≤ rho) (ha1 : 0 ≤ a₁) (ha12 : a₁ ≤ a₂) (hab₂ : hiSat b a₂)
    (h1 : halfConjHi c_hi rho a₁ b = some C₁) (h2 : halfConjHi c_hi rho a₂ b = some C₂) :
    C₂ ≤ C₁ := by
  have hsat : ∀ x : Rat, a₂ ≤ x → hiSat b x → c_hi * x - (rho / 2) * ratSq x ≤ C₁ :=
    fun x hax hbx => halfConjHi_sound hρ Rat.le_refl ha1 h1 x (Rat.le_trans ha12 hax) hbx
  unfold halfConjHi at h2
  by_cases hr0 : rho = 0
  · subst hr0; simp only [beq_self_eq_true, ↓reduceIte] at h2
    have hq0 : ∀ x : Rat, ((0 : Rat) / 2) * ratSq x = 0 := fun _ => by grind
    cases b with
    | none =>
      by_cases hc0 : c_hi ≤ 0
      · simp only [hc0, ↓reduceIte, Option.some.injEq] at h2; subst h2
        have hs := hsat a₂ Rat.le_refl trivial; rw [hq0] at hs; grind
      · simp [hc0] at h2
    | some bVal =>
      dsimp only [hiSat] at hab₂
      by_cases hc0 : 0 ≤ c_hi
      · simp only [hc0, ↓reduceIte, Option.some.injEq] at h2; subst h2
        have hs := hsat bVal hab₂ Rat.le_refl; rw [hq0] at hs; grind
      · simp only [hc0, ↓reduceIte, Option.some.injEq] at h2; subst h2
        have hs := hsat a₂ Rat.le_refl hab₂; rw [hq0] at hs; grind
  · have hr0b : (rho == 0) = false := beq_false_of_ne hr0
    have hrpos : 0 < rho := by grind
    simp only [hr0b, Bool.false_eq_true, ↓reduceIte] at h2
    by_cases hlo : c_hi ≤ rho * a₂
    · simp only [hlo, ↓reduceIte, Option.some.injEq] at h2; subst h2
      exact hsat a₂ Rat.le_refl hab₂
    · simp only [hlo, ↓reduceIte] at h2
      have hEvalStar : c_hi * (c_hi / rho) - (rho / 2) * ratSq (c_hi / rho) =
          ratSq c_hi / (2 * rho) := by unfold ratSq; grind
      have haLe : a₂ ≤ c_hi / rho := (rat_le_div_iff hrpos).mpr (by grind)
      cases b with
      | none =>
        simp only [Option.some.injEq] at h2; subst h2
        rw [← hEvalStar]; exact hsat (c_hi / rho) haLe trivial
      | some bVal =>
        dsimp only [hiSat] at hab₂
        by_cases hhi : rho * bVal ≤ c_hi
        · simp only [hhi, ↓reduceIte, Option.some.injEq] at h2; subst h2
          exact hsat bVal hab₂ Rat.le_refl
        · simp only [hhi, ↓reduceIte, Option.some.injEq] at h2; subst h2
          have hbLe : c_hi / rho ≤ bVal := (rat_div_le_iff hrpos).mpr (by grind)
          rw [← hEvalStar]; exact hsat (c_hi / rho) haLe hbLe

/-- `coordConjHiWithRho` monotonicity in the upper bound `hi` on `UnifiedProb`:
tightening `hiOptLeSpec (hi₂ j) (hi₁ j)` monotonically decreases `coordConjHiWithRho`. -/
public theorem coordConjHiWithRho_mono_hi (P : UnifiedProb)
    {hi₁ hi₂ : Fin P.p → Option Rat}
    (hbox₁ : ∀ c, optBoundLe (P.lo c) (hi₁ c) = true)
    (hbox₂ : ∀ c, optBoundLe (P.lo c) (hi₂ c) = true)
    (j : Fin P.p) {rho_eff v_lo v_hi C₁ C₂ : Rat}
    (hρ : 0 ≤ rho_eff) (hhiLe : hiOptLeSpec (hi₂ j) (hi₁ j))
    (h1 : coordConjHiWithRho (unifiedProbWithHiSpec P hi₁ hbox₁) j rho_eff v_lo v_hi = some C₁)
    (h2 : coordConjHiWithRho (unifiedProbWithHiSpec P hi₂ hbox₂) j rho_eff v_lo v_hi = some C₂) :
    C₂ ≤ C₁ := by
  have hpos_imp :
      (match hi₂ j with | none => true | some h => decide (0 ≤ h)) = true →
      (match hi₁ j with | none => true | some h => decide (0 ≤ h)) = true := by
    intro h
    cases h2j : hi₂ j with
    | none =>
      cases h1j : hi₁ j with
      | none => rfl
      | some _ => rw [h2j, h1j] at hhiLe; exact False.elim hhiLe
    | some v2 =>
      cases h1j : hi₁ j with
      | none => rfl
      | some v1 =>
        rw [h2j] at h; rw [h2j, h1j] at hhiLe
        dsimp only [hiOptLeSpec] at hhiLe
        exact decide_eq_true (Rat.le_trans (of_decide_eq_true h) hhiLe)
  have hpos_ab2 : (match hi₂ j with | none => true | some h => decide (0 ≤ h)) = true →
      (0 : Rat) ≤ (match P.lo j with | none => (0 : Rat) | some l => if 0 ≤ l then l else 0) ∧
      hiSat (hi₂ j) (match P.lo j with | none => (0 : Rat) | some l => if 0 ≤ l then l else 0) := by
    intro hp; have hb := hbox₂ j
    cases hl : P.lo j <;> cases hh : hi₂ j <;> simp only [hl, hh] at hb hp ⊢
    · exact ⟨Rat.le_refl, trivial⟩
    · dsimp only [hiSat]; exact ⟨Rat.le_refl, of_decide_eq_true hp⟩
    · split <;> exact ⟨by grind, trivial⟩
    · unfold optBoundLe at hb
      have hlh : _ ≤ _ := of_decide_eq_true hb
      have hh0 : (0 : Rat) ≤ _ := of_decide_eq_true hp
      dsimp only [hiSat]; split <;> exact ⟨by grind, by grind⟩
  have hneg_a1_0 : (0 : Rat) ≤
      (match hi₁ j with | none => (0 : Rat) | some h => if h ≤ 0 then -h else 0) := by
    cases hi₁ j with | none => exact Rat.le_refl | some h => split <;> grind
  have hneg_aLe :
      (match hi₁ j with | none => (0 : Rat) | some h => if h ≤ 0 then -h else 0) ≤
      (match hi₂ j with | none => (0 : Rat) | some h => if h ≤ 0 then -h else 0) := by
    cases h2j : hi₂ j <;> cases h1j : hi₁ j <;> simp only [h2j, h1j] at hhiLe ⊢
    · exact Rat.le_refl
    · exact False.elim hhiLe
    · split <;> grind
    · dsimp only [hiOptLeSpec] at hhiLe; split <;> split <;> grind
  have hneg_ab2 : (match P.lo j with | none => true | some l => decide (l ≤ 0)) = true →
      hiSat (match P.lo j with | none => none | some l => some (-l))
        (match hi₂ j with | none => (0 : Rat) | some h => if h ≤ 0 then -h else 0) := by
    intro hn; have hb := hbox₂ j
    cases hl : P.lo j <;> cases hh : hi₂ j <;> simp only [hl, hh] at hb hn ⊢
    · trivial
    · trivial
    · dsimp only [hiSat]; have := of_decide_eq_true hn; grind
    · unfold optBoundLe at hb; have hlh := of_decide_eq_true hb
      have hl0 := of_decide_eq_true hn; dsimp only [hiSat]; split <;> grind
  have hrew : ∀ (hi' : Fin P.p → Option Rat) (hbox' : ∀ c, optBoundLe (P.lo c) (hi' c) = true),
      coordConjHiWithRho (unifiedProbWithHiSpec P hi' hbox') j rho_eff v_lo v_hi =
        (let posNonEmpty : Bool := match hi' j with | none => true | some h => decide (0 ≤ h)
         let negNonEmpty : Bool := match P.lo j with | none => true | some l => decide (l ≤ 0)
         let posOpt : Option Rat :=
           if posNonEmpty then
             let aPos : Rat := match P.lo j with | none => 0 | some l => if 0 ≤ l then l else 0
             halfConjHi (v_hi - P.lamPos j) rho_eff aPos (hi' j)
           else none
         let negOpt : Option Rat :=
           if negNonEmpty then
             let aNeg : Rat := match hi' j with | none => 0 | some h => if h ≤ 0 then -h else 0
             let bNeg : Option Rat := match P.lo j with | none => none | some l => some (-l)
             halfConjHi (-v_lo - P.lamNeg j) rho_eff aNeg bNeg
           else none
         match posNonEmpty, negNonEmpty with
         | true, true =>
           match posOpt, negOpt with
           | some cp, some cn => some (if cp ≤ cn then cn else cp)
           | _, _ => none
         | true, false => posOpt
         | false, true => negOpt
         | false, false => none) := fun _ _ => rfl
  rw [hrew hi₁ hbox₁] at h1
  rw [hrew hi₂ hbox₂] at h2
  dsimp only at h1 h2
  cases hp2 : (match hi₂ j with | none => true | some h => decide (0 ≤ h)) <;>
    cases hn : (match P.lo j with | none => true | some l => decide (l ≤ 0)) <;>
    simp only [hp2, hn, ↓reduceIte] at h2
  · cases h2
  · cases hp1 : (match hi₁ j with | none => true | some h => decide (0 ≤ h)) <;>
      simp only [hp1, hn, ↓reduceIte] at h1
    · exact halfConjHi_anti_mono_a hρ hneg_a1_0 hneg_aLe (hneg_ab2 hn) h1 h2
    · cases hpo1 : halfConjHi (v_hi - P.lamPos j) rho_eff
          (match P.lo j with | none => 0 | some l => if 0 ≤ l then l else 0) (hi₁ j) with
      | none => simp [hpo1] at h1
      | some cp1 =>
        cases hno1 : halfConjHi (-v_lo - P.lamNeg j) rho_eff
            (match hi₁ j with | none => 0 | some h => if h ≤ 0 then -h else 0)
            (match P.lo j with | none => none | some l => some (-l)) with
        | none => simp [hpo1, hno1] at h1
        | some cn1 =>
          simp only [hpo1, hno1, Option.some.injEq] at h1
          have hN := halfConjHi_anti_mono_a hρ hneg_a1_0 hneg_aLe (hneg_ab2 hn) hno1 h2
          rw [← h1]; split <;> grind
  · have hp1 := hpos_imp hp2
    simp only [hp1, hn, ↓reduceIte] at h1
    have ⟨ha, hab⟩ := hpos_ab2 hp2
    exact halfConjHi_mono_b hρ ha hhiLe hab h1 h2
  · have hp1 := hpos_imp hp2
    simp only [hp1, hn, ↓reduceIte] at h1
    have ⟨ha, hab⟩ := hpos_ab2 hp2
    cases hpo1 : halfConjHi (v_hi - P.lamPos j) rho_eff
        (match P.lo j with | none => 0 | some l => if 0 ≤ l then l else 0) (hi₁ j) with
    | none => simp [hpo1] at h1
    | some cp1 =>
      cases hno1 : halfConjHi (-v_lo - P.lamNeg j) rho_eff
          (match hi₁ j with | none => 0 | some h => if h ≤ 0 then -h else 0)
          (match P.lo j with | none => none | some l => some (-l)) with
      | none => simp [hpo1, hno1] at h1
      | some cn1 =>
        cases hpo2 : halfConjHi (v_hi - P.lamPos j) rho_eff
            (match P.lo j with | none => 0 | some l => if 0 ≤ l then l else 0) (hi₂ j) with
        | none => simp [hpo2] at h2
        | some cp2 =>
          cases hno2 : halfConjHi (-v_lo - P.lamNeg j) rho_eff
              (match hi₂ j with | none => 0 | some h => if h ≤ 0 then -h else 0)
              (match P.lo j with | none => none | some l => some (-l)) with
          | none => simp [hpo2, hno2] at h2
          | some cn2 =>
            simp only [hpo1, hno1, Option.some.injEq] at h1
            simp only [hpo2, hno2, Option.some.injEq] at h2
            have hP := halfConjHi_mono_b hρ ha hhiLe hab hpo1 hpo2
            have hN := halfConjHi_anti_mono_a hρ hneg_a1_0 hneg_aLe (hneg_ab2 hn) hno1 hno2
            rw [← h1, ← h2]; split <;> split <;> grind

/-- **Multi-Round KKT `OBBT` Monotonicity (`L0BwenProb`, `<= std3`):**
For any sequence of KKT bound-tightening rounds `hiSeq : Nat → RVec p` where each round takes
`hiSeq (t + 1) j ≤ hiSeq t j` (`0 ≤ hiSeq t j`), both the upper bounds `hiSeq` AND the exact
coordinate conjugates `conjCoord` are monotonically non-increasing across all rounds `t₁ ≤ t₂`. -/
public theorem kkt_obbt_iter_monotone {m p : Nat} (P : L0BwenProb m p)
    (hiSeq : Nat → RVec p)
    (hnn : ∀ t k, 0 ≤ hiSeq t k)
    (hstep : ∀ t k, hiSeq (t + 1) k ≤ hiSeq t k) :
    (∀ {t₁ t₂ : Nat}, t₁ ≤ t₂ → ∀ j : Fin p, hiSeq t₂ j ≤ hiSeq t₁ j) ∧
    (∀ {t₁ t₂ : Nat}, t₁ ≤ t₂ → ∀ (j : Fin p) (v : Rat),
      (obbtTightenProb P (hiSeq t₂) (hnn t₂)).conjCoord j v ≤
        (obbtTightenProb P (hiSeq t₁) (hnn t₁)).conjCoord j v) := by
  have hmono : ∀ {t₁ t₂ : Nat}, t₁ ≤ t₂ → ∀ j : Fin p, hiSeq t₂ j ≤ hiSeq t₁ j := by
    intro t₁ t₂ hle j
    induction hle with
    | refl => exact Rat.le_refl
    | @step k _ ih => exact Rat.le_trans (hstep k j) ih
  exact ⟨hmono, fun hle j v => bwen_conjCoord_mono_hi P (hnn _) (hnn _) j (hmono hle j) v⟩

/-- **Multi-Round `UnifiedProb` KKT `OBBT` Monotonicity & Sublevel Preservation (`<= std3`):**
Across multi-round single-column KKT updates (`hiSeq (t + 1) = hiOptUpdate (hiSeq t) (col t)
(some (hiCand t))`), the upper bounds monotonically tighten, `coordConjHiWithRho` is monotonically
non-increasing, and sublevel feasibility soundness is preserved for every round `t`. -/
public theorem unified_kkt_obbt_iter_monotone (P : UnifiedProb)
    {Feas : RVec P.p → Prop} {obj : RVec P.p → Rat} {pRef : Rat}
    (col : Nat → Fin P.p) (hiCand : Nat → Rat)
    (hiSeq : Nat → Fin P.p → Option Rat)
    (hLo0 : ∀ c : Fin P.p, loSat (P.lo c) 0)
    (hInit : hiSeq 0 = P.hi)
    (hZero0 : ∀ c : Fin P.p, hiSat (P.hi c) 0)
    (hFeasBox : ∀ β : RVec P.p, Feas β → P.BoxFeas β)
    (hRec : ∀ t, hiSeq (t + 1) = hiOptUpdate (hiSeq t) (col t) (some (hiCand t)))
    (hTight : ∀ t, hiOptLeSpec (some (hiCand t)) (hiSeq t (col t)))
    (hNN : ∀ t, 0 ≤ hiCand t)
    (hCol : ∀ t, ∀ β : RVec P.p, Feas β → obj β ≤ pRef → β (col t) ≤ hiCand t) :
    (∀ t c, optBoundLe (P.lo c) (hiSeq t c) = true) ∧
    (∀ {t₁ t₂ : Nat}, t₁ ≤ t₂ → ∀ c : Fin P.p, hiOptLeSpec (hiSeq t₂ c) (hiSeq t₁ c)) ∧
    (∀ t, ∀ β : RVec P.p, Feas β → obj β ≤ pRef → ∀ c : Fin P.p, hiSat (hiSeq t c) (β c)) ∧
    (∀ (hbox : ∀ t c, optBoundLe (P.lo c) (hiSeq t c) = true) {t₁ t₂ : Nat}, t₁ ≤ t₂ →
      ∀ (j : Fin P.p) {rho_eff v_lo v_hi C₁ C₂ : Rat}, 0 ≤ rho_eff →
        coordConjHiWithRho (unifiedProbWithHiSpec P (hiSeq t₁) (hbox t₁)) j rho_eff v_lo v_hi =
          some C₁ →
        coordConjHiWithRho (unifiedProbWithHiSpec P (hiSeq t₂) (hbox t₂)) j rho_eff v_lo v_hi =
          some C₂ →
        C₂ ≤ C₁) := by
  have htrans : ∀ {a b c : Option Rat}, hiOptLeSpec a b → hiOptLeSpec b c → hiOptLeSpec a c := by
    intro a b c h1 h2
    cases a <;> cases b <;> cases c <;> simp only [hiOptLeSpec] at h1 h2 ⊢ <;>
      first | trivial | exact False.elim h1 | exact False.elim h2 | exact Rat.le_trans h1 h2
  have hrefl : ∀ a : Option Rat, hiOptLeSpec a a := fun a => by
    cases a with | none => trivial | some _ => exact Rat.le_refl
  have hinv : ∀ t : Nat,
      (∀ c : Fin P.p, hiOptLeSpec (hiSeq t c) (P.hi c)) ∧
      (∀ c : Fin P.p, hiSat (hiSeq t c) 0) ∧
      (∀ c : Fin P.p, optBoundLe (P.lo c) (hiSeq t c) = true) ∧
      (∀ β : RVec P.p, Feas β → obj β ≤ pRef → ∀ c : Fin P.p, hiSat (hiSeq t c) (β c)) := by
    intro t
    induction t with
    | zero =>
      rw [hInit]
      exact ⟨fun c => hrefl (P.hi c), hZero0, P.hbox, fun β hF _ c => (hFeasBox β hF c).2⟩
    | succ t ih =>
      have hupd := unified_kkt_obbt_update_col P (hiSeq t) (col t) hLo0 ih.1 ih.2.1 ih.2.2.2
        (hTight t) (hNN t) (hCol t)
      rw [hRec t]
      exact ⟨hupd.2.1, hupd.2.2.1, hupd.2.2.2.1, hupd.2.2.2.2⟩
  have hstep : ∀ t c, hiOptLeSpec (hiSeq (t + 1) c) (hiSeq t c) := fun t c => by
    rw [hRec t]; unfold hiOptUpdate
    by_cases h : c = col t
    · subst h; simp [hTight t]
    · simp only [h, ↓reduceIte]; exact hrefl _
  have hmono : ∀ {t₁ t₂ : Nat}, t₁ ≤ t₂ → ∀ c : Fin P.p, hiOptLeSpec (hiSeq t₂ c) (hiSeq t₁ c) := by
    intro t₁ t₂ hle c
    induction hle with
    | refl => exact hrefl _
    | @step k _ ih => exact htrans (hstep k c) ih
  refine ⟨fun t => (hinv t).2.2.1, hmono, fun t => (hinv t).2.2.2, ?_⟩
  intro hbox t₁ t₂ hle j rho_eff v_lo v_hi C₁ C₂ hρ h1 h2
  exact coordConjHiWithRho_mono_hi P (hbox t₁) (hbox t₂) j hρ (hmono hle j) h1 h2

/-- **Signed Residual Strictly Beats Positive Clamping (`[ArchimedeanField R]`, `<= std3`):**
Whenever `u ≥ 0` is strictly positive on some channel `i₀` where `yhHi i₀ < 0`, retaining the
signed residual `yhHi` yields strictly smaller inner product `⟨u, yhHi⟩ < ⟨u, max(0, yhHi)⟩` and
strictly smaller KKT upper bound `hi_signed < hi_clamped`. -/
public theorem kkt_obbt_strict_beats_pos_clamp_R {R : Type u} [ArchimedeanField R] {m : Nat}
    (u yhHi : Fin m → R) {cu r dLo : R}
    (hu : ∀ i, (0 : R) ≤ u i) (hdPos : (0 : R) < dLo)
    {i₀ : Fin m} (huPos : (0 : R) < u i₀) (hyhNeg : yhHi i₀ < (0 : R)) :
    let yhPos : Fin m → R := fun i => maxR 0 (yhHi i)
    let hiSigned := (dotR u yhHi + cu * r) / dLo
    let hiClamped := (dotR u yhPos + cu * r) / dLo
    dotR u yhHi < dotR u yhPos ∧
    hiSigned < hiClamped ∧
    ((0 : R) < hiClamped → maxR 0 hiSigned < maxR 0 hiClamped) := by
  intro yhPos hiSigned hiClamped
  have hdot : dotR u yhHi < dotR u yhPos := by
    unfold dotR
    refine finSumR_lt_of_le_of_lt (i₀ := i₀) (fun i => ?_) ?_
    · exact mul_le_mul_of_nonneg_left (le_maxR_right 0 (yhHi i)) (hu i)
    · have hmax0 : yhPos i₀ = (0 : R) := by
        dsimp only [yhPos]; unfold maxR; split <;> grind
      rw [hmax0, mul_zero]
      have hneg := mul_pos huPos (by grind : (0 : R) < -yhHi i₀)
      grind
  have hlt : hiSigned < hiClamped := by
    dsimp only [hiSigned, hiClamped]
    have hnum : dotR u yhHi + cu * r < dotR u yhPos + cu * r := by grind
    have hinv : (0 : R) < ofRat 1 / dLo := div_pos zero_lt_one hdPos
    have hmul := mul_lt_mul_of_pos_right hnum hinv
    have hdiv : ∀ a : R, a * (ofRat 1 / dLo) = a / dLo := fun a => by
      have hne : dLo ≠ 0 := by grind
      apply mul_right_cancel hne
      rw [div_mul_cancel hne, mul_assoc, div_mul_cancel hne, mul_one]
    rwa [hdiv, hdiv] at hmul
  refine ⟨hdot, hlt, fun hpos => ?_⟩
  unfold maxR
  split <;> split <;> grind

/-- **Signed Residual Strictly Beats Positive Clamping With Pure-BSS Conjugate Tightening
(`ℚ`, `<= std3`):**
Retaining signed `yhHi i₀ < 0` yields strictly smaller dot product, strictly tighter raw & clamped
upper bounds `max 0 hi_signed < max 0 hi_clamped`, AND strictly tighter pure-BSS coordinate
conjugate via `l0_obbt_strict_conj_tightening`! -/
public theorem kkt_obbt_strict_beats_pos_clamp {m p : Nat} (P : L0BwenProb m p)
    (u yhHi : RVec m) {cu r dLo v : Rat} (j : Fin p)
    (hu : ∀ i, 0 ≤ u i) (hdPos : 0 < dLo)
    {i₀ : Fin m} (huPos : 0 < u i₀) (hyhNeg : yhHi i₀ < 0)
    (hρ0 : P.rho j = 0) (hlo0 : P.lo j = 0) (hv : P.lamPos j < v)
    (hClampPos : 0 < (dot u (fun i => max 0 (yhHi i)) + cu * r) / dLo) :
    let yhPos : RVec m := fun i => max 0 (yhHi i)
    let hiSigned := (dot u yhHi + cu * r) / dLo
    let hiClamped := (dot u yhPos + cu * r) / dLo
    let P_clamped := obbtTightenColProb P j (max 0 hiClamped) (rat_max_zero_nonneg hiClamped)
    let P_signed := obbtTightenColProb P j (max 0 hiSigned) (rat_max_zero_nonneg hiSigned)
    dot u yhHi < dot u yhPos ∧
    hiSigned < hiClamped ∧
    max 0 hiSigned < max 0 hiClamped ∧
    P_signed.conjCoord j v < P_clamped.conjCoord j v := by
  intro yhPos hiSigned hiClamped P_clamped P_signed
  have hR := kkt_obbt_strict_beats_pos_clamp_R (R := Rat) u yhHi (cu := cu) (r := r) (dLo := dLo)
    hu hdPos huPos hyhNeg
  have hyhEq : (fun i => maxR (R := Rat) 0 (yhHi i)) = yhPos :=
    funext fun i => maxR_rat_eq 0 (yhHi i)
  have hdot : dot u yhHi < dot u yhPos := by
    have h := hR.1; rw [hyhEq] at h; exact h
  have hlt : hiSigned < hiClamped := by
    have h := hR.2.1; rw [hyhEq] at h; exact h
  have hmlt : max 0 hiSigned < max 0 hiClamped := by
    have h := hR.2.2 (by rw [hyhEq]; exact hClampPos)
    rw [hyhEq, maxR_rat_eq, maxR_rat_eq] at h; exact h
  have hconj : P_signed.conjCoord j v < P_clamped.conjCoord j v :=
    l0_obbt_strict_conj_tightening P_clamped
      (setCoord P.hi j (max 0 hiSigned))
      (fun k => by
        unfold setCoord; split
        · exact rat_max_zero_nonneg hiSigned
        · exact (P.hzero k).2)
      j hρ0 hlo0
      (by
        dsimp only [P_clamped, obbtTightenColProb, obbtTightenProb]
        simp [setCoord, hmlt])
      hv
  exact ⟨hdot, hlt, hmlt, hconj⟩

/-- **Signed KKT Witness Strictly Beats Baseline Column Witness
(`[ArchimedeanField R]`, `<= std3`):**
For ANY `τ > 0` in the interior nonnegativity cone `∀ i, 0 ≤ xj i - τ * yhHi i` (so
`signedKktWitnessR xj yhHi τ = xj - τ * yhHi`), if `xj` and `yhHi` are non-collinear
(`sqR ⟨xj, yhHi⟩ < ‖xj‖₂² * ‖yhHi‖₂²`), `0 < A = ⟨u, xj⟩`, `sqR cx = ‖xj‖₂²` (`0 < cx`),
`‖u‖₂² ≤ sqR cu` (`0 ≤ cu`), and `r * cx * (cu² * ‖xj‖₂² - A²) < 2 * A * τ * Δ_CS`, then
`(⟨u, yhHi⟩ + cu * r) / ⟨u, xj⟩ < (⟨xj, yhHi⟩ + cx * r) / ‖xj‖₂²`! -/
public theorem kkt_obbt_strict_beats_col_witness_R {R : Type u} [ArchimedeanField R] {m : Nat}
    (xj yhHi : Fin m → R) {τ r cx cu : R}
    (hr : (0 : R) ≤ r)
    (hcxPos : (0 : R) < cx) (hcxSq : sqR cx = normSqR xj)
    (hcuNN : (0 : R) ≤ cu)
    (hInt : ∀ i : Fin m, (0 : R) ≤ xj i - τ * yhHi i)
    (hcuSq : normSqR (signedKktWitnessR xj yhHi τ) ≤ sqR cu)
    (hApos : (0 : R) < dotR (signedKktWitnessR xj yhHi τ) xj)
    (hCond : r * cx * (sqR cu * normSqR xj - sqR (dotR (signedKktWitnessR xj yhHi τ) xj)) <
      ofRat 2 * dotR (signedKktWitnessR xj yhHi τ) xj *
        (τ * (normSqR xj * normSqR yhHi - sqR (dotR xj yhHi)))) :
    let u := signedKktWitnessR xj yhHi τ
    (dotR u yhHi + cu * r) / dotR u xj < (dotR xj yhHi + cx * r) / normSqR xj := by
  intro u
  have huEq : ∀ i : Fin m, u i = xj i - τ * yhHi i := fun i => by
    dsimp only [u]; unfold signedKktWitnessR maxR
    have := hInt i; simp [this]
  let N := normSqR xj
  let M := normSqR yhHi
  let D := dotR xj yhHi
  let A := dotR u xj
  let Δ := N * M - sqR D
  have hNpos : (0 : R) < N := by
    dsimp only [N]; rw [← hcxSq]; unfold sqR; exact mul_pos hcxPos hcxPos
  have hAeq : A = N - τ * D := by
    dsimp only [A, N, D]; unfold dotR normSqR sqR
    rw [← finSumR_mul_left, ← finSumR_sub]
    exact finSumR_congr fun i => by rw [huEq i]; grind
  have hUyeq : dotR u yhHi = D - τ * M := by
    dsimp only [D, M]; unfold dotR normSqR sqR
    rw [← finSumR_mul_left, ← finSumR_sub]
    exact finSumR_congr fun i => by rw [huEq i]; grind
  have hDataGain : D * A - dotR u yhHi * N = τ * Δ := by
    rw [hAeq, hUyeq]; dsimp only [Δ]; unfold sqR; grind
  have hcs : sqR A ≤ normSqR u * N := cauchy_schwarz_sqR u xj
  have hcsCu : sqR A ≤ sqR (cu * cx) := by
    have h1 : normSqR u * N ≤ sqR cu * N := mul_le_mul_of_nonneg_right hcuSq (le_of_lt hNpos)
    have h2 : sqR cu * N = sqR (cu * cx) := by dsimp only [N]; rw [← hcxSq]; unfold sqR; grind
    rw [← h2]; exact le_trans hcs h1
  have hGeA : A ≤ cu * cx := le_of_sqR_le (mul_nonneg hcuNN (le_of_lt hcxPos)) hcsCu
  have hSumPos : ofRat 2 * A ≤ cu * cx + A := by grind
  have hDiffId : (cu * cx - A) * (cu * cx + A) = sqR cu * N - sqR A := by
    dsimp only [N]; rw [← hcxSq]; unfold sqR; grind
  have hRadBd : (ofRat 2 * A) * (cu * cx - A) ≤ sqR cu * N - sqR A := by
    have hnn : (0 : R) ≤ cu * cx - A := by grind
    have hm := mul_le_mul_of_nonneg_right hSumPos hnn
    rw [mul_comm (cu * cx + A)] at hm
    rwa [hDiffId] at hm
  have hMulRad : (ofRat 2 * A) * (r * cx * (cu * cx - A)) ≤
      r * cx * (sqR cu * N - sqR A) := by
    have hrcx : (0 : R) ≤ r * cx := mul_nonneg hr (le_of_lt hcxPos)
    have hm := mul_le_mul_of_nonneg_left hRadBd hrcx
    have halg : r * cx * (ofRat 2 * A * (cu * cx - A)) =
        ofRat 2 * A * (r * cx * (cu * cx - A)) := by grind
    rwa [halg] at hm
  have hStrict2A : (ofRat 2 * A) * (r * cx * (cu * cx - A)) < (ofRat 2 * A) * (τ * Δ) := by
    have h := hCond; grind
  have h2Apos : (0 : R) < ofRat 2 * A := mul_pos ofRat_two_pos hApos
  have hStrict : r * cx * (cu * cx - A) < τ * Δ := by
    by_cases hle : τ * Δ ≤ r * cx * (cu * cx - A)
    · exfalso
      have hm := mul_le_mul_of_nonneg_left hle (le_of_lt h2Apos)
      grind
    · grind
  have hCross : (dotR u yhHi + cu * r) * N < (D + cx * r) * A := by
    have hEq : (D + cx * r) * A - (dotR u yhHi + cu * r) * N =
        (D * A - dotR u yhHi * N) - r * cx * (cu * cx - A) := by
      dsimp only [N]; rw [← hcxSq]; unfold sqR; grind
    rw [hDataGain] at hEq
    grind
  have hNApos : (0 : R) < N * A := mul_pos hNpos hApos
  have hNne : N ≠ 0 := by grind
  have hAne : A ≠ 0 := by grind
  have hInvPos : (0 : R) < ofRat 1 / (N * A) := div_pos zero_lt_one hNApos
  have hMul := mul_lt_mul_of_pos_right hCross hInvPos
  have hL : (dotR u yhHi + cu * r) * N * (ofRat 1 / (N * A)) = (dotR u yhHi + cu * r) / A := by
    apply mul_right_cancel hAne
    rw [div_mul_cancel hAne]
    have hNAne : N * A ≠ 0 := by grind
    have hstep : (dotR u yhHi + cu * r) * N * (ofRat 1 / (N * A)) * A =
        (dotR u yhHi + cu * r) * ((ofRat 1 / (N * A)) * (N * A)) := by grind
    rw [hstep, div_mul_cancel hNAne, mul_one]
  have hR : (D + cx * r) * A * (ofRat 1 / (N * A)) = (D + cx * r) / N := by
    apply mul_right_cancel hNne
    rw [div_mul_cancel hNne]
    have hNAne : N * A ≠ 0 := by grind
    have hstep : (D + cx * r) * A * (ofRat 1 / (N * A)) * N =
        (D + cx * r) * ((ofRat 1 / (N * A)) * (N * A)) := by grind
    rw [hstep, div_mul_cancel hNAne, mul_one]
  rw [hL, hR] at hMul
  exact hMul

/-- **Exact-Norm Closed-Form Corollary (`[ArchimedeanField R]`, `<= std3`):**
When `sqR cu = normSqR (signedKktWitnessR xj yhHi τ)` (exact Euclidean norm), the sufficient
condition simplifies cleanly to `τ * r * cx < 2 * ⟨u(τ), xj⟩`! -/
public theorem kkt_obbt_strict_beats_col_witness_exact_R {R : Type u} [ArchimedeanField R] {m : Nat}
    (xj yhHi : Fin m → R) {τ r cx cu : R}
    (hτ : (0 : R) < τ) (hr : (0 : R) ≤ r)
    (hcxPos : (0 : R) < cx) (hcxSq : sqR cx = normSqR xj)
    (hcuNN : (0 : R) ≤ cu)
    (hInt : ∀ i : Fin m, (0 : R) ≤ xj i - τ * yhHi i)
    (hcuEq : sqR cu = normSqR (signedKktWitnessR xj yhHi τ))
    (hNonCol : sqR (dotR xj yhHi) < normSqR xj * normSqR yhHi)
    (hApos : (0 : R) < dotR (signedKktWitnessR xj yhHi τ) xj)
    (hSmallStep : τ * r * cx < ofRat 2 * dotR (signedKktWitnessR xj yhHi τ) xj) :
    let u := signedKktWitnessR xj yhHi τ
    (dotR u yhHi + cu * r) / dotR u xj < (dotR xj yhHi + cx * r) / normSqR xj := by
  let u := signedKktWitnessR xj yhHi τ
  have huEq : ∀ i : Fin m, u i = xj i - τ * yhHi i := fun i => by
    dsimp only [u]; unfold signedKktWitnessR maxR
    have := hInt i; simp [this]
  have hAeq : dotR u xj = normSqR xj - τ * dotR xj yhHi := by
    unfold dotR normSqR sqR; rw [← finSumR_mul_left, ← finSumR_sub]
    exact finSumR_congr fun i => by rw [huEq i]; grind
  have hNu : normSqR u = normSqR xj - ofRat 2 * τ * dotR xj yhHi + sqR τ * normSqR yhHi := by
    unfold normSqR dotR sqR
    rw [← finSumR_mul_left, ← finSumR_mul_left, ← finSumR_sub, ← finSumR_add]
    exact finSumR_congr fun i => by rw [huEq i]; grind
  have hDefect : sqR cu * normSqR xj - sqR (dotR u xj) =
      sqR τ * (normSqR xj * normSqR yhHi - sqR (dotR xj yhHi)) := by
    rw [hcuEq, hNu, hAeq]; unfold sqR; grind
  have hΔpos : (0 : R) < normSqR xj * normSqR yhHi - sqR (dotR xj yhHi) := by grind
  have hτΔpos : (0 : R) < τ * (normSqR xj * normSqR yhHi - sqR (dotR xj yhHi)) :=
    mul_pos hτ hΔpos
  have hCond : r * cx * (sqR cu * normSqR xj - sqR (dotR u xj)) <
      ofRat 2 * dotR u xj * (τ * (normSqR xj * normSqR yhHi - sqR (dotR xj yhHi))) := by
    rw [hDefect]
    have hm := mul_lt_mul_of_pos_right hSmallStep hτΔpos
    have hL : r * cx * (sqR τ * (normSqR xj * normSqR yhHi - sqR (dotR xj yhHi))) =
        (τ * r * cx) * (τ * (normSqR xj * normSqR yhHi - sqR (dotR xj yhHi))) := by
      unfold sqR; grind
    rw [hL]; exact hm
  exact kkt_obbt_strict_beats_col_witness_R xj yhHi hr hcxPos hcxSq hcuNN hInt
    (hcuEq ▸ le_refl _) hApos hCond

/-- **Signed KKT Witness Strictly Beats Baseline Column Witness (`ℚ`, `<= std3`):** -/
public theorem kkt_obbt_strict_beats_col_witness {m : Nat}
    (xj yhHi : RVec m) {τ r cx cu : Rat}
    (hτ : 0 < τ) (hr : 0 ≤ r)
    (hcxPos : 0 < cx) (hcxSq : ratSq cx = normSq xj)
    (hcuNN : 0 ≤ cu)
    (hInt : ∀ i : Fin m, 0 ≤ xj i - τ * yhHi i)
    (hcuEq : ratSq cu = normSq (signedKktWitness xj yhHi τ))
    (hNonCol : ratSq (dot xj yhHi) < normSq xj * normSq yhHi)
    (hApos : 0 < dot (signedKktWitness xj yhHi τ) xj)
    (hSmallStep : τ * r * cx < 2 * dot (signedKktWitness xj yhHi τ) xj) :
    let u := signedKktWitness xj yhHi τ
    (dot u yhHi + cu * r) / dot u xj < (dot xj yhHi + cx * r) / normSq xj := by
  have hwEq : signedKktWitnessR (R := Rat) xj yhHi τ = signedKktWitness xj yhHi τ :=
    funext fun i => maxR_rat_eq 0 (xj i - τ * yhHi i)
  have hR := kkt_obbt_strict_beats_col_witness_exact_R (R := Rat) xj yhHi hτ hr hcxPos hcxSq hcuNN
    hInt (by rw [hwEq]; exact hcuEq) hNonCol (by rw [hwEq]; exact hApos)
    (by rw [hwEq]; exact hSmallStep)
  rw [hwEq] at hR
  exact hR

/-- **Concrete Rational Witness Certifying Non-Vacuity (`<= std3`):**
For `m = 2`, `X_j = (4, 3)` (`‖X_j‖₂ = 5`), `yhHi = (4, -3)`, `τ = 1`, `r = 4`:
`signedKktWitness xj yhHi 1 = (0, 6)` (`‖u‖₂ = 6`) satisfies ALL hypotheses of
`kkt_obbt_strict_beats_col_witness` AND achieves `1/3 < 27/25` (strictly tighter than the baseline
column witness `X_j`) AND `1/3 < 4/3` (strictly tighter than positive-clamped `max(0, yhHi)`). -/
public theorem kkt_obbt_strict_beats_col_witness_concrete :
    let xj : RVec 2 := fun i => if i.val = 0 then 4 else 3
    let yhHi : RVec 2 := fun i => if i.val = 0 then 4 else -3
    let u := signedKktWitness xj yhHi 1
    let yhPos : RVec 2 := fun i => max 0 (yhHi i)
    (dot u yhHi + 6 * 4) / dot u xj = (1 : Rat) / 3 ∧
    (dot xj yhHi + 5 * 4) / normSq xj = (27 : Rat) / 25 ∧
    (dot u yhHi + 6 * 4) / dot u xj < (dot xj yhHi + 5 * 4) / normSq xj ∧
    (dot u yhHi + 6 * 4) / dot u xj < (dot u yhPos + 6 * 4) / dot u xj := by
  let xj : RVec 2 := fun i => if i.val = 0 then 4 else 3
  let yhHi : RVec 2 := fun i => if i.val = 0 then 4 else -3
  let u := signedKktWitness xj yhHi 1
  have hu0 : u 0 = 0 := by
    change max (0 : Rat) (4 - 1 * 4) = 0
    change (if (0 : Rat) ≤ 4 - 1 * 4 then 4 - 1 * 4 else 0) = 0; grind
  have hu1 : u 1 = 6 := by
    change max (0 : Rat) (3 - 1 * (-3)) = 6
    change (if (0 : Rat) ≤ 3 - 1 * (-3) then 3 - 1 * (-3) else 0) = 6; grind
  have hN : normSq xj = 25 := by unfold normSq ratSq; rw [finSum_fin2]; grind
  have hM : normSq yhHi = 25 := by unfold normSq ratSq; rw [finSum_fin2]; grind
  have hD : dot xj yhHi = 7 := by unfold dot; rw [finSum_fin2]; grind
  have hNu : normSq u = 36 := by unfold normSq ratSq; rw [finSum_fin2, hu0, hu1]; grind
  have hA : dot u xj = 18 := by unfold dot; rw [finSum_fin2, hu0, hu1]; grind
  have hUy : dot u yhHi = -18 := by unfold dot; rw [finSum_fin2, hu0, hu1]; grind
  have hInt : ∀ i : Fin 2, 0 ≤ xj i - 1 * yhHi i := fun i => by
    match i with
    | ⟨0, _⟩ => change (0 : Rat) ≤ 4 - 1 * 4; grind
    | ⟨1, _⟩ => change (0 : Rat) ≤ 3 - 1 * (-3); grind
  have hcxSq : ratSq (5 : Rat) = normSq xj := by rw [hN]; unfold ratSq; grind
  have hcuEq : ratSq (6 : Rat) = normSq u := by rw [hNu]; unfold ratSq; grind
  have hNonCol : ratSq (dot xj yhHi) < normSq xj * normSq yhHi := by
    rw [hD, hN, hM]; unfold ratSq; grind
  have hApos : 0 < dot u xj := by rw [hA]; grind
  have hSmall : (1 : Rat) * 4 * 5 < 2 * dot u xj := by rw [hA]; grind
  have hBeat := kkt_obbt_strict_beats_col_witness xj yhHi (by grind : (0 : Rat) < 1)
    (by grind : (0 : Rat) ≤ 4) (by grind : (0 : Rat) < 5) hcxSq (by grind : (0 : Rat) ≤ 6)
    hInt hcuEq hNonCol hApos hSmall
  have hPos := (kkt_obbt_strict_beats_pos_clamp_R (R := Rat) u yhHi
    (cu := 6) (r := 4) (dLo := dot u xj)
    (fun i => signedKktWitness_nonneg xj yhHi 1 i) hApos
    (i₀ := ⟨1, by decide⟩) (by change (0 : Rat) < u 1; rw [hu1]; grind)
    (by change (-3 : Rat) < 0; grind)).2.1
  have hyhEq : (fun i => maxR (R := Rat) 0 (yhHi i)) = fun i => max 0 (yhHi i) :=
    funext fun i => maxR_rat_eq 0 (yhHi i)
  rw [hyhEq] at hPos
  refine ⟨?_, ?_, hBeat, hPos⟩
  · change (dot u yhHi + 6 * 4) / dot u xj = 1 / 3
    rw [hUy, hA]; grind
  · change (dot xj yhHi + 5 * 4) / normSq xj = 27 / 25
    rw [hD, hN]; grind

end

/-! ## 2. Depth-Triggered Subspace PSD Curvature Lifting Quantitative Theorems -/

/-- Boolean membership test for `j` in `range(cols)`. -/
@[expose] public def inCols {m p : Nat} (cols : Fin m → Fin p) (j : Fin p) : Bool :=
  (List.finRange m).any (fun a => cols a == j)

/-- Subspace-padded `L0BwenProb (n + p) p` agreeing identically with `P` on `cols` and adding
diagonal `1 + ρMin` padding rows on coordinates outside `cols` so that subspace RSC on `cols`
becomes global `RestrictedStrongConvex` for `L0RscAndCoercive`. -/
@[expose] public def subspacePaddedL0Prob {n m p : Nat} (P : L0BwenProb n p)
    (cols : Fin m → Fin p) (ρMin : Rat) (hρ : 0 < ρMin) : L0BwenProb (n + p) p where
  X := fun t j =>
    if h : t.val < n then
      if inCols cols j then P.X ⟨t.val, h⟩ j else 0
    else
      if !inCols cols j && j.val == t.val - n then 1 + ρMin else 0
  y := fun t => if h : t.val < n then P.y ⟨t.val, h⟩ else 0
  lamPos := P.lamPos
  lamNeg := P.lamNeg
  rho := P.rho
  lo := P.lo
  hi := P.hi
  hlam := P.hlam
  hrho := P.hrho
  hbox := P.hbox
  hcurv := fun j => by
    change 0 < finSum (fun t : Fin (n + p) => ratSq _) + P.rho j
    rw [finSum_add_split]
    by_cases hin : inCols cols j = true
    · have h1 : finSum (fun i : Fin n =>
          ratSq (if h : (⟨i.val, by omega⟩ : Fin (n + p)).val < n then
            if inCols cols j then P.X ⟨i.val, h⟩ j else 0
          else if !inCols cols j && j.val == i.val - n then 1 + ρMin else 0)) = P.colSq j := by
        unfold BwenProblem.colSq normSq BwenProblem.col
        exact finSum_congr fun i => by simp [i.isLt, hin]
      have h2 : finSum (fun k : Fin p =>
          ratSq (if h : (⟨n + k.val, by omega⟩ : Fin (n + p)).val < n then
            if inCols cols j then P.X ⟨n + k.val, h⟩ j else 0
          else if !inCols cols j && j.val == (n + k.val) - n then 1 + ρMin else 0)) = 0 := by
        rw [finSum_congr (g := fun _ => (0 : Rat)) (fun k => by
          have hnot : ¬(n + k.val < n) := by omega
          simp [hnot, hin, ratSq]), finSum_zero]
      rw [h1, h2, Rat.add_zero]
      exact P.hcurv j
    · have hinf : inCols cols j = false := by
        cases h : inCols cols j with | false => rfl | true => exact absurd h hin
      have h1 : finSum (fun i : Fin n =>
          ratSq (if h : (⟨i.val, by omega⟩ : Fin (n + p)).val < n then
            if inCols cols j then P.X ⟨i.val, h⟩ j else 0
          else if !inCols cols j && j.val == i.val - n then 1 + ρMin else 0)) = 0 := by
        rw [finSum_congr (g := fun _ => (0 : Rat)) (fun i => by
          simp [i.isLt, hinf, ratSq]), finSum_zero]
      have h2 : finSum (fun k : Fin p =>
          ratSq (if h : (⟨n + k.val, by omega⟩ : Fin (n + p)).val < n then
            if inCols cols j then P.X ⟨n + k.val, h⟩ j else 0
          else if !inCols cols j && j.val == (n + k.val) - n then 1 + ρMin else 0)) =
          ratSq (1 + ρMin) := by
        rw [finSum_congr (g := fun k : Fin p => if k = j then ratSq (1 + ρMin) else 0) (fun k => by
          have hnot : ¬(n + k.val < n) := by omega
          have hsub : n + k.val - n = k.val := by omega
          by_cases hkj : k = j
          · subst hkj; simp [hnot, hinf, hsub]
          · have hbeq : (j.val == k.val) = false :=
              beq_false_of_ne (fun he => hkj (Fin.ext he.symm))
            simp [hnot, hinf, hsub, hkj, hbeq, ratSq]), finSum_ite_eq]
      rw [h1, h2, Rat.zero_add]
      have hsqPos : 0 < ratSq (1 + ρMin) := by
        unfold ratSq; exact Rat.mul_pos (by grind) (by grind)
      have hρj := P.hrho j
      grind
  lam0 := P.lam0
  hlam0 := P.hlam0
  hzero := P.hzero

private theorem inCols_eq_true_iff {m p : Nat} (cols : Fin m → Fin p) (j : Fin p) :
    inCols cols j = true ↔ ∃ a : Fin m, cols a = j := by
  unfold inCols
  rw [List.any_eq_true]
  constructor
  · rintro ⟨a, _, ha⟩; exact ⟨a, beq_iff_eq.mp ha⟩
  · rintro ⟨a, ha⟩; exact ⟨a, List.mem_finRange a, beq_iff_eq.mpr ha⟩

private theorem inCols_eq_false_iff {m p : Nat} (cols : Fin m → Fin p) (j : Fin p) :
    inCols cols j = false ↔ ∀ a : Fin m, cols a ≠ j := by
  cases h : inCols cols j with
  | true =>
    constructor
    · intro hf; cases hf
    · intro hall
      obtain ⟨a, ha⟩ := (inCols_eq_true_iff cols j).mp h
      exact absurd ha (hall a)
  | false =>
    simp only [true_iff]
    intro a ha
    have ht := (inCols_eq_true_iff cols j).mpr ⟨a, ha⟩
    rw [h] at ht; cases ht

private theorem halfConjHi_zero_zero (c_hi rho : Rat) (hρ : 0 ≤ rho) :
    halfConjHi c_hi rho 0 (some 0) = some 0 := by
  unfold halfConjHi
  by_cases hr0 : rho = 0
  · subst hr0; simp
  · have hr0b : (rho == 0) = false := beq_false_of_ne hr0
    simp only [hr0b, Bool.false_eq_true, ↓reduceIte]
    by_cases hc : c_hi ≤ rho * 0
    · simp only [hc, ↓reduceIte, Option.some.injEq]; unfold ratSq; grind
    · have hhi : rho * 0 ≤ c_hi := by grind
      simp only [hc, hhi, ↓reduceIte, Option.some.injEq]; unfold ratSq; grind

public section

/-- **Strict `ρ`-Antitonicity of `halfConjHi` (`<= std3`):**
Whenever `0 ≤ rho₁ < rho₂`, `a = 0`, `b` is `none` or `some bVal` with `0 < bVal`, and `0 < c_hi`,
increasing curvature `rho₁ < rho₂` **strictly decreases** `halfConjHi c_hi rho 0 b` (and `0 < C₂`).
-/
public theorem halfConjHi_strict_anti_mono_rho {c_hi rho₁ rho₂ C₁ C₂ : Rat} {b : Option Rat}
    (hρ1 : 0 ≤ rho₁) (hρ12 : rho₁ < rho₂)
    (hb : b = none ∨ ∃ bVal : Rat, b = some bVal ∧ 0 < bVal)
    (hc : 0 < c_hi)
    (h1 : halfConjHi c_hi rho₁ 0 b = some C₁)
    (h2 : halfConjHi c_hi rho₂ 0 b = some C₂) :
    0 < C₂ ∧ C₂ < C₁ := by
  have hr2pos : 0 < rho₂ := by grind
  have hr2ne : rho₂ ≠ 0 := Rat.ne_of_gt hr2pos
  have hr2b : (rho₂ == 0) = false := beq_false_of_ne hr2ne
  have hnotLo : ¬(c_hi ≤ rho₂ * 0) := by grind
  unfold halfConjHi at h2
  simp only [hr2b, Bool.false_eq_true, hnotLo, ↓reduceIte] at h2
  have hStrictAt : ∀ x : Rat, 0 < x → hiSat b x →
      C₂ = c_hi * x - (rho₂ / 2) * ratSq x → C₂ < C₁ := fun x hxPos hbx hEq => by
    have h1x := halfConjHi_sound hρ1 Rat.le_refl Rat.le_refl h1 x (Rat.le_of_lt hxPos) hbx
    have hsqPos : 0 < ratSq x := by unfold ratSq; exact Rat.mul_pos hxPos hxPos
    have hρDiff : 0 < (rho₂ - rho₁) / 2 := by grind
    have hgap : 0 < ((rho₂ - rho₁) / 2) * ratSq x := Rat.mul_pos hρDiff hsqPos
    rw [hEq]; grind
  have hEvalStar : c_hi * (c_hi / rho₂) - (rho₂ / 2) * ratSq (c_hi / rho₂) =
      ratSq c_hi / (2 * rho₂) := by unfold ratSq; grind
  rcases hb with rfl | ⟨bVal, rfl, hbPos⟩
  · simp only [Option.some.injEq] at h2; subst h2
    have hxPos : 0 < c_hi / rho₂ := rat_div_pos hc hr2pos
    have hC2Pos : 0 < ratSq c_hi / (2 * rho₂) :=
      rat_div_pos (by unfold ratSq; exact Rat.mul_pos hc hc) (by grind)
    exact ⟨hC2Pos, hStrictAt (c_hi / rho₂) hxPos trivial hEvalStar.symm⟩
  · by_cases hhi : rho₂ * bVal ≤ c_hi
    · simp only [hhi, ↓reduceIte, Option.some.injEq] at h2; subst h2
      have hC2Pos : 0 < c_hi * bVal - (rho₂ / 2) * ratSq bVal := by
        have hsq : 0 < (rho₂ / 2) * ratSq bVal :=
          Rat.mul_pos (by grind) (by unfold ratSq; exact Rat.mul_pos hbPos hbPos)
        have hcmp : (rho₂ / 2) * ratSq bVal ≤ c_hi * bVal - (rho₂ / 2) * ratSq bVal := by
          have hm := Rat.mul_le_mul_of_nonneg_right hhi (Rat.le_of_lt hbPos)
          unfold ratSq; grind
        grind
      exact ⟨hC2Pos, hStrictAt bVal hbPos Rat.le_refl rfl⟩
    · simp only [hhi, ↓reduceIte, Option.some.injEq] at h2; subst h2
      have hxPos : 0 < c_hi / rho₂ := rat_div_pos hc hr2pos
      have hxLe : c_hi / rho₂ ≤ bVal := (rat_div_le_iff hr2pos).mpr (by grind)
      have hC2Pos : 0 < ratSq c_hi / (2 * rho₂) :=
        rat_div_pos (by unfold ratSq; exact Rat.mul_pos hc hc) (by grind)
      exact ⟨hC2Pos, hStrictAt (c_hi / rho₂) hxPos hxLe hEvalStar.symm⟩

/-- **Strict `ρ`-Antitonicity of `coordConjHiWithRho` on Nonnegative Coordinates (`<= std3`):**
For a coordinate `j` with `P.lo j = some 0`, positive upper width (`none` or `some bVal` with
`0 < bVal`), and positive reduced gradient `0 < v_hi - P.lamPos j`, increasing `0 ≤ rho₁ < rho₂`
strictly decreases `coordConjHiWithRho P j rho v_lo v_hi`. -/
public theorem coordConjHiWithRho_strict_anti_mono_rho_nonneg (P : UnifiedProb) (j : Fin P.p)
    {rho₁ rho₂ v_lo v_hi C₁ C₂ : Rat}
    (hlo0 : P.lo j = some 0)
    (hhiPos : P.hi j = none ∨ ∃ bVal : Rat, P.hi j = some bVal ∧ 0 < bVal)
    (hρ1 : 0 ≤ rho₁) (hρ12 : rho₁ < rho₂) (hv : 0 < v_hi - P.lamPos j)
    (h1 : coordConjHiWithRho P j rho₁ v_lo v_hi = some C₁)
    (h2 : coordConjHiWithRho P j rho₂ v_lo v_hi = some C₂) :
    0 < C₂ ∧ C₂ < C₁ := by
  unfold coordConjHiWithRho at h1 h2
  dsimp only at h1 h2
  rcases hhiPos with hhi | ⟨bVal, hhi, hbPos⟩
  · rw [hlo0, hhi] at h1 h2
    simp only [Rat.le_refl, decide_true, ↓reduceIte, Rat.neg_zero] at h1 h2
    rw [halfConjHi_zero_zero _ rho₁ hρ1] at h1
    rw [halfConjHi_zero_zero _ rho₂ (by grind)] at h2
    cases hp1 : halfConjHi (v_hi - P.lamPos j) rho₁ 0 none with
    | none => simp [hp1] at h1
    | some cp1 =>
      cases hp2 : halfConjHi (v_hi - P.lamPos j) rho₂ 0 none with
      | none => simp [hp2] at h2
      | some cp2 =>
        simp only [hp1, Option.some.injEq] at h1
        simp only [hp2, Option.some.injEq] at h2
        have ⟨hcp2Pos, hcpLt⟩ :=
          halfConjHi_strict_anti_mono_rho hρ1 hρ12 (Or.inl rfl) hv hp1 hp2
        have hC1eq : C₁ = cp1 := by rw [← h1]; split <;> grind
        have hC2eq : C₂ = cp2 := by rw [← h2]; split <;> grind
        rw [hC1eq, hC2eq]; exact ⟨hcp2Pos, hcpLt⟩
  · have hbNN : 0 ≤ bVal := Rat.le_of_lt hbPos
    have hnotLe : ¬(bVal ≤ 0) := by grind
    rw [hlo0, hhi] at h1 h2
    simp only [Rat.le_refl, hbNN, hnotLe, decide_true, ↓reduceIte, Rat.neg_zero] at h1 h2
    rw [halfConjHi_zero_zero _ rho₁ hρ1] at h1
    rw [halfConjHi_zero_zero _ rho₂ (by grind)] at h2
    cases hp1 : halfConjHi (v_hi - P.lamPos j) rho₁ 0 (some bVal) with
    | none => simp [hp1] at h1
    | some cp1 =>
      cases hp2 : halfConjHi (v_hi - P.lamPos j) rho₂ 0 (some bVal) with
      | none => simp [hp2] at h2
      | some cp2 =>
        simp only [hp1, Option.some.injEq] at h1
        simp only [hp2, Option.some.injEq] at h2
        have ⟨hcp2Pos, hcpLt⟩ :=
          halfConjHi_strict_anti_mono_rho hρ1 hρ12 (Or.inr ⟨bVal, rfl, hbPos⟩) hv hp1 hp2
        have hC1eq : C₁ = cp1 := by rw [← h1]; split <;> grind
        have hC2eq : C₂ = cp2 := by rw [← h2]; split <;> grind
        rw [hC1eq, hC2eq]; exact ⟨hcp2Pos, hcpLt⟩

/-- **Strict Dual-Bound Improvement Under Certified Subspace PSD Curvature Lifting
(`[ArchimedeanField R]`, `<= std3`):**
Given a certified subspace SDD PSD split `(L, B_diag, e, rho_eff)` on sorted `cols` covering `ν`
with `P.rho (cols a) ≤ rho_eff a` for all `a` and strict lift `P.rho (cols a₀) < rho_eff a₀` on
an active coordinate `a₀` with nonnegative positive-width box and positive reduced gradient
`0 < v_hi a₀ - P.lamPos (cols a₀)`:
BOTH the unlifted (`P.rho`) and lifted (`rho_eff`) `cachedCardDualObj` bounds are sound lower bounds
for `P.l0ObjR lam0 β` at the SAME dual vector `η`, AND the lifted dual bound strictly improves:
`D_base < D_lift ≤ P.l0ObjR lam0 β`! -/
public theorem depth_psd_strict_dual_improvement_R {R : Type u} [ArchimedeanField R]
    (P : UnifiedProb) (lam0 : RVec P.p) {m K : Nat} {cols : Fin m → Fin P.p}
    (hsort : SortedCols cols)
    {ν : Fin P.p → NodeState} (hcov : SubspaceCoversAssign cols ν)
    (L e : Fin m → Fin m → Rat) (B_diag rho_eff : RVec m)
    (he : ∀ a b : Fin m,
      (subGram cols P.X a b - (if a = b then B_diag a else 0) - matMulT L a b).abs ≤ e a b)
    (heSym : ∀ a b : Fin m, e a b = e b a)
    (hrhoEff : ∀ a : Fin m, rho_eff a ≤ P.rho (cols a) + B_diag a - rowErr e a)
    (hrhoGe : ∀ a : Fin m, P.rho (cols a) ≤ rho_eff a)
    (η : RVec m) {fit_lo μ : Rat} (hμ : 0 ≤ μ)
    (hfit : fit_lo ≤ psdDualFit P.y η)
    (v_lo v_hi : RVec m)
    (hv : ∀ a : Fin m, v_lo a ≤ psdDualGrad P.X P.y cols L η a ∧
      psdDualGrad P.X P.y cols L η a ≤ v_hi a)
    (C_base C_lift : RVec P.p)
    (hCbase : ∀ a : Fin m,
      coordConjHiWithRho P (cols a) (P.rho (cols a)) (v_lo a) (v_hi a) = some (C_base (cols a)))
    (hClift : ∀ a : Fin m,
      coordConjHiWithRho P (cols a) (rho_eff a) (v_lo a) (v_hi a) = some (C_lift (cols a)))
    {a₀ : Fin m}
    (hrhoStrict : P.rho (cols a₀) < rho_eff a₀)
    (hlo0 : P.lo (cols a₀) = some 0)
    (hhiPos : P.hi (cols a₀) = none ∨ ∃ bVal : Rat, P.hi (cols a₀) = some bVal ∧ 0 < bVal)
    (hgradPos : 0 < v_hi a₀ - P.lamPos (cols a₀))
    (hAct : ν (cols a₀) = .fixed1 ∨
      (ν (cols a₀) = .undec ∧ lam0 (cols a₀) + μ < C_base (cols a₀))) :
    let D_base := cachedCardDualObj fit_lo (fun j => C_base j - lam0 j) ν K μ
    let D_lift := cachedCardDualObj fit_lo (fun j => C_lift j - lam0 j) ν K μ
    D_base < D_lift ∧
    ∀ β : Fin P.p → R, P.BoxFeasR β → ConsistentR ν β → supportSizeR β ≤ K →
      ofRat (R := R) D_base < ofRat (R := R) D_lift ∧
      ofRat (R := R) D_lift ≤ P.l0ObjR lam0 β := by
  intro D_base D_lift
  have hCle : ∀ a : Fin m, C_lift (cols a) ≤ C_base (cols a) := fun a =>
    coordConjHiWithRho_anti_mono_rho P (cols a) (P.hrho (cols a)) (hrhoGe a) (hCbase a) (hClift a)
  have hClt0 : C_lift (cols a₀) < C_base (cols a₀) :=
    (coordConjHiWithRho_strict_anti_mono_rho_nonneg P (cols a₀) hlo0 hhiPos
      (P.hrho (cols a₀)) hrhoStrict hgradPos (hCbase a₀) (hClift a₀)).2
  have hsumLt :
      finSum (fun j : Fin P.p =>
        match ν j with
        | .fixed0 => 0
        | .fixed1 => C_lift j - lam0 j
        | .undec => max 0 (C_lift j - lam0 j - μ)) <
      finSum (fun j : Fin P.p =>
        match ν j with
        | .fixed0 => 0
        | .fixed1 => C_base j - lam0 j
        | .undec => max 0 (C_base j - lam0 j - μ)) := by
    refine finSum_lt_of_le_of_lt (i₀ := cols a₀) (fun j => ?_) ?_
    · cases hs : ν j with
      | fixed0 => exact Rat.le_refl
      | fixed1 =>
        obtain ⟨a, ha⟩ := hcov j (by rw [hs]; decide)
        subst ha; have := hCle a; grind
      | undec =>
        obtain ⟨a, ha⟩ := hcov j (by rw [hs]; decide)
        subst ha; have := hCle a
        change (if (0 : Rat) ≤ C_lift (cols a) - lam0 (cols a) - μ then
            C_lift (cols a) - lam0 (cols a) - μ else 0) ≤
          if (0 : Rat) ≤ C_base (cols a) - lam0 (cols a) - μ then
            C_base (cols a) - lam0 (cols a) - μ else 0
        split <;> split <;> grind
    · rcases hAct with hf1 | ⟨hu, hsurp⟩
      · simp only [hf1]; grind
      · simp only [hu]
        change (if (0 : Rat) ≤ C_lift (cols a₀) - lam0 (cols a₀) - μ then
            C_lift (cols a₀) - lam0 (cols a₀) - μ else 0) <
          if (0 : Rat) ≤ C_base (cols a₀) - lam0 (cols a₀) - μ then
            C_base (cols a₀) - lam0 (cols a₀) - μ else 0
        split <;> split <;> grind
  have hDLt : D_base < D_lift := by
    dsimp only [D_base, D_lift]; unfold cachedCardDualObj; grind
  have hcbLift : ∀ β : Fin P.p → R, P.BoxFeasR β → (∀ j : Fin P.p, ν j = .fixed0 → β j = 0) →
      ofRat fit_lo - finSumR (fun j : Fin P.p =>
        open Classical in if β j ≠ 0 then ofRat (C_lift j) - ofRat (lam0 j) else 0) ≤
        P.l0ObjR lam0 β := by
    intro β hβ hF0
    have hsupp := (subspace_subtree_fixed0_mono_R (R := R) hcov (fun _ h => h)).2 β hF0
    have hfitR : ofRat (R := R) fit_lo ≤
        psdDualFitR (fun i => ofRat (P.y i)) (fun a => ofRat (η a)) := by
      have h := ofRat_le (R := R) hfit
      unfold psdDualFit at h; unfold psdDualFitR
      rwa [ofRat_sub, ofRat_mul, ofRat_mul, ofRat_normSq, ofRat_normSq] at h
    have hheR : ∀ a b : Fin m,
        absR (subGramR cols (fun i j => ofRat (R := R) (P.X i j)) a b -
          (if a = b then ofRat (B_diag a) else 0) -
          matMulTR (fun i j => ofRat (L i j)) a b) ≤ ofRat (e a b) := fun a b => by
      have h := ofRat_le (R := R) (he a b)
      have hG : subGramR cols (fun i j => ofRat (R := R) (P.X i j)) a b =
          ofRat (subGram cols P.X a b) := by
        unfold subGramR subGram; rw [ofRat_finSum]
        exact finSumR_congr fun i => (ofRat_mul _ _).symm
      have hM : matMulTR (fun i j => ofRat (R := R) (L i j)) a b = ofRat (matMulT L a b) := by
        unfold matMulTR matMulT; rw [ofRat_finSum]
        exact finSumR_congr fun k => (ofRat_mul _ _).symm
      have hB : (if a = b then ofRat (R := R) (B_diag a) else 0) =
          ofRat (if a = b then B_diag a else 0) := by split <;> simp [ofRat_zero]
      rw [hG, hM, hB, ← ofRat_sub, ← ofRat_sub, ← ofRat_abs]; exact h
    have hrhoR : ∀ a : Fin m, ofRat (R := R) (rho_eff a) ≤
        ofRat (P.rho (cols a)) + ofRat (B_diag a) - rowErrR (fun i j => ofRat (e i j)) a := by
      intro a
      have h := ofRat_le (R := R) (hrhoEff a)
      have hrow : rowErrR (fun i j => ofRat (R := R) (e i j)) a = ofRat (rowErr e a) := by
        unfold rowErrR rowErr; rw [ofRat_finSum]
      rw [hrow, ← ofRat_add, ← ofRat_sub]; exact h
    have hCR : ∀ a : Fin m, ∀ z : R, loSatR (P.lo (cols a)) z → hiSatR (P.hi (cols a)) z →
        psdDualGradR (fun i j => ofRat (P.X i j)) (fun i => ofRat (P.y i)) cols
            (fun i j => ofRat (L i j)) (fun k => ofRat (η k)) a * z ≤
          penCoordWithRhoR (ofRat (P.lamPos (cols a))) (ofRat (P.lamNeg (cols a)))
            (ofRat (rho_eff a)) z + ofRat (C_lift (cols a)) := by
      intro a z hlo hhi
      have hgradEq : psdDualGradR (fun i j => ofRat (R := R) (P.X i j))
          (fun i => ofRat (P.y i)) cols (fun i j => ofRat (L i j)) (fun k => ofRat (η k)) a =
          ofRat (psdDualGrad P.X P.y cols L η a) := by
        unfold psdDualGradR psdDualGrad subXtyR subXty matVecMR matVecM
        rw [ofRat_sub, ofRat_finSum, ofRat_finSum]
        congr 1 <;> exact finSumR_congr fun _ => (ofRat_mul _ _).symm
      rw [hgradEq]
      exact coordConjHiWithRho_sound_R P (cols a) (Rat.le_trans (P.hrho (cols a)) (hrhoGe a))
        (ofRat_le (hv a).1) (ofRat_le (hv a).2) (hClift a) z hlo hhi
    exact l0_depth_psd_dual_lb_R P lam0 hsort (fun i j => ofRat (L i j))
      (fun i j => ofRat (e i j)) (fun a => ofRat (B_diag a)) (fun a => ofRat (rho_eff a))
      hheR (fun a b => congrArg ofRat (heSym a b)) hrhoR (fun a => ofRat (η a))
      (fun j => ofRat (C_lift j)) hfitR hCR hβ hsupp
  have hwd := (l0_depth_psd_card_dual_and_screen_R (R := R) P lam0 (ν := ν) (K := K) C_lift hμ
    hcbLift).1
  exact ⟨hDLt, fun β hβ hcons hcard => ⟨ofRat_lt hDLt, hwd β hβ hcons hcard⟩⟩

/-- **Strict Dual-Bound Improvement Under Certified Subspace PSD Curvature Lifting
(`ℚ`, `<= std3`):** -/
public theorem depth_psd_strict_dual_improvement
    (P : UnifiedProb) (lam0 : RVec P.p) {m K : Nat} {cols : Fin m → Fin P.p}
    (hsort : SortedCols cols)
    {ν : Fin P.p → NodeState} (hcov : SubspaceCoversAssign cols ν)
    (L e : Fin m → Fin m → Rat) (B_diag rho_eff : RVec m)
    (he : ∀ a b : Fin m,
      (subGram cols P.X a b - (if a = b then B_diag a else 0) - matMulT L a b).abs ≤ e a b)
    (heSym : ∀ a b : Fin m, e a b = e b a)
    (hrhoEff : ∀ a : Fin m, rho_eff a ≤ P.rho (cols a) + B_diag a - rowErr e a)
    (hrhoGe : ∀ a : Fin m, P.rho (cols a) ≤ rho_eff a)
    (η : RVec m) {fit_lo μ : Rat} (hμ : 0 ≤ μ)
    (hfit : fit_lo ≤ psdDualFit P.y η)
    (v_lo v_hi : RVec m)
    (hv : ∀ a : Fin m, v_lo a ≤ psdDualGrad P.X P.y cols L η a ∧
      psdDualGrad P.X P.y cols L η a ≤ v_hi a)
    (C_base C_lift : RVec P.p)
    (hCbase : ∀ a : Fin m,
      coordConjHiWithRho P (cols a) (P.rho (cols a)) (v_lo a) (v_hi a) = some (C_base (cols a)))
    (hClift : ∀ a : Fin m,
      coordConjHiWithRho P (cols a) (rho_eff a) (v_lo a) (v_hi a) = some (C_lift (cols a)))
    {a₀ : Fin m}
    (hrhoStrict : P.rho (cols a₀) < rho_eff a₀)
    (hlo0 : P.lo (cols a₀) = some 0)
    (hhiPos : P.hi (cols a₀) = none ∨ ∃ bVal : Rat, P.hi (cols a₀) = some bVal ∧ 0 < bVal)
    (hgradPos : 0 < v_hi a₀ - P.lamPos (cols a₀))
    (hAct : ν (cols a₀) = .fixed1 ∨
      (ν (cols a₀) = .undec ∧ lam0 (cols a₀) + μ < C_base (cols a₀))) :
    let D_base := cachedCardDualObj fit_lo (fun j => C_base j - lam0 j) ν K μ
    let D_lift := cachedCardDualObj fit_lo (fun j => C_lift j - lam0 j) ν K μ
    D_base < D_lift ∧
    ∀ β : RVec P.p, P.BoxFeas β → Consistent ν β → supportCount β ≤ K →
      D_base < D_lift ∧ D_lift ≤ unifiedL0ObjSpec P lam0 β := by
  have hR := depth_psd_strict_dual_improvement_R (R := Rat) (K := K) P lam0 hsort hcov L e
    B_diag rho_eff he heSym hrhoEff hrhoGe η hμ hfit v_lo v_hi hv C_base C_lift hCbase hClift
    hrhoStrict hlo0 hhiPos hgradPos hAct
  refine ⟨hR.1, fun β hβ hcons hcard => ?_⟩
  have hsz : supportSizeR (R := Rat) β = supportCount β :=
    L0BwenProb.supportSizeR_ofRat (R := Rat) β
  have h2 := hR.2 β ((P.boxFeasR_ofRat_iff (R := Rat) β).mpr hβ) hcons (hsz ▸ hcard)
  rw [unifiedL0ObjSpec_eq_l0ObjR_rat]
  exact h2

/-- **Certified Subspace PSD Split Implies Subspace Restricted Strong Convexity
(`[ArchimedeanField R]`, `<= std3`):**
If a certified SDD PSD split `(L, B_diag, e, rho_eff)` on sorted `cols` satisfies
`ρ'_min ≤ rho_eff a` for all `a : Fin m`, then for EVERY `v : Fin p → R` supported on `cols`:
1. `ρ'_min * ‖v‖₂² ≤ ‖X v‖₂² + ∑_j ρ_j v_j²`, and
2. when `∀ a, ρ (cols a) = 0` (pure best-subset), `ρ'_min * ‖v‖₂² ≤ ‖X v‖₂²`! -/
public theorem depth_psd_implies_subspace_rsc_R {R : Type u} [ArchimedeanField R] {n m p : Nat}
    {cols : Fin m → Fin p} (hsort : SortedCols cols)
    (X : Fin n → Fin p → R) (rho : Fin p → R)
    (L e : Fin m → Fin m → R) (B_diag rho_eff : Fin m → R) {ρMin : R}
    (he : ∀ a b : Fin m,
      absR (subGramR cols X a b - (if a = b then B_diag a else 0) - matMulTR L a b) ≤ e a b)
    (heSym : ∀ a b : Fin m, e a b = e b a)
    (hrhoEff : ∀ a : Fin m, rho_eff a ≤ rho (cols a) + B_diag a - rowErrR e a)
    (hρMin : ∀ a : Fin m, ρMin ≤ rho_eff a) :
    (∀ v : Fin p → R, SupportedOnColsR cols v →
      ρMin * normSqR v ≤
        normSqR (fun i => finSumR (fun j : Fin p => X i j * v j)) +
          finSumR (fun j : Fin p => rho j * sqR (v j))) ∧
    ((∀ a : Fin m, rho (cols a) = 0) →
      ∀ v : Fin p → R, SupportedOnColsR cols v →
        ρMin * normSqR v ≤ normSqR (fun i => finSumR (fun j : Fin p => X i j * v j))) := by
  have hquad : ∀ v : Fin p → R, SupportedOnColsR cols v →
      finSumR (fun a : Fin m => finSumR (fun b : Fin m =>
        subGramR cols X a b * v (cols a) * v (cols b))) =
      normSqR (fun i => finSumR (fun j : Fin p => X i j * v j)) := by
    intro v hsupp
    have h0 := subspace_res_normSq_zero_leakage_R hsort X (fun _ => (0 : R)) hsupp
    have hnsL : normSqR (fun i => (0 : R) - finSumR (fun j : Fin p => X i j * v j)) =
        normSqR (fun i => finSumR (fun j : Fin p => X i j * v j)) := by
      unfold normSqR sqR; exact finSumR_congr fun i => by grind
    have hns0 : normSqR (fun (_ : Fin n) => (0 : R)) = 0 := by
      unfold normSqR sqR
      rw [finSumR_congr (g := fun _ => (0 : R)) (fun _ => mul_zero 0), finSumR_zero]
    have hdot0 : dotR (subXtyR cols X (fun _ => (0 : R))) (subVecR cols v) = 0 := by
      unfold dotR subXtyR
      rw [finSumR_congr (g := fun _ => (0 : R)) (fun a => by
        rw [finSumR_congr (g := fun _ => (0 : R)) (fun i => mul_zero _), finSumR_zero, zero_mul]),
        finSumR_zero]
    rw [hnsL, hns0, hdot0] at h0
    grind
  have hmain : ∀ v : Fin p → R, SupportedOnColsR cols v →
      ρMin * normSqR v ≤
        normSqR (fun i => finSumR (fun j : Fin p => X i j * v j)) +
          finSumR (fun j : Fin p => rho j * sqR (v j)) := by
    intro v hsupp
    have hpsd := sdd_psd_split_quad_ge_R cols (subGramR cols X) L e B_diag rho_eff rho
      he heSym hrhoEff (subVecR cols v)
    have hLnn : (0 : R) ≤ normSqR (matTVecR L (subVecR cols v)) := normSqR_nonneg _
    have hvNorm : normSqR v = finSumR (fun a : Fin m => sqR (v (cols a))) :=
      finSumR_eq_subSum_of_supp (sortedCols_injective hsort) (fun j => sqR (v j))
        fun j hj => by rw [hsupp j hj]; unfold sqR; exact mul_zero 0
    have hrhoSum : finSumR (fun j : Fin p => rho j * sqR (v j)) =
        finSumR (fun a : Fin m => rho (cols a) * sqR (v (cols a))) :=
      finSumR_eq_subSum_of_supp (sortedCols_injective hsort) (fun j => rho j * sqR (v j))
        fun j hj => by rw [hsupp j hj]; unfold sqR; rw [mul_zero, mul_zero]
    have hminLe : ρMin * normSqR v ≤ finSumR (fun a : Fin m => rho_eff a * sqR (v (cols a))) := by
      rw [hvNorm, ← finSumR_mul_left]
      exact finSumR_le fun a => mul_le_mul_of_nonneg_right (hρMin a) (sq_nonneg _)
    dsimp only [subVecR] at hpsd
    rw [hquad v hsupp, ← hrhoSum] at hpsd
    grind
  refine ⟨hmain, fun hρ0 v hsupp => ?_⟩
  have hz : finSumR (fun j : Fin p => rho j * sqR (v j)) = 0 := by
    rw [finSumR_eq_subSum_of_supp (sortedCols_injective hsort) (fun j => rho j * sqR (v j))
      (fun j hj => by rw [hsupp j hj]; unfold sqR; rw [mul_zero, mul_zero]),
      finSumR_congr (g := fun _ => (0 : R)) (fun a => by rw [hρ0 a, zero_mul]), finSumR_zero]
  have h := hmain v hsupp
  rw [hz, add_zero] at h
  exact h

/-- **Certified Subspace PSD Split Implies Subspace Restricted Strong Convexity
(`ℚ`, `<= std3`):** -/
public theorem depth_psd_implies_subspace_rsc {n m p : Nat}
    {cols : Fin m → Fin p} (hsort : SortedCols cols)
    (X : Fin n → Fin p → Rat) (rho : RVec p)
    (L e : Fin m → Fin m → Rat) (B_diag rho_eff : RVec m) {ρMin : Rat}
    (he : ∀ a b : Fin m,
      (subGram cols X a b - (if a = b then B_diag a else 0) - matMulT L a b).abs ≤ e a b)
    (heSym : ∀ a b : Fin m, e a b = e b a)
    (hrhoEff : ∀ a : Fin m, rho_eff a ≤ rho (cols a) + B_diag a - rowErr e a)
    (hρMin : ∀ a : Fin m, ρMin ≤ rho_eff a) :
    (∀ v : RVec p, SupportedOnCols cols v →
      ρMin * normSq v ≤
        normSq (fun i => finSum (fun j : Fin p => X i j * v j)) +
          finSum (fun j : Fin p => rho j * ratSq (v j))) ∧
    ((∀ a : Fin m, rho (cols a) = 0) →
      ∀ v : RVec p, SupportedOnCols cols v →
        ρMin * normSq v ≤ normSq (fun i => finSum (fun j : Fin p => X i j * v j))) :=
  depth_psd_implies_subspace_rsc_R (R := Rat) hsort X rho L e B_diag rho_eff
    (fun a b => by
      have habs : absR (R := Rat)
          (subGramR cols X a b - (if a = b then B_diag a else 0) - matMulTR L a b) =
          (subGram cols X a b - (if a = b then B_diag a else 0) - matMulT L a b).abs :=
        (ofRat_abs (R := Rat) _).symm
      rw [habs]; exact he a b) heSym hrhoEff hρMin

/-- **Subspace-Padded Problem Satisfies Global `RestrictedStrongConvex` (`<= std3`):**
For a `ρ = 0` subspace PSD split with `0 < ρMin ≤ rho_eff a`, `subspacePaddedL0Prob P cols ρMin`
satisfies `L0RscAndCoercive.RestrictedStrongConvex` for ANY cardinality cap `K`. -/
public theorem depth_psd_subspacePadded_rsc {n m p K : Nat} (P : L0BwenProb n p)
    {cols : Fin m → Fin p} (hsort : SortedCols cols)
    (L e : Fin m → Fin m → Rat) (B_diag rho_eff : RVec m) {ρMin : Rat}
    (hρPos : 0 < ρMin) (hρZero : ∀ a : Fin m, P.rho (cols a) = 0)
    (he : ∀ a b : Fin m,
      (subGram cols P.X a b - (if a = b then B_diag a else 0) - matMulT L a b).abs ≤ e a b)
    (heSym : ∀ a b : Fin m, e a b = e b a)
    (hrhoEff : ∀ a : Fin m, rho_eff a ≤ P.rho (cols a) + B_diag a - rowErr e a)
    (hρMin : ∀ a : Fin m, ρMin ≤ rho_eff a) :
    RestrictedStrongConvex (subspacePaddedL0Prob P cols ρMin hρPos) K ρMin := by
  have hSub := (depth_psd_implies_subspace_rsc hsort P.X P.rho L e B_diag rho_eff
    he heSym hrhoEff hρMin).2 hρZero
  refine ⟨hρPos, fun _ _ v _ => ?_⟩
  let vIn : RVec p := fun j => if inCols cols j then v j else 0
  let vOut : RVec p := fun j => if inCols cols j then 0 else v j
  have hvInSupp : SupportedOnCols cols vIn := fun j hj => by
    dsimp only [vIn]; rw [(inCols_eq_false_iff cols j).mpr hj]; rfl
  have hvNorm : normSq v = normSq vIn + normSq vOut := by
    unfold normSq; rw [← finSum_add]
    exact finSum_congr fun j => by
      dsimp only [vIn, vOut]; cases inCols cols j <;> simp [ratSq] <;> grind
  have hMv : normSq ((subspacePaddedL0Prob P cols ρMin hρPos).matVec v) =
      normSq (P.matVec vIn) + ratSq (1 + ρMin) * normSq vOut := by
    unfold normSq BwenProblem.matVec
    rw [finSum_add_split]
    congr 1
    · refine finSum_congr fun i => ?_
      dsimp only [subspacePaddedL0Prob]
      congr 1; refine finSum_congr fun j => ?_
      dsimp only [vIn]
      simp only [i.isLt, ↓reduceDIte]
      cases inCols cols j <;> simp
    · rw [← finSum_mul_left]
      refine finSum_congr fun k => ?_
      dsimp only [subspacePaddedL0Prob]
      have hnot : ¬(n + k.val < n) := by omega
      have hsub : n + k.val - n = k.val := by omega
      have hrow : finSum (fun j : Fin p =>
          (if h : (⟨n + k.val, by omega⟩ : Fin (n + p)).val < n then
            if inCols cols j then P.X ⟨n + k.val, h⟩ j else 0
          else if !inCols cols j && j.val == (n + k.val) - n then 1 + ρMin else 0) * v j) =
          (1 + ρMin) * vOut k := by
        rw [finSum_congr (g := fun j : Fin p => if j = k then (1 + ρMin) * vOut k else 0)
          (fun j => by
            simp only [hnot, ↓reduceDIte, hsub]
            dsimp only [vOut]
            by_cases hjk : j = k
            · subst hjk; cases inCols cols j <;> simp
            · have hbeq : (j.val == k.val) = false :=
                beq_false_of_ne (fun he => hjk (Fin.ext he))
              simp [hjk, hbeq]), finSum_ite_eq]
      rw [hrow]; unfold ratSq; grind
  have h1 := hSub vIn hvInSupp
  have hpadGe : ρMin ≤ ratSq (1 + ρMin) := by
    unfold ratSq
    have hsq : 0 ≤ ρMin * ρMin := Rat.mul_nonneg (Rat.le_of_lt hρPos) (Rat.le_of_lt hρPos)
    grind
  have h2 := Rat.mul_le_mul_of_nonneg_right hpadGe (normSq_nonneg vOut)
  rw [hvNorm, hMv, Rat.mul_add]
  exact Rat.le_trans (Rat.add_le_add_right.mpr h1) (Rat.add_le_add_left.mpr h2)

private theorem subspacePadded_eq_on_supp {n m p : Nat} (P : L0BwenProb n p)
    (cols : Fin m → Fin p) (ρMin : Rat) (hρ : 0 < ρMin)
    {β : RVec p} (hsupp : SupportedOnCols cols β) :
    (∀ i : Fin n, (subspacePaddedL0Prob P cols ρMin hρ).res β ⟨i.val, by omega⟩ = P.res β i) ∧
    (∀ k : Fin p, (subspacePaddedL0Prob P cols ρMin hρ).res β ⟨n + k.val, by omega⟩ = 0) ∧
    normSq ((subspacePaddedL0Prob P cols ρMin hρ).res β) = normSq (P.res β) ∧
    (subspacePaddedL0Prob P cols ρMin hρ).obj β = P.obj β ∧
    (subspacePaddedL0Prob P cols ρMin hρ).primalL0Obj β = P.primalL0Obj β := by
  have htop : ∀ i : Fin n,
      (subspacePaddedL0Prob P cols ρMin hρ).res β ⟨i.val, by omega⟩ = P.res β i := fun i => by
    unfold BwenProblem.res vecSub BwenProblem.matVec
    dsimp only [subspacePaddedL0Prob]
    simp only [i.isLt, ↓reduceDIte]
    congr 1; refine finSum_congr fun j => ?_
    cases hin : inCols cols j with
    | true => simp
    | false =>
      have hz := hsupp j ((inCols_eq_false_iff cols j).mp hin)
      simp [hz]
  have hbot : ∀ k : Fin p,
      (subspacePaddedL0Prob P cols ρMin hρ).res β ⟨n + k.val, by omega⟩ = 0 := fun k => by
    unfold BwenProblem.res vecSub BwenProblem.matVec
    dsimp only [subspacePaddedL0Prob]
    have hnot : ¬(n + k.val < n) := by omega
    have hsub : n + k.val - n = k.val := by omega
    simp only [hnot, ↓reduceDIte, hsub]
    have hz : finSum (fun j : Fin p =>
        (if (!inCols cols j && (j.val == k.val)) = true then 1 + ρMin else 0) * β j) = 0 := by
      rw [finSum_congr (g := fun _ => (0 : Rat)) (fun j => by
        cases hin : inCols cols j with
        | true => simp
        | false =>
          have hβz := hsupp j ((inCols_eq_false_iff cols j).mp hin)
          simp [hβz]), finSum_zero]
    rw [hz]; grind
  have hns : normSq ((subspacePaddedL0Prob P cols ρMin hρ).res β) = normSq (P.res β) := by
    unfold normSq
    rw [finSum_add_split]
    have h1 : finSum (fun i : Fin n =>
        ratSq ((subspacePaddedL0Prob P cols ρMin hρ).res β ⟨i.val, by omega⟩)) =
        finSum (fun i : Fin n => ratSq (P.res β i)) :=
      finSum_congr fun i => by rw [htop i]
    have h2 : finSum (fun k : Fin p =>
        ratSq ((subspacePaddedL0Prob P cols ρMin hρ).res β ⟨n + k.val, by omega⟩)) = 0 := by
      rw [finSum_congr (g := fun _ => (0 : Rat))
        (fun k => by rw [hbot k]; unfold ratSq; exact Rat.mul_zero 0), finSum_zero]
    rw [h1, h2, Rat.add_zero]
  have hobj : (subspacePaddedL0Prob P cols ρMin hρ).obj β = P.obj β := by
    unfold BwenProblem.obj; rw [hns]; rfl
  have hl0 : (subspacePaddedL0Prob P cols ρMin hρ).primalL0Obj β = P.primalL0Obj β := by
    unfold L0BwenProb.primalL0Obj; rw [hns]; rfl
  exact ⟨htop, hbot, hns, hobj, hl0⟩

private theorem subspacePadded_leaf_bridge {n m p : Nat} (P : L0BwenProb n p)
    {cols : Fin m → Fin p} (ρMin : Rat) (hρ : 0 < ρMin)
    {a : Fin p → NodeState} (hcovA : SubspaceCoversAssign cols a) (hleaf : ∀ j, a j ≠ .undec) :
    (∀ β : RVec p,
      (leafBwenProb (subspacePaddedL0Prob P cols ρMin hρ) a).BoxFeas β ↔
        (leafBwenProb P a).BoxFeas β) ∧
    (∀ β : RVec p, (leafBwenProb P a).BoxFeas β →
      SupportedOnCols cols β ∧
      (leafBwenProb (subspacePaddedL0Prob P cols ρMin hρ) a).obj β =
        (leafBwenProb P a).obj β ∧
      (subspacePaddedL0Prob P cols ρMin hρ).primalL0Obj β = P.primalL0Obj β) ∧
    (∀ j : Fin p, a j = .fixed1 → (subspacePaddedL0Prob P cols ρMin hρ).colSq j = P.colSq j) ∧
    (∀ β : RVec p, (leafBwenProb P a).BoxFeas β →
      (subspacePaddedL0Prob P cols ρMin hρ).nodeDualObj a
          ((leafBwenProb (subspacePaddedL0Prob P cols ρMin hρ) a).res β) =
        P.nodeDualObj a ((leafBwenProb P a).res β)) ∧
    (∀ (w : RVec p), SupportedOn (leafSupportMask a) w → ∀ j : Fin p,
      (leafBwenProb (subspacePaddedL0Prob P cols ρMin hρ) a).coordTarget w j =
        (leafBwenProb P a).coordTarget w j) := by
  have hBox : ∀ β : RVec p,
      (leafBwenProb (subspacePaddedL0Prob P cols ρMin hρ) a).BoxFeas β ↔
        (leafBwenProb P a).BoxFeas β :=
    fun _ => Iff.rfl
  have hSuppOfMask : ∀ w : RVec p, SupportedOn (leafSupportMask a) w → SupportedOnCols cols w := by
    intro w hw j hj
    have h0 : a j = .fixed0 := by
      by_cases h : a j = .fixed0
      · exact h
      · rcases hcovA j h with ⟨c, hc⟩; exact False.elim (hj c hc)
    exact hw j (by unfold leafSupportMask; rw [h0]; rfl)
  have hObj : ∀ β : RVec p, (leafBwenProb P a).BoxFeas β →
      SupportedOnCols cols β ∧
      (leafBwenProb (subspacePaddedL0Prob P cols ρMin hρ) a).obj β =
        (leafBwenProb P a).obj β ∧
      (subspacePaddedL0Prob P cols ρMin hρ).primalL0Obj β = P.primalL0Obj β := by
    intro β hβ
    have hsupp := hSuppOfMask β (leafBoxFeas_supportedOn P a hleaf hβ)
    have hpeq := subspacePadded_eq_on_supp P cols ρMin hρ hsupp
    exact ⟨hsupp, hpeq.2.2.2.1, hpeq.2.2.2.2⟩
  have hColSq : ∀ j : Fin p, a j = .fixed1 →
      (subspacePaddedL0Prob P cols ρMin hρ).colSq j = P.colSq j := by
    intro j hj
    obtain ⟨c, hc⟩ := hcovA j (by rw [hj]; decide)
    have hin : inCols cols j = true := (inCols_eq_true_iff cols j).mpr ⟨c, hc⟩
    unfold BwenProblem.colSq normSq BwenProblem.col
    rw [finSum_add_split]
    have h1 : finSum (fun i : Fin n =>
        ratSq ((subspacePaddedL0Prob P cols ρMin hρ).X ⟨i.val, by omega⟩ j)) =
        finSum (fun i : Fin n => ratSq (P.X i j)) :=
      finSum_congr fun i => by dsimp only [subspacePaddedL0Prob]; simp [i.isLt, hin]
    have h2 : finSum (fun k : Fin p =>
        ratSq ((subspacePaddedL0Prob P cols ρMin hρ).X ⟨n + k.val, by omega⟩ j)) = 0 := by
      rw [finSum_congr (g := fun _ => (0 : Rat)) (fun k => by
        dsimp only [subspacePaddedL0Prob]
        have hnot : ¬(n + k.val < n) := by omega
        simp [hnot, hin, ratSq]), finSum_zero]
    rw [h1, h2, Rat.add_zero]
  have hDual : ∀ β : RVec p, (leafBwenProb P a).BoxFeas β →
      (subspacePaddedL0Prob P cols ρMin hρ).nodeDualObj a
          ((leafBwenProb (subspacePaddedL0Prob P cols ρMin hρ) a).res β) =
        P.nodeDualObj a ((leafBwenProb P a).res β) := by
    intro β hβ
    have hsupp := hSuppOfMask β (leafBoxFeas_supportedOn P a hleaf hβ)
    have ⟨htop, _, hns, _, _⟩ := subspacePadded_eq_on_supp P cols ρMin hρ hsupp
    unfold L0BwenProb.nodeDualObj
    have hdot : dot (subspacePaddedL0Prob P cols ρMin hρ).y
          ((leafBwenProb (subspacePaddedL0Prob P cols ρMin hρ) a).res β) =
        dot P.y ((leafBwenProb P a).res β) := by
      unfold dot
      rw [finSum_add_split]
      have h1 : finSum (fun i : Fin n =>
          (subspacePaddedL0Prob P cols ρMin hρ).y ⟨i.val, by omega⟩ *
            (leafBwenProb (subspacePaddedL0Prob P cols ρMin hρ) a).res β ⟨i.val, by omega⟩) =
          finSum (fun i : Fin n => P.y i * (leafBwenProb P a).res β i) :=
        finSum_congr fun i => by
          change (if h : i.val < n then P.y ⟨i.val, h⟩ else 0) * _ = _
          simp only [i.isLt, ↓reduceDIte]
          exact congrArg (P.y i * ·) (htop i)
      have h2 : finSum (fun k : Fin p =>
          (subspacePaddedL0Prob P cols ρMin hρ).y ⟨n + k.val, by omega⟩ *
            (leafBwenProb (subspacePaddedL0Prob P cols ρMin hρ) a).res β ⟨n + k.val, by omega⟩) =
          0 := by
        rw [finSum_congr (g := fun _ => (0 : Rat)) (fun k => by
          change (if h : n + k.val < n then P.y ⟨n + k.val, h⟩ else 0) * _ = 0
          have hnot : ¬(n + k.val < n) := by omega
          simp [hnot]), finSum_zero]
      rw [h1, h2, Rat.add_zero]
    have hconj :
        finSum (fun j => (subspacePaddedL0Prob P cols ρMin hρ).nodeConjCoord j (a j)
          ((subspacePaddedL0Prob P cols ρMin hρ).xtVec
            ((leafBwenProb (subspacePaddedL0Prob P cols ρMin hρ) a).res β) j)) =
        finSum (fun j => P.nodeConjCoord j (a j) (P.xtVec ((leafBwenProb P a).res β) j)) := by
      refine finSum_congr fun j => ?_
      cases ha : a j with
      | undec => exact absurd ha (hleaf j)
      | fixed0 => rfl
      | fixed1 =>
        obtain ⟨c, hc⟩ := hcovA j (by rw [ha]; decide)
        have hin : inCols cols j = true := (inCols_eq_true_iff cols j).mpr ⟨c, hc⟩
        have hxt : (subspacePaddedL0Prob P cols ρMin hρ).xtVec
              ((leafBwenProb (subspacePaddedL0Prob P cols ρMin hρ) a).res β) j =
            P.xtVec ((leafBwenProb P a).res β) j := by
          unfold BwenProblem.xtVec dot BwenProblem.col
          rw [finSum_add_split]
          have h1 : finSum (fun i : Fin n =>
              (subspacePaddedL0Prob P cols ρMin hρ).X ⟨i.val, by omega⟩ j *
                (leafBwenProb (subspacePaddedL0Prob P cols ρMin hρ) a).res β ⟨i.val, by omega⟩) =
              finSum (fun i : Fin n => P.X i j * (leafBwenProb P a).res β i) :=
            finSum_congr fun i => by
              change (if h : i.val < n then
                if inCols cols j then P.X ⟨i.val, h⟩ j else 0 else _) * _ = _
              simp only [i.isLt, hin, ↓reduceDIte, ↓reduceIte]
              exact congrArg (P.X i j * ·) (htop i)
          have h2 : finSum (fun k : Fin p =>
              (subspacePaddedL0Prob P cols ρMin hρ).X ⟨n + k.val, by omega⟩ j *
                (leafBwenProb (subspacePaddedL0Prob P cols ρMin hρ) a).res β
                  ⟨n + k.val, by omega⟩) = 0 := by
            rw [finSum_congr (g := fun _ => (0 : Rat)) (fun k => by
              change (if h : n + k.val < n then _ else
                if !inCols cols j && j.val == (n + k.val) - n then 1 + ρMin else 0) * _ = 0
              have hnot : ¬(n + k.val < n) := by omega
              simp [hnot, hin]), finSum_zero]
          rw [h1, h2, Rat.add_zero]
        rw [hxt]; rfl
    have hns' : normSq ((leafBwenProb (subspacePaddedL0Prob P cols ρMin hρ) a).res β) =
        normSq ((leafBwenProb P a).res β) := hns
    rw [hdot, hns', hconj]
  have hTarget : ∀ (w : RVec p), SupportedOn (leafSupportMask a) w → ∀ j : Fin p,
      (leafBwenProb (subspacePaddedL0Prob P cols ρMin hρ) a).coordTarget w j =
        (leafBwenProb P a).coordTarget w j := by
    intro w hw j
    have hsupp := hSuppOfMask w hw
    have ⟨htop, _, _, _, _⟩ := subspacePadded_eq_on_supp P cols ρMin hρ hsupp
    cases ha : a j with
    | undec => exact absurd ha (hleaf j)
    | fixed0 =>
      have h1 := (leafBwenProb (subspacePaddedL0Prob P cols ρMin hρ) a).coordTarget_boxFeas w j
      have h2 := (leafBwenProb P a).coordTarget_boxFeas w j
      have hlo1 : (leafBwenProb (subspacePaddedL0Prob P cols ρMin hρ) a).lo j = 0 := by
        unfold leafBwenProb; simp [ha]
      have hhi1 : (leafBwenProb (subspacePaddedL0Prob P cols ρMin hρ) a).hi j = 0 := by
        unfold leafBwenProb; simp [ha]
      have hlo2 : (leafBwenProb P a).lo j = 0 := by unfold leafBwenProb; simp [ha]
      have hhi2 : (leafBwenProb P a).hi j = 0 := by unfold leafBwenProb; simp [ha]
      rw [hlo1, hhi1] at h1; rw [hlo2, hhi2] at h2
      rw [Rat.le_antisymm h1.2 h1.1, Rat.le_antisymm h2.2 h2.1]
    | fixed1 =>
      obtain ⟨c, hc⟩ := hcovA j (by rw [ha]; decide)
      have hin : inCols cols j = true := (inCols_eq_true_iff cols j).mpr ⟨c, hc⟩
      have hcol : (leafBwenProb (subspacePaddedL0Prob P cols ρMin hρ) a).colSq j =
          (leafBwenProb P a).colSq j := hColSq j ha
      have hcorr : (leafBwenProb (subspacePaddedL0Prob P cols ρMin hρ) a).corr w j =
          (leafBwenProb P a).corr w j := by
        unfold BwenProblem.corr dot BwenProblem.col
        rw [finSum_add_split]
        have h1 : finSum (fun i : Fin n =>
            (leafBwenProb (subspacePaddedL0Prob P cols ρMin hρ) a).X ⟨i.val, by omega⟩ j *
              (leafBwenProb (subspacePaddedL0Prob P cols ρMin hρ) a).res w ⟨i.val, by omega⟩) =
            finSum (fun i : Fin n => (leafBwenProb P a).X i j * (leafBwenProb P a).res w i) :=
          finSum_congr fun i => by
            change (if h : i.val < n then
              if inCols cols j then P.X ⟨i.val, h⟩ j else 0 else _) * _ = _
            simp only [i.isLt, hin, ↓reduceDIte, ↓reduceIte]
            exact congrArg (P.X i j * ·) (htop i)
        have h2 : finSum (fun k : Fin p =>
            (leafBwenProb (subspacePaddedL0Prob P cols ρMin hρ) a).X ⟨n + k.val, by omega⟩ j *
              (leafBwenProb (subspacePaddedL0Prob P cols ρMin hρ) a).res w
                ⟨n + k.val, by omega⟩) = 0 := by
          rw [finSum_congr (g := fun _ => (0 : Rat)) (fun k => by
            change (if h : n + k.val < n then _ else
              if !inCols cols j && j.val == (n + k.val) - n then 1 + ρMin else 0) * _ = 0
            have hnot : ¬(n + k.val < n) := by omega
            simp [hnot, hin]), finSum_zero]
        rw [h1, h2, Rat.add_zero]
      unfold BwenProblem.coordTarget BwenProblem.curv
      rw [hcol, hcorr]; rfl
  exact ⟨hBox, hObj, hColSq, hDual, hTarget⟩

/-- **Subspace PSD Lifting Certifies Leaf Strong Convexity, Quadratic Growth, Cyclic-CD
Contraction, & Geometric `O(log(1/ε))` Leaf Convergence at `ρ = 0` (`<= std3`):**
On a `ρ = 0` pure best-subset subproblem rooted at `assign_u` covered by sorted `cols : Fin m →
Fin p`, a certified subspace SDD PSD split `(L, B_diag, e, rho_eff)` with uniform positive lifted
curvature `0 < ρMin ≤ rho_eff a` certifies ALL FOUR `L0RscAndCoercive` properties on EVERY
descendant leaf `a` (`∀ j, assign_u j = .fixed0 → a j = .fixed0`, `nodeFixed1Count a ≤ K`):
1. **`ρMin`-Strong Convexity** on leaf-feasible combinations (`l0_rsc_leaf_strongly_convex`),
2. **Quadratic Growth** `(ρMin / 2) * ‖β - β*‖₂² ≤ f_a(β) - f_a(β*)`
   (`l0_rsc_leaf_quadratic_growth`),
3. **Geometric Cyclic-CD Contraction** with factor `q_rsc = rscCycleFactorQ K ρMin L_max < 1`
   (`l0_rsc_ccd_cycle_contraction`), and
4. **Logarithmic `O(log(H0 / tol))` Dual-Gap Closure**: any orbit satisfying the geometric decay
   hits `P.primalL0Obj (orbit T) - P.nodeDualObj a ((leafBwenProb P a).res (orbit T)) ≤ tol` in
   `T ≥ rscLogIterBound K ρMin L_max H0 (((3 / 4) * tol) / (3 + 4 * D_S * F_S / tol))` sweeps
   (`l0_rsc_ccd_log_iters_hit` & `l0_rsc_leaf_ccd_dual_gap_closes`)! -/
public theorem depth_psd_zero_rho_leaf_geom_convergence {n m p K : Nat} (P : L0BwenProb n p)
    (hlamNN : ∀ j, 0 ≤ P.lamPos j ∧ 0 ≤ P.lamNeg j)
    {cols : Fin m → Fin p} (hsort : SortedCols cols)
    {assign_u a : Fin p → NodeState}
    (hcov : SubspaceCoversAssign cols assign_u)
    (hmono : ∀ j : Fin p, assign_u j = .fixed0 → a j = .fixed0)
    (hleaf : ∀ j : Fin p, a j ≠ .undec) (hcard : nodeFixed1Count a ≤ K)
    (L e : Fin m → Fin m → Rat) (B_diag rho_eff : RVec m) {ρMin : Rat}
    (hρPos : 0 < ρMin) (hρZero : ∀ c : Fin m, P.rho (cols c) = 0)
    (he : ∀ c d : Fin m,
      (subGram cols P.X c d - (if c = d then B_diag c else 0) - matMulT L c d).abs ≤ e c d)
    (heSym : ∀ c d : Fin m, e c d = e d c)
    (hrhoEff : ∀ c : Fin m, rho_eff c ≤ P.rho (cols c) + B_diag c - rowErr e c)
    (hρMin : ∀ c : Fin m, ρMin ≤ rho_eff c) :
    (∀ {β₁ β₂ : RVec p} {t : Rat},
      (leafBwenProb P a).BoxFeas β₁ → (leafBwenProb P a).BoxFeas β₂ → 0 ≤ t → t ≤ 1 →
      let βt : RVec p := fun j => (1 - t) * β₁ j + t * β₂ j
      SupportedOn (leafSupportMask a) βt ∧
      P.obj βt ≤ (1 - t) * P.obj β₁ + t * P.obj β₂ -
        (ρMin / 2) * t * (1 - t) * normSq (vecSub β₁ β₂)) ∧
    (∀ {β βstar : RVec p},
      (leafBwenProb P a).BoxFeas β → (leafBwenProb P a).BoxFeas βstar →
      (∀ γ, (leafBwenProb P a).BoxFeas γ →
        (leafBwenProb P a).obj βstar ≤ (leafBwenProb P a).obj γ) →
      (ρMin / 2) * normSq (vecSub β βstar) ≤
        (leafBwenProb P a).obj β - (leafBwenProb P a).obj βstar) ∧
    (∀ {L_max E_w E_path : Rat} {steps : List (ApproxStep p)} {β0 βstar : RVec p}
      (before : Fin p → RVec p),
      0 ≤ L_max →
      (∀ j : Fin p, leafSupportMask a j = true → P.colSq j ≤ L_max) →
      (steps.map ApproxStep.coord).Nodup →
      (leafBwenProb P a).BoxFeas β0 →
      (leafBwenProb P a).BoxFeas (approxCycle steps β0) →
      (leafBwenProb P a).BoxFeas βstar →
      (∀ j : Fin p, leafSupportMask a j = true →
        SupportedOn (leafSupportMask a) (before j)) →
      (∀ j : Fin p, leafSupportMask a j = true →
        ∃ pre suf st, steps = pre ++ st :: suf ∧ st.coord = j ∧ before j = approxCycle pre β0) →
      ((leafBwenProb P a).obj (approxCycle steps β0) -
        (leafBwenProb P a).obj (fun j => (leafBwenProb P a).coordTarget (before j) j) ≤ E_w) →
      (actualStepSq steps β0 ≤
        (4 / ρMin) * ((leafBwenProb P a).obj β0 - (leafBwenProb P a).obj (approxCycle steps β0)) +
          E_path) →
      let B_a := leafBwenProb P a; let final := approxCycle steps β0
      let w : RVec p := fun j => B_a.coordTarget (before j) j
      let Δ2 := normSq (vecSub final w); let c := rscCycleRatioC K ρMin L_max
      let q := rscCycleFactorQ K ρMin L_max
      let E_cyc := (E_w + ((K : Rat) * (K : Rat) * ratSq L_max / ρMin) * (E_path + 4 * Δ2)) /
        (1 + c)
      B_a.obj final - B_a.obj βstar ≤ q * (B_a.obj β0 - B_a.obj βstar) + E_cyc) ∧
    (∀ {T : Nat} {L_max H0 tol : Rat} {βstar : RVec p} (orbit : Nat → RVec p),
      0 ≤ H0 → 0 < tol →
      (leafBwenProb P a).BoxFeas βstar →
      (∀ γ, (leafBwenProb P a).BoxFeas γ →
        (leafBwenProb P a).obj βstar ≤ (leafBwenProb P a).obj γ) →
      (leafBwenProb P a).BoxFeas (orbit T) →
      ((leafBwenProb P a).obj (orbit T) - (leafBwenProb P a).obj βstar ≤
        ratPow (rscCycleFactorQ K ρMin L_max) T * H0) →
      (let D_S := (leafBwenProb P a).boxDiamSq
       let F_S := finSum (fun j : Fin p => if a j = .fixed1 then P.colSq j else 0)
       rscLogIterBound K ρMin L_max H0 (((3 / 4) * tol) / (3 + 4 * D_S * F_S / tol)) ≤ T) →
      P.primalL0Obj (orbit T) - P.nodeDualObj a ((leafBwenProb P a).res (orbit T)) ≤ tol) := by
  have hcovA := (subspace_subtree_fixed0_mono hcov hmono).1
  have hrsc : RestrictedStrongConvex (subspacePaddedL0Prob P cols ρMin hρPos) K ρMin :=
    depth_psd_subspacePadded_rsc P hsort L e B_diag rho_eff hρPos hρZero he heSym hrhoEff hρMin
  have ⟨hBox, hObj, hColSq, hDual, hTarget⟩ :=
    subspacePadded_leaf_bridge P ρMin hρPos hcovA hleaf
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro β₁ β₂ t hβ1 hβ2 ht0 ht1
    have hS1 := leafBoxFeas_supportedOn P a hleaf hβ1
    have hS2 := leafBoxFeas_supportedOn P a hleaf hβ2
    have hsc := l0_rsc_leaf_strongly_convex (subspacePaddedL0Prob P cols ρMin hρPos)
      hlamNN hrsc hcard hS1 hS2 ht0 ht1
    have hβtFeas : (leafBwenProb P a).BoxFeas (fun j => (1 - t) * β₁ j + t * β₂ j) := fun j => by
      have ⟨h1l, h1u⟩ := hβ1 j; have ⟨h2l, h2u⟩ := hβ2 j
      constructor
      · have m1 := Rat.mul_le_mul_of_nonneg_left h1l (by grind : 0 ≤ 1 - t)
        have m2 := Rat.mul_le_mul_of_nonneg_left h2l ht0
        grind
      · have m1 := Rat.mul_le_mul_of_nonneg_left h1u (by grind : 0 ≤ 1 - t)
        have m2 := Rat.mul_le_mul_of_nonneg_left h2u ht0
        grind
    have he1 : (subspacePaddedL0Prob P cols ρMin hρPos).obj β₁ = P.obj β₁ := (hObj β₁ hβ1).2.1
    have he2 : (subspacePaddedL0Prob P cols ρMin hρPos).obj β₂ = P.obj β₂ := (hObj β₂ hβ2).2.1
    have het : (subspacePaddedL0Prob P cols ρMin hρPos).obj
        (fun j => (1 - t) * β₁ j + t * β₂ j) = P.obj (fun j => (1 - t) * β₁ j + t * β₂ j) :=
      (hObj _ hβtFeas).2.1
    have hsc2 := hsc.2
    rw [he1, he2, het] at hsc2
    exact ⟨hsc.1, hsc2⟩
  · intro β βstar hβ hstar hmin
    have hminPs : ∀ γ, (leafBwenProb (subspacePaddedL0Prob P cols ρMin hρPos) a).BoxFeas γ →
        (leafBwenProb (subspacePaddedL0Prob P cols ρMin hρPos) a).obj βstar ≤
          (leafBwenProb (subspacePaddedL0Prob P cols ρMin hρPos) a).obj γ := fun γ hγ => by
      have hγP := (hBox γ).mp hγ
      rw [(hObj βstar hstar).2.1, (hObj γ hγP).2.1]; exact hmin γ hγP
    have hqg := l0_rsc_leaf_quadratic_growth (subspacePaddedL0Prob P cols ρMin hρPos) hrsc a
      hleaf hcard ((hBox β).mpr hβ) ((hBox βstar).mpr hstar) hminPs
    rwa [(hObj β hβ).2.1, (hObj βstar hstar).2.1] at hqg
  · intro L_max E_w E_path steps β0 βstar before hLnn hL hnodup hβ0 hFin hstar
      hbeforeS hbefore hEw hPath
    have hLPs : ∀ j : Fin p, leafSupportMask a j = true →
        (subspacePaddedL0Prob P cols ρMin hρPos).colSq j ≤ L_max := fun j hj => by
      have hj1 : a j = .fixed1 := beq_iff_eq.mp hj
      rw [hColSq j hj1]; exact hL j hj
    have hwEq :
        (fun j : Fin p => (leafBwenProb (subspacePaddedL0Prob P cols ρMin hρPos) a).coordTarget
          (before j) j) =
        (fun j : Fin p => (leafBwenProb P a).coordTarget (before j) j) := funext fun j => by
      cases ha : a j with
      | undec => exact absurd ha (hleaf j)
      | fixed0 =>
        have h1 := (leafBwenProb (subspacePaddedL0Prob P cols ρMin hρPos) a).coordTarget_boxFeas
          (before j) j
        have h2 := (leafBwenProb P a).coordTarget_boxFeas (before j) j
        have hlo1 : (leafBwenProb (subspacePaddedL0Prob P cols ρMin hρPos) a).lo j = 0 := by
          unfold leafBwenProb; simp [ha]
        have hhi1 : (leafBwenProb (subspacePaddedL0Prob P cols ρMin hρPos) a).hi j = 0 := by
          unfold leafBwenProb; simp [ha]
        have hlo2 : (leafBwenProb P a).lo j = 0 := by unfold leafBwenProb; simp [ha]
        have hhi2 : (leafBwenProb P a).hi j = 0 := by unfold leafBwenProb; simp [ha]
        rw [hlo1, hhi1] at h1; rw [hlo2, hhi2] at h2
        rw [Rat.le_antisymm h1.2 h1.1, Rat.le_antisymm h2.2 h2.1]
      | fixed1 =>
        exact hTarget (before j) (hbeforeS j (by unfold leafSupportMask; rw [ha]; rfl)) j
    have hwFeas : (leafBwenProb P a).BoxFeas
        (fun j => (leafBwenProb P a).coordTarget (before j) j) :=
      fun j => (leafBwenProb P a).coordTarget_boxFeas (before j) j
    have hEwPs :
        (leafBwenProb (subspacePaddedL0Prob P cols ρMin hρPos) a).obj (approxCycle steps β0) -
        (leafBwenProb (subspacePaddedL0Prob P cols ρMin hρPos) a).obj
          (fun j => (leafBwenProb (subspacePaddedL0Prob P cols ρMin hρPos) a).coordTarget
            (before j) j) ≤ E_w := by
      rw [hwEq, (hObj _ hFin).2.1, (hObj _ hwFeas).2.1]; exact hEw
    have hPathPs : actualStepSq steps β0 ≤
        (4 / ρMin) * ((leafBwenProb (subspacePaddedL0Prob P cols ρMin hρPos) a).obj β0 -
          (leafBwenProb (subspacePaddedL0Prob P cols ρMin hρPos) a).obj (approxCycle steps β0)) +
          E_path := by
      rw [(hObj β0 hβ0).2.1, (hObj _ hFin).2.1]; exact hPath
    have hcc := l0_rsc_ccd_cycle_contraction (subspacePaddedL0Prob P cols ρMin hρPos) hrsc hLnn a
      hleaf hcard hLPs hnodup ((hBox βstar).mpr hstar) before hbeforeS hbefore hEwPs hPathPs
    dsimp only at hcc ⊢
    rw [hwEq, (hObj _ hFin).2.1, (hObj βstar hstar).2.1, (hObj β0 hβ0).2.1] at hcc
    exact hcc
  · intro T L_max H0 tol βstar orbit hH0 htol hstar hmin hOrb hConv hT
    have hminPs : ∀ γ, (leafBwenProb (subspacePaddedL0Prob P cols ρMin hρPos) a).BoxFeas γ →
        (leafBwenProb (subspacePaddedL0Prob P cols ρMin hρPos) a).obj βstar ≤
          (leafBwenProb (subspacePaddedL0Prob P cols ρMin hρPos) a).obj γ := fun γ hγ => by
      have hγP := (hBox γ).mp hγ
      rw [(hObj βstar hstar).2.1, (hObj γ hγP).2.1]; exact hmin γ hγP
    have hConvPs :
        (leafBwenProb (subspacePaddedL0Prob P cols ρMin hρPos) a).obj (orbit T) -
          (leafBwenProb (subspacePaddedL0Prob P cols ρMin hρPos) a).obj βstar ≤
        ratPow (rscCycleFactorQ K ρMin L_max) T * H0 := by
      rw [(hObj _ hOrb).2.1, (hObj βstar hstar).2.1]; exact hConv
    have hFSeq :
        finSum (fun j : Fin p =>
          if a j = .fixed1 then (subspacePaddedL0Prob P cols ρMin hρPos).colSq j else 0) =
        finSum (fun j : Fin p => if a j = .fixed1 then P.colSq j else 0) :=
      finSum_congr fun j => by
        by_cases h1 : a j = .fixed1
        · simp only [h1, ↓reduceIte]; exact hColSq j h1
        · simp [h1]
    have hTPs :
        rscLogIterBound K ρMin L_max H0
          (((3 / 4) * tol) /
            (3 + 4 * (leafBwenProb (subspacePaddedL0Prob P cols ρMin hρPos) a).boxDiamSq *
              finSum (fun j : Fin p =>
                if a j = .fixed1 then (subspacePaddedL0Prob P cols ρMin hρPos).colSq j else 0) /
              tol)) ≤ T := by
      rw [hFSeq]; exact hT
    have hclose := l0_rsc_leaf_ccd_dual_gap_closes (K := K) (T := T)
      (subspacePaddedL0Prob P cols ρMin hρPos) hρPos hH0 htol a hleaf orbit
      ((hBox βstar).mpr hstar) hminPs ((hBox _).mpr hOrb) hConvPs hTPs
    rw [(hObj _ hOrb).2.2, hDual _ hOrb] at hclose
    exact hclose

end

/-! ## 3. Strict `<= std3` Compile-Time Axiom Guards -/

#assert_std3 rat_max_zero_nonneg
#assert_std3 bwen_conjCoord_mono_hi
#assert_std3 halfConjHi_mono_b
#assert_std3 halfConjHi_anti_mono_a
#assert_std3 coordConjHiWithRho_mono_hi
#assert_std3 kkt_obbt_iter_monotone
#assert_std3 unified_kkt_obbt_iter_monotone
#assert_std3 kkt_obbt_strict_beats_pos_clamp_R
#assert_std3 kkt_obbt_strict_beats_pos_clamp
#assert_std3 kkt_obbt_strict_beats_col_witness_R
#assert_std3 kkt_obbt_strict_beats_col_witness_exact_R
#assert_std3 kkt_obbt_strict_beats_col_witness
#assert_std3 kkt_obbt_strict_beats_col_witness_concrete
#assert_std3 halfConjHi_strict_anti_mono_rho
#assert_std3 coordConjHiWithRho_strict_anti_mono_rho_nonneg
#assert_std3 depth_psd_strict_dual_improvement_R
#assert_std3 depth_psd_strict_dual_improvement
#assert_std3 depth_psd_implies_subspace_rsc_R
#assert_std3 depth_psd_implies_subspace_rsc
#assert_std3 depth_psd_subspacePadded_rsc
#assert_std3 depth_psd_zero_rho_leaf_geom_convergence

end LeanQbe.T.Examples.NumOpt.Spec
