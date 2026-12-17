/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.Convex.BwenConvergence
public import LeanQbe.T.Examples.NumOpt.Spec.Wire
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Spec.CoerciveSublevel`: Automatic Coercive Sublevel-Box Theory (`<= std3`)

Pure Tier-0 (`Init`-only, `0` Mathlib, `<= std3`) automatic sublevel-box invariants and
`BwenBoxRegime` constructors for unconstrained and wide-box `LASSO` (`λ_min > 0, ρ = 0`) and
`Elastic Net` / `Ridge` (`ρ_min > 0`):

1. **Unconstrained Objective & Bridges (`bwenUnconstrainedObj`):**
   Exact equality with `BwenProblem.obj` and with `UnifiedProb.unifiedObj` whenever all blocks
   are `.bwen` (in particular whenever `decodeProbWords pws = some P` and `P.ng = 0`).
2. **Automatic Coercive Sublevel-Box Invariants:**
   Let `F_0 = F(0) = ½ ‖y‖₂²`. For ANY `β` in the coercive sublevel set `F(β) ≤ F_0 + δ`:
   - **L1-coercive (`λ_min > 0`):** `‖β‖₁ ≤ (½ ‖y‖₂² + δ) / λ_min` and
     `‖β‖_∞ ≤ (½ ‖y‖₂² + δ) / λ_min` (for `δ = 0`: `‖β‖_∞ ≤ ‖y‖₂² / (2 λ_min)`).
   - **L2-coercive (`ρ_min > 0`):** `‖β‖₂² ≤ (‖y‖₂² + 2δ) / ρ_min` and hence
     `‖β‖_∞ ≤ M` for any `M ≥ 0` with `(‖y‖₂² + 2δ) / ρ_min ≤ M²` (including the computable
     ceiling `coerciveL2SqrtCeil ((‖y‖₂² + 2δ) / ρ_min)`).
   - **Optimum Membership & Wide-Box Equivalence:** Any unconstrained global minimizer `β*` lies
     in the exact `δ = 0` coercive box `[-M_sub, M_sub]^p`; hence any box `[lo, hi]^p` containing
     `[-M_sub, M_sub]^p` (including `±∞`) preserves the unconstrained optimum and `0`-start.
   - **Stage-2 Trajectory Invariance:** Safeguarded start (`F(β_0) ≤ F(0)`) + monotone CCD steps
     (`F(β_{k+1}) ≤ F(β_k) + δ_k`) keep every iterate inside the coercive sublevel box, and wide
     box `coordTarget` agrees identically with coercive-box `coordTarget` inside the sublevel set.
3. **Automatic `BwenBoxRegime` & Budget Discharge:**
   `coerciveEnetRegime` (`ρ_min > 0`) and `coerciveLassoRegime` (`ρ = 0, c_min > 0`) build full
   `BwenBoxRegime` witnesses directly from simple scalar bounds on `‖X‖`, `‖y‖`, `λ`, and `ρ`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Spec

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩

private theorem r_lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h2 (Rat.le_trans h h1)

private theorem r_lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h1 (Rat.le_trans h2 h)

private theorem r_add_le {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr h1) (Rat.add_le_add_left.mpr h2)

private theorem r_add_nn {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := r_add_le ha hb; rwa [Rat.zero_add] at h

private theorem r_le_add_of_nn_left {a b : Rat} (ha : 0 ≤ a) : b ≤ a + b := by
  have h := Rat.add_le_add_right (c := b).mpr ha; rwa [Rat.zero_add] at h

private theorem r_le_add_of_nn_right {a b : Rat} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := Rat.add_le_add_left (c := a).mpr hb; rwa [Rat.add_zero] at h

private theorem r_sub_le {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact r_add_le h1 (Rat.neg_le_neg h2)

private theorem r_neg_nonneg {a : Rat} (h : a ≤ 0) : 0 ≤ -a := by
  have h1 := Rat.neg_le_neg h; rwa [Rat.neg_zero] at h1

private theorem r_two_eq : (2 : Rat) = 1 + 1 := by
  change ((2 : Nat) : Rat) = ((1 : Nat) : Rat) + ((1 : Nat) : Rat); rw [← Rat.natCast_add]

private theorem r_div_zero_num (b : Rat) : (0 : Rat) / b = 0 := by
  rw [Rat.div_def, Rat.zero_mul]

/-! ## 1. Unconstrained Tier-1 Objective & Exact Bridges -/

/-- Unconstrained Tier-1 (`BWEN`) objective
`F(β) = ½ ‖y - X β‖₂² + ∑_j (λ⁺_j β_j⁺ + λ⁻_j β_j⁻ + (ρ_j / 2) β_j²)`. -/
@[expose] public def bwenUnconstrainedObj {m n : Nat} (X : Fin m → Fin n → Rat) (y : RVec m)
    (lamPos lamNeg rho : RVec n) (β : RVec n) : Rat :=
  (1 / 2) * normSq (vecSub y (fun i => finSum fun j => X i j * β j)) +
  finSum fun j =>
    lamPos j * ratPosPart (β j) + lamNeg j * ratNegPart (β j) + (rho j / 2) * ratSq (β j)

/-- Tight computable integer-ceiling square-root bound `⌈√q⌉` over `Nat.sqrt` (`<= std3`):
satisfies `0 ≤ coerciveL2SqrtCeil q` and `q ≤ ratSq (coerciveL2SqrtCeil q)`. -/
@[expose] public def coerciveL2SqrtCeil (q : Rat) : Rat :=
  if q ≤ 0 then 0 else ((Nat.sqrt (ratCeilNat q) + 1 : Nat) : Rat)

public section

theorem coerciveL2SqrtCeil_nonneg (q : Rat) : 0 ≤ coerciveL2SqrtCeil q := by
  unfold coerciveL2SqrtCeil
  split
  · exact Rat.le_refl
  · exact Rat.natCast_nonneg

theorem le_ratSq_coerciveL2SqrtCeil (q : Rat) : q ≤ ratSq (coerciveL2SqrtCeil q) := by
  unfold coerciveL2SqrtCeil
  by_cases hq : q ≤ 0
  · simp only [hq, ↓reduceIte]; unfold ratSq; rwa [Rat.mul_zero]
  · simp only [hq, ↓reduceIte]
    have hceil : q ≤ (ratCeilNat q : Rat) := rat_le_ratCeilNat q
    have hsqrt : ratCeilNat q < (Nat.sqrt (ratCeilNat q) + 1) * (Nat.sqrt (ratCeilNat q) + 1) :=
      Nat.lt_succ_sqrt (ratCeilNat q)
    have hcast : (ratCeilNat q : Rat) <
        (((Nat.sqrt (ratCeilNat q) + 1 : Nat) : Rat) *
          ((Nat.sqrt (ratCeilNat q) + 1 : Nat) : Rat)) := by
      have hc := Rat.natCast_lt_natCast.mpr hsqrt
      rwa [Rat.natCast_mul] at hc
    unfold ratSq; exact Rat.le_trans hceil (Rat.le_of_lt hcast)

theorem bwenProblem_obj_eq_unconstrained {m n : Nat} (B : BwenProblem m n) (β : RVec n) :
    B.obj β = bwenUnconstrainedObj B.X B.y B.lamPos B.lamNeg B.rho β := rfl

theorem unifiedObj_eq_unconstrained_of_hbwen (P : UnifiedProb)
    (hbwen : ∀ g : Fin P.effNg, P.gKind g = .bwen ∨ P.gWeight g = 0)
    (β : RVec P.p) (s : Fin P.effNg → Rat) :
    P.unifiedObj β s = bwenUnconstrainedObj P.X P.y P.lamPos P.lamNeg P.rho β := by
  unfold UnifiedProb.unifiedObj bwenUnconstrainedObj
  have hpen : finSum (fun g : Fin P.effNg => P.blockPen g β (s g)) =
      finSum (fun j : Fin P.p => P.penCoord j (β j)) := by
    rw [← finSum_rangeSum_partition P.gPtr P.hgPtr0 P.hgPtrLast P.hgPtrMono
      (fun j => P.penCoord j (β j))]
    refine finSum_congr fun g => ?_
    unfold UnifiedProb.blockPen
    rcases hbwen g with hk | hw
    · rw [hk]; rfl
    · cases P.gKind g
      · rfl
      · dsimp only [UnifiedProb.g0, UnifiedProb.g1]
        rw [hw, r_div_zero_num, Rat.zero_mul, Rat.add_zero]
      · dsimp only [UnifiedProb.g0, UnifiedProb.g1]
        rw [hw, Rat.zero_mul, Rat.add_zero]
  rw [hpen]; rfl

theorem decodeProbWords_ng0_bwen {pws : List (BitVec 64)} {P : UnifiedProb}
    (hdec : decodeProbWords pws = some P) (hng0 : P.ng = 0) :
    ∀ g : Fin P.effNg, P.gKind g = .bwen := by
  unfold decodeProbWords at hdec
  by_cases hlen : pws.length < 8
  · simp [hlen] at hdec
  · simp only [hlen, ↓reduceIte] at hdec
    split at hdec
    · unfold buildUnifiedProbFromValidated at hdec
      dsimp only at hdec
      split at hdec
      · simp only [Option.some.injEq] at hdec
        subst hdec
        intro g
        dsimp only [UnifiedProb.effNg] at hng0 g ⊢
        change (probGKindOpt pws (pws.getD 4 0#64).toNat _ ⟨g.val, g.isLt⟩).getD .bwen = .bwen
        unfold probGKindOpt
        rw [ite_eq_left (beq_iff_eq.mpr hng0)]
        rfl
      · simp at hdec
    · simp at hdec

theorem bwenUnconstrainedObj_zero {m n : Nat} (X : Fin m → Fin n → Rat) (y : RVec m)
    (lamPos lamNeg rho : RVec n) :
    bwenUnconstrainedObj X y lamPos lamNeg rho (fun _ => 0) = (1 / 2) * normSq y := by
  unfold bwenUnconstrainedObj vecSub
  have hres : (fun i : Fin m => y i - finSum fun j : Fin n => X i j * 0) = y := by
    funext i
    have hz : finSum (fun j : Fin n => X i j * (0 : Rat)) = 0 := by
      rw [finSum_congr (g := fun _ => (0 : Rat)) (fun j => Rat.mul_zero _), finSum_zero]
    rw [hz, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
  have hpen : finSum (fun j : Fin n =>
      lamPos j * ratPosPart 0 + lamNeg j * ratNegPart 0 + (rho j / 2) * ratSq 0) = 0 := by
    have hp0 : ratPosPart 0 = 0 := by unfold ratPosPart; simp
    have hn0 : ratNegPart 0 = 0 := by unfold ratNegPart; simp
    have hsq0 : ratSq 0 = 0 := by unfold ratSq; exact Rat.mul_zero 0
    rw [finSum_congr (g := fun _ => (0 : Rat)) (fun j => by
      rw [hp0, hn0, hsq0, Rat.mul_zero, Rat.mul_zero, Rat.mul_zero, Rat.add_zero, Rat.add_zero]),
      finSum_zero]
  rw [hres, hpen, Rat.add_zero]

theorem bwenUnconstrainedObj_nonneg {m n : Nat} (X : Fin m → Fin n → Rat) (y : RVec m)
    (lamPos lamNeg rho : RVec n)
    (hlam : ∀ j, 0 ≤ lamPos j ∧ 0 ≤ lamNeg j) (hrho : ∀ j, 0 ≤ rho j) (β : RVec n) :
    0 ≤ bwenUnconstrainedObj X y lamPos lamNeg rho β := by
  unfold bwenUnconstrainedObj
  have hfit : 0 ≤ (1 / 2) * normSq (vecSub y (fun i => finSum fun j => X i j * β j)) :=
    Rat.mul_nonneg (rat_div_nonneg (by decide : (0 : Rat) ≤ 1) (by decide : (0 : Rat) < 2))
      (normSq_nonneg _)
  have hpen : 0 ≤ finSum fun j =>
      lamPos j * ratPosPart (β j) + lamNeg j * ratNegPart (β j) + (rho j / 2) * ratSq (β j) := by
    refine finSum_nonneg fun j => ?_
    have h1 := Rat.mul_nonneg (hlam j).1 (rat_posPart_nonneg (β j))
    have h2 := Rat.mul_nonneg (hlam j).2 (rat_negPart_nonneg (β j))
    have h3 := Rat.mul_nonneg (rat_div_nonneg (hrho j) (by decide : (0 : Rat) < 2))
      (ratSq_nonneg (β j))
    exact r_add_nn (r_add_nn h1 h2) h3
  exact r_add_nn hfit hpen

/-! ## 2. Automatic Coercive Sublevel-Box Invariants (`L1` & `L2`) -/

/-- **L1-Coercive Sublevel-Set `ℓ₁` Bound (`<= std3`):**
If `∀ j, λ_min ≤ λ⁺_j ∧ λ_min ≤ λ⁻_j` with `λ_min > 0` and `ρ_j ≥ 0`, then ANY `β` in the
sublevel set `F(β) ≤ ½‖y‖₂² + δ` satisfies `‖β‖₁ ≤ (½‖y‖₂² + δ) / λ_min`. -/
public theorem l1_coercive_sublevel_l1Norm_le {m n : Nat}
    (X : Fin m → Fin n → Rat) (y : RVec m) (lamPos lamNeg rho : RVec n)
    {lamMin delta : Rat} (hlamPos : 0 < lamMin)
    (hlam : ∀ j, lamMin ≤ lamPos j ∧ lamMin ≤ lamNeg j) (hrho : ∀ j, 0 ≤ rho j)
    {β : RVec n}
    (hsub : bwenUnconstrainedObj X y lamPos lamNeg rho β ≤ (1 / 2) * normSq y + delta) :
    l1Norm β ≤ ((1 / 2) * normSq y + delta) / lamMin := by
  have hfit : 0 ≤ (1 / 2) * normSq (vecSub y (fun i => finSum fun j => X i j * β j)) :=
    Rat.mul_nonneg (rat_div_nonneg (by decide : (0 : Rat) ≤ 1) (by decide : (0 : Rat) < 2))
      (normSq_nonneg _)
  have hl1 : lamMin * l1Norm β ≤ finSum (fun j =>
      lamPos j * ratPosPart (β j) + lamNeg j * ratNegPart (β j) + (rho j / 2) * ratSq (β j)) := by
    unfold l1Norm
    rw [← finSum_mul_left]
    refine finSum_le fun j => ?_
    have h1 := Rat.mul_le_mul_of_nonneg_right (hlam j).1 (rat_posPart_nonneg (β j))
    have h2 := Rat.mul_le_mul_of_nonneg_right (hlam j).2 (rat_negPart_nonneg (β j))
    have h3 := Rat.mul_nonneg (rat_div_nonneg (hrho j) (by decide : (0 : Rat) < 2))
      (ratSq_nonneg (β j))
    rw [← rat_posPart_add_negPart (β j), Rat.mul_add]
    exact Rat.le_trans (r_add_le h1 h2) (r_le_add_of_nn_right h3)
  unfold bwenUnconstrainedObj at hsub
  rw [rat_le_div_iff hlamPos, Rat.mul_comm]
  exact Rat.le_trans hl1 (Rat.le_trans (r_le_add_of_nn_left hfit) hsub)

/-- **L1-Coercive Sublevel-Box `ℓ_∞` Bound (`<= std3`):**
Under `λ_min > 0`, `F(β) ≤ ½‖y‖₂² + δ` implies `∀ j, |β_j| ≤ (½‖y‖₂² + δ) / λ_min`. -/
public theorem l1_coercive_sublevel_linf_le {m n : Nat}
    (X : Fin m → Fin n → Rat) (y : RVec m) (lamPos lamNeg rho : RVec n)
    {lamMin delta : Rat} (hlamPos : 0 < lamMin)
    (hlam : ∀ j, lamMin ≤ lamPos j ∧ lamMin ≤ lamNeg j) (hrho : ∀ j, 0 ≤ rho j)
    {β : RVec n}
    (hsub : bwenUnconstrainedObj X y lamPos lamNeg rho β ≤ (1 / 2) * normSq y + delta) :
    ∀ j : Fin n, (β j).abs ≤ ((1 / 2) * normSq y + delta) / lamMin := by
  have hl1 := l1_coercive_sublevel_l1Norm_le X y lamPos lamNeg rho hlamPos hlam hrho hsub
  intro j
  have hsingle : (β j).abs ≤ l1Norm β :=
    finSum_le_of_nonneg_single (fun k => rat_abs_nonneg (β k)) j
  exact Rat.le_trans hsingle hl1

/-- Exact `δ = 0` L1-coercive box bound: `F(β) ≤ F(0) → ∀ j, |β_j| ≤ ‖y‖₂² / (2 λ_min)`. -/
public theorem l1_coercive_sublevel_zero_linf_le {m n : Nat}
    (X : Fin m → Fin n → Rat) (y : RVec m) (lamPos lamNeg rho : RVec n)
    {lamMin : Rat} (hlamPos : 0 < lamMin)
    (hlam : ∀ j, lamMin ≤ lamPos j ∧ lamMin ≤ lamNeg j) (hrho : ∀ j, 0 ≤ rho j)
    {β : RVec n}
    (hsub : bwenUnconstrainedObj X y lamPos lamNeg rho β ≤ (1 / 2) * normSq y) :
    ∀ j : Fin n, (β j).abs ≤ normSq y / (2 * lamMin) := by
  have hsub' : bwenUnconstrainedObj X y lamPos lamNeg rho β ≤ (1 / 2) * normSq y + 0 := by
    rwa [Rat.add_zero]
  have hlinf := l1_coercive_sublevel_linf_le X y lamPos lamNeg rho hlamPos hlam hrho hsub'
  have heq : ((1 / 2) * normSq y + 0) / lamMin = normSq y / (2 * lamMin) := by
    rw [Rat.add_zero, Rat.div_def, Rat.div_def, Rat.div_def, Rat.one_mul, Rat.inv_mul_rev]
    ac_rfl
  intro j; have hj := hlinf j; rwa [heq] at hj

/-- **L2-Coercive Sublevel-Set `ℓ₂²` Bound (`<= std3`):**
If `∀ j, ρ_min ≤ ρ_j` with `ρ_min > 0` and `λ⁺_j, λ⁻_j ≥ 0`, then ANY `β` in the sublevel set
`F(β) ≤ ½‖y‖₂² + δ` satisfies `‖β‖₂² ≤ (‖y‖₂² + 2δ) / ρ_min`. -/
public theorem l2_coercive_sublevel_normSq_le {m n : Nat}
    (X : Fin m → Fin n → Rat) (y : RVec m) (lamPos lamNeg rho : RVec n)
    {rhoMin delta : Rat} (hrhoPos : 0 < rhoMin)
    (hlam : ∀ j, 0 ≤ lamPos j ∧ 0 ≤ lamNeg j) (hrho : ∀ j, rhoMin ≤ rho j)
    {β : RVec n}
    (hsub : bwenUnconstrainedObj X y lamPos lamNeg rho β ≤ (1 / 2) * normSq y + delta) :
    normSq β ≤ (normSq y + 2 * delta) / rhoMin := by
  have hfit : 0 ≤ (1 / 2) * normSq (vecSub y (fun i => finSum fun j => X i j * β j)) :=
    Rat.mul_nonneg (rat_div_nonneg (by decide : (0 : Rat) ≤ 1) (by decide : (0 : Rat) < 2))
      (normSq_nonneg _)
  have hl2 : (rhoMin / 2) * normSq β ≤ finSum (fun j =>
      lamPos j * ratPosPart (β j) + lamNeg j * ratNegPart (β j) + (rho j / 2) * ratSq (β j)) := by
    unfold normSq
    rw [← finSum_mul_left]
    refine finSum_le fun j => ?_
    have h1 := Rat.mul_nonneg (hlam j).1 (rat_posPart_nonneg (β j))
    have h2 := Rat.mul_nonneg (hlam j).2 (rat_negPart_nonneg (β j))
    have h3 := Rat.mul_le_mul_of_nonneg_right
      (rat_div_le_div_of_nonneg_right (hrho j) (by decide : (0 : Rat) < 2)) (ratSq_nonneg (β j))
    exact Rat.le_trans h3 (r_le_add_of_nn_left (r_add_nn h1 h2))
  unfold bwenUnconstrainedObj at hsub
  rw [rat_le_div_iff hrhoPos]
  have hle : (rhoMin / 2) * normSq β ≤ (1 / 2) * normSq y + delta :=
    Rat.le_trans hl2 (Rat.le_trans (r_le_add_of_nn_left hfit) hsub)
  have h2 := Rat.mul_le_mul_of_nonneg_left hle (by decide : (0 : Rat) ≤ 2)
  have hlhs : 2 * ((rhoMin / 2) * normSq β) = normSq β * rhoMin := by
    rw [Rat.div_def]
    calc 2 * (rhoMin * 2⁻¹ * normSq β) = (2 * 2⁻¹) * (normSq β * rhoMin) := by ac_rfl
      _ = normSq β * rhoMin := by rw [Rat.mul_inv_cancel 2 (by decide), Rat.one_mul]
  have hrhs : 2 * ((1 / 2) * normSq y + delta) = normSq y + 2 * delta := by
    rw [Rat.mul_add, Rat.div_def, Rat.one_mul, ← Rat.mul_assoc,
      Rat.mul_inv_cancel 2 (by decide), Rat.one_mul]
  rwa [hlhs, hrhs] at h2

/-- **L2-Coercive Sublevel-Box `ℓ_∞` Bound (`<= std3`):**
For ANY rational `M ≥ 0` with `(‖y‖₂² + 2δ) / ρ_min ≤ M²`, `F(β) ≤ ½‖y‖₂² + δ` implies
`∀ j, |β_j| ≤ M`. -/
public theorem l2_coercive_sublevel_linf_le {m n : Nat}
    (X : Fin m → Fin n → Rat) (y : RVec m) (lamPos lamNeg rho : RVec n)
    {rhoMin delta M : Rat} (hrhoPos : 0 < rhoMin)
    (hlam : ∀ j, 0 ≤ lamPos j ∧ 0 ≤ lamNeg j) (hrho : ∀ j, rhoMin ≤ rho j)
    (hM0 : 0 ≤ M) (hMsq : (normSq y + 2 * delta) / rhoMin ≤ ratSq M)
    {β : RVec n}
    (hsub : bwenUnconstrainedObj X y lamPos lamNeg rho β ≤ (1 / 2) * normSq y + delta) :
    ∀ j : Fin n, (β j).abs ≤ M := by
  have hns := l2_coercive_sublevel_normSq_le X y lamPos lamNeg rho hrhoPos hlam hrho hsub
  intro j
  have hsingle : ratSq (β j) ≤ normSq β :=
    finSum_le_of_nonneg_single (fun k => ratSq_nonneg (β k)) j
  exact rat_abs_le_of_sq_le hM0 (Rat.le_trans hsingle (Rat.le_trans hns hMsq))

/-- Exact `δ = 0` L2-coercive box bound via `coerciveL2SqrtCeil`. -/
public theorem l2_coercive_sublevel_zero_linf_le {m n : Nat}
    (X : Fin m → Fin n → Rat) (y : RVec m) (lamPos lamNeg rho : RVec n)
    {rhoMin M : Rat} (hrhoPos : 0 < rhoMin)
    (hlam : ∀ j, 0 ≤ lamPos j ∧ 0 ≤ lamNeg j) (hrho : ∀ j, rhoMin ≤ rho j)
    (hM0 : 0 ≤ M) (hMsq : normSq y ≤ rhoMin * ratSq M)
    {β : RVec n}
    (hsub : bwenUnconstrainedObj X y lamPos lamNeg rho β ≤ (1 / 2) * normSq y) :
    ∀ j : Fin n, (β j).abs ≤ M := by
  have hdiv : (normSq y + 2 * 0) / rhoMin ≤ ratSq M := by
    rw [rat_div_le_iff hrhoPos, Rat.mul_zero, Rat.add_zero, Rat.mul_comm]
    exact hMsq
  exact l2_coercive_sublevel_linf_le X y lamPos lamNeg rho hrhoPos hlam hrho hM0 hdiv
    (by rwa [Rat.add_zero])

/-- Any unconstrained global minimizer `β*` lies in the `δ = 0` L1-coercive sublevel box. -/
public theorem l1_coercive_opt_in_box {m n : Nat}
    (X : Fin m → Fin n → Rat) (y : RVec m) (lamPos lamNeg rho : RVec n)
    {lamMin : Rat} (hlamPos : 0 < lamMin)
    (hlam : ∀ j, lamMin ≤ lamPos j ∧ lamMin ≤ lamNeg j) (hrho : ∀ j, 0 ≤ rho j)
    {βstar : RVec n}
    (hmin : ∀ γ : RVec n,
      bwenUnconstrainedObj X y lamPos lamNeg rho βstar ≤
        bwenUnconstrainedObj X y lamPos lamNeg rho γ) :
    ∀ j : Fin n, (βstar j).abs ≤ normSq y / (2 * lamMin) :=
  l1_coercive_sublevel_zero_linf_le X y lamPos lamNeg rho hlamPos hlam hrho
    (by rw [← bwenUnconstrainedObj_zero X y lamPos lamNeg rho]; exact hmin (fun _ => 0))

/-- Any unconstrained global minimizer `β*` lies in the `δ = 0` L2-coercive sublevel box. -/
public theorem l2_coercive_opt_in_box {m n : Nat}
    (X : Fin m → Fin n → Rat) (y : RVec m) (lamPos lamNeg rho : RVec n)
    {rhoMin M : Rat} (hrhoPos : 0 < rhoMin)
    (hlam : ∀ j, 0 ≤ lamPos j ∧ 0 ≤ lamNeg j) (hrho : ∀ j, rhoMin ≤ rho j)
    (hM0 : 0 ≤ M) (hMsq : normSq y ≤ rhoMin * ratSq M)
    {βstar : RVec n}
    (hmin : ∀ γ : RVec n,
      bwenUnconstrainedObj X y lamPos lamNeg rho βstar ≤
        bwenUnconstrainedObj X y lamPos lamNeg rho γ) :
    ∀ j : Fin n, (βstar j).abs ≤ M :=
  l2_coercive_sublevel_zero_linf_le X y lamPos lamNeg rho hrhoPos hlam hrho hM0 hMsq
    (by rw [← bwenUnconstrainedObj_zero X y lamPos lamNeg rho]; exact hmin (fun _ => 0))

/-! ## 3. Wide-Box Equivalence & Stage-2 Trajectory Invariance -/

theorem ratClampZero_eq_zero_of_zero_mem {m n : Nat} (B : BwenProblem m n)
    (h0 : ∀ j : Fin n, B.lo j ≤ 0 ∧ 0 ≤ B.hi j) :
    (fun j : Fin n => ratClamp (B.lo j) (B.hi j) 0) = fun _ => 0 := by
  funext j
  exact ratClamp_eq_self (h0 j).1 (h0 j).2

theorem boxFeas_of_abs_le_wide {m n : Nat} (B : BwenProblem m n) {M : Rat}
    (hlo : ∀ j, B.lo j ≤ -M) (hhi : ∀ j, M ≤ B.hi j)
    {β : RVec n} (hβ : ∀ j, (β j).abs ≤ M) :
    B.BoxFeas β := by
  intro j
  have h1 := (rat_abs_le_iff).mp (hβ j)
  exact ⟨Rat.le_trans (hlo j) h1.1, Rat.le_trans h1.2 (hhi j)⟩

/-- Any box `[B.lo, B.hi]` containing `[-M, M]^n` preserves unconstrained global minimizers
`β*` with `‖β*‖_∞ ≤ M`, lifting box-`tol`-optimality to global unconstrained `tol`-optimality! -/
public theorem coercive_box_opt_implies_unconstrained {m n : Nat} (B : BwenProblem m n)
    {βstar βOut : RVec n} {tol : Rat}
    (hmin : ∀ γ : RVec n,
      bwenUnconstrainedObj B.X B.y B.lamPos B.lamNeg B.rho βstar ≤
        bwenUnconstrainedObj B.X B.y B.lamPos B.lamNeg B.rho γ)
    (hgap : B.obj βOut - B.obj βstar ≤ tol) :
    ∀ γ : RVec n,
      bwenUnconstrainedObj B.X B.y B.lamPos B.lamNeg B.rho βOut -
        bwenUnconstrainedObj B.X B.y B.lamPos B.lamNeg B.rho γ ≤ tol := by
  intro γ
  rw [bwenProblem_obj_eq_unconstrained, bwenProblem_obj_eq_unconstrained] at hgap
  exact Rat.le_trans (r_sub_le Rat.le_refl (hmin γ)) hgap

/-- **Stage-2 Monotone Orbit Coercivity (L1 Case, `<= std3`):**
If safeguarded start establishes `F(β 0) ≤ F(0)` and every monotone CCD step maintains
`F(β k) ≤ F(0) + δ` (e.g., via `P_hi(β_prop) ≤ P_lo(0)` rollback and bounded FP slack `δ`),
every iterate `β k` automatically stays in the coercive sublevel box `[-M_sub, M_sub]^n`! -/
public theorem monotone_orbit_in_coercive_box_l1 {m n : Nat}
    (X : Fin m → Fin n → Rat) (y : RVec m) (lamPos lamNeg rho : RVec n)
    {lamMin delta : Rat} (hlamPos : 0 < lamMin)
    (hlam : ∀ j, lamMin ≤ lamPos j ∧ lamMin ≤ lamNeg j) (hrho : ∀ j, 0 ≤ rho j)
    (β : Nat → RVec n)
    (hstart : bwenUnconstrainedObj X y lamPos lamNeg rho (β 0) ≤ (1 / 2) * normSq y)
    (hdelta : ∀ k, bwenUnconstrainedObj X y lamPos lamNeg rho (β (k + 1)) ≤
      bwenUnconstrainedObj X y lamPos lamNeg rho (β 0) + delta) (hd0 : 0 ≤ delta) :
    ∀ (k : Nat) (j : Fin n), ((β k) j).abs ≤ ((1 / 2) * normSq y + delta) / lamMin := by
  intro k j
  cases k with
  | zero =>
    exact l1_coercive_sublevel_linf_le X y lamPos lamNeg rho hlamPos hlam hrho
      (Rat.le_trans hstart (r_le_add_of_nn_right hd0)) j
  | succ k =>
    exact l1_coercive_sublevel_linf_le X y lamPos lamNeg rho hlamPos hlam hrho
      (Rat.le_trans (hdelta k) (Rat.add_le_add_right.mpr hstart)) j

/-- **Stage-2 Monotone Orbit Coercivity (L2 Case, `<= std3`):**
Same automatic trajectory invariant for `ρ_min > 0`. -/
public theorem monotone_orbit_in_coercive_box_l2 {m n : Nat}
    (X : Fin m → Fin n → Rat) (y : RVec m) (lamPos lamNeg rho : RVec n)
    {rhoMin delta M : Rat} (hrhoPos : 0 < rhoMin)
    (hlam : ∀ j, 0 ≤ lamPos j ∧ 0 ≤ lamNeg j) (hrho : ∀ j, rhoMin ≤ rho j)
    (hM0 : 0 ≤ M) (hMsq : (normSq y + 2 * delta) / rhoMin ≤ ratSq M)
    (β : Nat → RVec n)
    (hstart : bwenUnconstrainedObj X y lamPos lamNeg rho (β 0) ≤ (1 / 2) * normSq y)
    (hdelta : ∀ k, bwenUnconstrainedObj X y lamPos lamNeg rho (β (k + 1)) ≤
      bwenUnconstrainedObj X y lamPos lamNeg rho (β 0) + delta) (hd0 : 0 ≤ delta) :
    ∀ (k : Nat) (j : Fin n), ((β k) j).abs ≤ M := by
  intro k j
  cases k with
  | zero =>
    exact l2_coercive_sublevel_linf_le X y lamPos lamNeg rho hrhoPos hlam hrho hM0 hMsq
      (Rat.le_trans hstart (r_le_add_of_nn_right hd0)) j
  | succ k =>
    exact l2_coercive_sublevel_linf_le X y lamPos lamNeg rho hrhoPos hlam hrho hM0 hMsq
      (Rat.le_trans (hdelta k) (Rat.add_le_add_right.mpr hstart)) j

/-- **Wide-Box vs Coercive-Box `coordTarget` Equivalence (`<= std3`):**
Whenever the unconstrained coordinate target `u = soft(g) / curv` lies in `[-M_sub, M_sub]`
(for example whenever updating coordinate `j` keeps `F ≤ F(0) + δ`), clamping to ANY wide box
`[lo, hi] ⊇ [-M_sub, M_sub]` gives the exact same update as clamping to `[-M_sub, M_sub]`! -/
public theorem coordTarget_wide_box_eq_sublevel {m n : Nat}
    (B_wide B_sub : BwenProblem m n) {M_sub : Rat}
    (hX : B_wide.X = B_sub.X) (hy : B_wide.y = B_sub.y)
    (hlp : B_wide.lamPos = B_sub.lamPos) (hln : B_wide.lamNeg = B_sub.lamNeg)
    (hrho : B_wide.rho = B_sub.rho)
    (hwideLo : ∀ j, B_wide.lo j ≤ -M_sub) (hwideHi : ∀ j, M_sub ≤ B_wide.hi j)
    (hsubLo : ∀ j, B_sub.lo j = -M_sub) (hsubHi : ∀ j, B_sub.hi j = M_sub)
    (β : RVec n) (j : Fin n)
    (hunc : (ratSoftAsym (B_sub.lamPos j) (B_sub.lamNeg j)
        (B_sub.colSq j * β j + B_sub.corr β j) / B_sub.curv j).abs ≤ M_sub) :
    B_wide.coordTarget β j = B_sub.coordTarget β j := by
  have hcolSq : B_wide.colSq j = B_sub.colSq j := by
    unfold BwenProblem.colSq BwenProblem.col; rw [hX]
  have hcorr : B_wide.corr β j = B_sub.corr β j := by
    unfold BwenProblem.corr BwenProblem.col BwenProblem.res vecSub BwenProblem.matVec
    rw [hX, hy]
  have hcurv : B_wide.curv j = B_sub.curv j := by
    unfold BwenProblem.curv; rw [hcolSq, hrho]
  have hu : (ratSoftAsym (B_wide.lamPos j) (B_wide.lamNeg j)
      (B_wide.colSq j * β j + B_wide.corr β j) / B_wide.curv j).abs ≤ M_sub := by
    rwa [hlp, hln, hcolSq, hcorr, hcurv]
  have huB := (rat_abs_le_iff).mp hu
  have huB' := (rat_abs_le_iff).mp hunc
  unfold BwenProblem.coordTarget
  rw [ratClamp_eq_self (Rat.le_trans (hwideLo j) huB.1) (Rat.le_trans huB.2 (hwideHi j)),
    ratClamp_eq_self (by rw [hsubLo j]; exact huB'.1) (by rw [hsubHi j]; exact huB'.2)]
  rw [hlp, hln, hcolSq, hcorr, hcurv]

/-! ## 4. Automatic `BwenBoxRegime` & Curvature Helpers -/

public theorem hcurv_of_rhoMin (P : UnifiedProb) {rhoMin : Rat}
    (hrhoPos : 0 < rhoMin) (hrhoLo : ∀ j, rhoMin ≤ P.rho j) :
    ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j := by
  intro j
  have hnn := finSum_nonneg (n := P.n) (fun i => ratSq_nonneg (P.X i j))
  exact r_lt_of_lt_of_le hrhoPos (Rat.le_trans (hrhoLo j) (r_le_add_of_nn_left hnn))

public theorem hcurv_of_cMin (P : UnifiedProb) {cMin : Rat}
    (hcMinPos : 0 < cMin)
    (hcurvLo : ∀ j : Fin P.p, cMin ≤ finSum (fun i => ratSq (P.X i j)) + P.rho j) :
    ∀ j : Fin P.p, 0 < finSum (fun i => ratSq (P.X i j)) + P.rho j := by
  intro j; exact r_lt_of_lt_of_le hcMinPos (hcurvLo j)

public theorem mX_pos_of_cMin_rho0 (P : UnifiedProb) {M_X cMin : Rat}
    (hMX : 0 ≤ M_X) (hcMinPos : 0 < cMin)
    (hX : ∀ i j, (P.X i j).abs ≤ M_X)
    (hrho0 : ∀ j, P.rho j = 0)
    (hcurvLo : ∀ j : Fin P.p, cMin ≤ finSum (fun i => ratSq (P.X i j)) + P.rho j) :
    0 < M_X := by
  by_cases h0 : M_X = 0
  · exfalso
    have j0 : Fin P.p := ⟨0, P.hp.1⟩
    have hc := hcurvLo j0
    rw [hrho0 j0] at hc
    have hsum0 : finSum (fun i : Fin P.n => ratSq (P.X i j0)) = 0 := by
      rw [finSum_congr (g := fun _ => (0 : Rat)) (fun i => ?_), finSum_zero]
      have hx0 : (P.X i j0).abs ≤ 0 := by have := hX i j0; rwa [h0] at this
      have hxEq : P.X i j0 = 0 := by
        have ⟨hl, hr⟩ := rat_abs_le_iff.mp hx0
        rw [Rat.neg_zero] at hl
        exact Rat.le_antisymm hr hl
      rw [hxEq]; unfold ratSq; exact Rat.mul_zero 0
    rw [hsum0, Rat.add_zero] at hc
    exact Rat.not_le.mpr hcMinPos hc
  · exact Rat.not_le.mp fun hle => h0 (Rat.le_antisymm hle hMX)

public theorem lipschitz_pos_of_mX_pos (P : UnifiedProb) {M_X : Rat} (hMXpos : 0 < M_X) :
    0 < (P.n : Rat) * (P.p : Rat) * ratSq M_X := by
  have hn : (0 : Rat) < (P.n : Rat) := Rat.natCast_pos.mpr P.hn.1
  have hp : (0 : Rat) < (P.p : Rat) := Rat.natCast_pos.mpr P.hp.1
  exact rat_mul_pos (rat_mul_pos hn hp) (rat_mul_pos hMXpos hMXpos)

/-- **Automatic `BwenBoxRegime` Constructor for Coercive Elastic Net (`ρ_min > 0`, `<= std3`):**
Discharges `hLip`, `hDims`, `hcurvLo`, `hrhoLo`, and `hNoOverflow` directly from scalar bounds
`M_X, M_y, M_box, M_lam, M_ρ, rhoMin`. -/
@[expose] public def coerciveEnetRegime (P : UnifiedProb)
    (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    {M_X M_y M_box M_lam M_ρ rhoMin : Rat}
    (hMX : 0 ≤ M_X) (hMy : 0 ≤ M_y) (hMbox : 0 ≤ M_box) (hMlam : 0 ≤ M_lam) (hMρ : 0 ≤ M_ρ)
    (hrhoPos : 0 < rhoMin)
    (hX : ∀ i j, (P.X i j).abs ≤ M_X)
    (hy : ∀ i, (P.y i).abs ≤ M_y)
    (hboxBd : ∀ j, (loVal j).abs ≤ M_box ∧ (hiVal j).abs ≤ M_box)
    (hlam : ∀ j, P.lamPos j ≤ M_lam ∧ P.lamNeg j ≤ M_lam)
    (hrhoLo : ∀ j, rhoMin ≤ P.rho j)
    (hrhoHi : ∀ j, P.rho j ≤ M_ρ)
    (hEnv :
      M_X ≤ pow2Z 200 ∧ M_y ≤ pow2Z 200 ∧ M_box ≤ pow2Z 200 ∧
      M_lam ≤ pow2Z 200 ∧ M_ρ ≤ pow2Z 200 ∧ pow2Z (-200) ≤ rhoMin ∧
      2 * (P.n : Rat) * (P.n : Rat) * u64 * ratSq M_X + 2 * (P.n : Rat) * eta64 ≤ rhoMin / 2) :
    BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi (hcurv_of_rhoMin P hrhoPos hrhoLo)) where
  M_X := M_X
  M_y := M_y
  M_β := M_box
  M_lam := M_lam
  M_ρ := M_ρ
  cMin := rhoMin
  ρMin := rhoMin
  L := (P.n : Rat) * (P.p : Rat) * ratSq M_X
  hMX := hMX
  hMy := hMy
  hMβ := hMbox
  hMlam := hMlam
  hMρ := hMρ
  hcMinPos := hrhoPos
  hρMinNN := Rat.le_of_lt hrhoPos
  hX := hX
  hy := hy
  hbox := hboxBd
  hlamNN := fun j => ⟨P.hlamPos j, P.hlamNeg j⟩
  hlam := hlam
  hrhoHi := hrhoHi
  hrhoLo := hrhoLo
  hcurvLo := fun j => by
    unfold BwenProblem.curv BwenProblem.colSq BwenProblem.col UnifiedProb.toBwenProblem
    dsimp only
    have hnn := finSum_nonneg (n := P.n) (fun i => ratSq_nonneg (P.X i j))
    unfold normSq
    exact Rat.le_trans (hrhoLo j) (r_le_add_of_nn_left hnn)
  hLip := (P.toBwenProblem loVal hiVal hlo hhi _).correlationLipschitz_of_entry_bound hX
  hDims := ⟨P.hn.1, P.hn.2, P.hp.1, P.hp.2⟩
  hNoOverflow := hEnv

/-- **Automatic `BwenBoxRegime` Constructor for Coercive LASSO (`ρ = 0, c_min > 0`, `<= std3`):**
Discharges `hLip`, `hDims`, `hcurvLo`, and `hNoOverflow` directly from scalar bounds
`M_X, M_y, M_box, M_lam, M_ρ, cMin`. -/
@[expose] public def coerciveLassoRegime (P : UnifiedProb)
    (loVal hiVal : RVec P.p)
    (hlo : ∀ j, P.lo j = some (loVal j)) (hhi : ∀ j, P.hi j = some (hiVal j))
    {M_X M_y M_box M_lam M_ρ cMin : Rat}
    (hMX : 0 ≤ M_X) (hMy : 0 ≤ M_y) (hMbox : 0 ≤ M_box) (hMlam : 0 ≤ M_lam) (hMρ : 0 ≤ M_ρ)
    (hcMinPos : 0 < cMin)
    (hX : ∀ i j, (P.X i j).abs ≤ M_X)
    (hy : ∀ i, (P.y i).abs ≤ M_y)
    (hboxBd : ∀ j, (loVal j).abs ≤ M_box ∧ (hiVal j).abs ≤ M_box)
    (hlam : ∀ j, P.lamPos j ≤ M_lam ∧ P.lamNeg j ≤ M_lam)
    (hrhoHi : ∀ j, P.rho j ≤ M_ρ)
    (hcurvLo : ∀ j : Fin P.p, cMin ≤ finSum (fun i => ratSq (P.X i j)) + P.rho j)
    (hEnv :
      M_X ≤ pow2Z 200 ∧ M_y ≤ pow2Z 200 ∧ M_box ≤ pow2Z 200 ∧
      M_lam ≤ pow2Z 200 ∧ M_ρ ≤ pow2Z 200 ∧ pow2Z (-200) ≤ cMin ∧
      2 * (P.n : Rat) * (P.n : Rat) * u64 * ratSq M_X + 2 * (P.n : Rat) * eta64 ≤ cMin / 2) :
    BwenBoxRegime (P.toBwenProblem loVal hiVal hlo hhi (hcurv_of_cMin P hcMinPos hcurvLo)) where
  M_X := M_X
  M_y := M_y
  M_β := M_box
  M_lam := M_lam
  M_ρ := M_ρ
  cMin := cMin
  ρMin := 0
  L := (P.n : Rat) * (P.p : Rat) * ratSq M_X
  hMX := hMX
  hMy := hMy
  hMβ := hMbox
  hMlam := hMlam
  hMρ := hMρ
  hcMinPos := hcMinPos
  hρMinNN := Rat.le_refl
  hX := hX
  hy := hy
  hbox := hboxBd
  hlamNN := fun j => ⟨P.hlamPos j, P.hlamNeg j⟩
  hlam := hlam
  hrhoHi := hrhoHi
  hrhoLo := P.hrho
  hcurvLo := fun j => hcurvLo j
  hLip := (P.toBwenProblem loVal hiVal hlo hhi _).correlationLipschitz_of_entry_bound hX
  hDims := ⟨P.hn.1, P.hn.2, P.hp.1, P.hp.2⟩
  hNoOverflow := hEnv

/-- Automatic positive box diameter `0 < D_box2` whenever `loVal j ≤ -M_sub` and `M_sub ≤ hiVal j`
with `0 < M_sub`. -/
public theorem dbox_pos_of_sublevel_box (P : UnifiedProb)
    {loVal hiVal : RVec P.p} {M_sub : Rat}
    (hMpos : 0 < M_sub)
    (hlo : ∀ j, loVal j ≤ -M_sub) (hhi : ∀ j, M_sub ≤ hiVal j) :
    0 < finSum (fun j : Fin P.p => ratSq (hiVal j - loVal j)) := by
  have j0 : Fin P.p := ⟨0, P.hp.1⟩
  have hsingle : ratSq (hiVal j0 - loVal j0) ≤
      finSum (fun j : Fin P.p => ratSq (hiVal j - loVal j)) :=
    finSum_le_of_nonneg_single (fun j => ratSq_nonneg _) j0
  have hdiff : 2 * M_sub ≤ hiVal j0 - loVal j0 := by
    have h1 := Rat.neg_le_neg (hlo j0); rw [Rat.neg_neg] at h1
    rw [r_two_eq, Rat.add_mul, Rat.one_mul, Rat.sub_eq_add_neg]
    exact r_add_le (hhi j0) h1
  have h2pos : 0 < 2 * M_sub := rat_mul_pos (by decide) hMpos
  have hpos : 0 < ratSq (2 * M_sub) := rat_mul_pos h2pos h2pos
  have hsq : ratSq (2 * M_sub) ≤ ratSq (hiVal j0 - loVal j0) := by
    refine rat_sq_le_sq_of_abs_le ?_
    rw [rat_abs_eq, rat_abs_eq, ite_eq_left (Rat.le_of_lt h2pos),
      ite_eq_left (Rat.le_trans (Rat.le_of_lt h2pos) hdiff)]
    exact hdiff
  exact r_lt_of_lt_of_le hpos (Rat.le_trans hsq hsingle)

theorem pow2Z_200_eq_natCast : pow2Z 200 = ((2 ^ 200 : Nat) : Rat) := by
  have haux : ∀ k : Nat, pow2Nat k = ((2 ^ k : Nat) : Rat) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      unfold pow2Nat
      rw [ih, Nat.pow_succ, Rat.natCast_mul, Rat.mul_comm]; rfl
  unfold pow2Z
  simp only [show (0 : Int) ≤ 200 by decide, ↓reduceIte, Int.toNat]
  exact haux 200

public theorem normSq_le_of_entry_bound {m : Nat} {y : RVec m} {M_y : Rat}
    (hMy : 0 ≤ M_y) (hy : ∀ i : Fin m, (y i).abs ≤ M_y) :
    normSq y ≤ (m : Rat) * ratSq M_y := by
  unfold normSq
  rw [← finSum_const (n := m)]
  refine finSum_le fun i => rat_sq_le_sq_of_abs_le ?_
  rw [rat_abs_eq M_y]; simp [hMy, hy i]

public theorem coerciveL2SqrtCeil_le_nat_of_sq_le {q : Rat} {N : Nat} (hN : 1 ≤ N)
    (hq : q ≤ (((N - 1 : Nat) : Rat) * ((N - 1 : Nat) : Rat))) :
    coerciveL2SqrtCeil q ≤ (N : Rat) := by
  unfold coerciveL2SqrtCeil
  by_cases hq0 : q ≤ 0
  · simp only [hq0, ↓reduceIte]; exact Rat.natCast_nonneg
  · simp only [hq0, ↓reduceIte]
    have hceil : ratCeilNat q ≤ (N - 1) * (N - 1) := by
      unfold ratCeilNat
      have hEq : q = (q.num : Rat) / (q.den : Rat) := by
        conv => lhs; rw [← Rat.num_divInt_den q, Rat.divInt_eq_div, Rat.intCast_natCast]
      have hqPos : 0 < q := Rat.not_le.mp hq0
      have hdenPos : 0 < q.den := q.den_pos
      have hdenR : (0 : Rat) < (q.den : Rat) := Rat.natCast_pos.mpr hdenPos
      have hnumPos : 0 < q.num := by
        by_cases hn : q.num ≤ 0
        · exfalso
          have hnr : (q.num : Rat) ≤ 0 := by exact_mod_cast hn
          have hqle : q ≤ 0 := by
            rw [hEq, rat_div_le_iff hdenR, Rat.zero_mul]; exact hnr
          exact hq0 hqle
        · exact Int.not_le.mp hn
      have hnot : ¬(q.num ≤ 0) := Int.not_le.mpr hnumPos
      simp only [hnot, ↓reduceIte]
      have hleMul : (q.num : Rat) ≤ (((N - 1) * (N - 1) : Nat) : Rat) * (q.den : Rat) := by
        have h1 : q ≤ (((N - 1) * (N - 1) : Nat) : Rat) := by
          rw [Rat.natCast_mul]; exact hq
        rw [hEq, rat_div_le_iff hdenR] at h1
        exact h1
      have hnatMul : q.num.toNat ≤ ((N - 1) * (N - 1)) * q.den := by
        have h2 : ((q.num.toNat : Nat) : Rat) ≤ ((((N - 1) * (N - 1)) * q.den : Nat) : Rat) := by
          rw [← Rat.intCast_natCast, Int.toNat_of_nonneg (Int.le_of_lt hnumPos), Rat.natCast_mul]
          exact hleMul
        exact Rat.natCast_le_natCast.mp h2
      have hlt : (q.num.toNat + q.den - 1) / q.den < (N - 1) * (N - 1) + 1 :=
        (Nat.div_lt_iff_lt_mul hdenPos).mpr (by
          rw [Nat.add_mul, Nat.one_mul]
          exact Nat.lt_of_le_of_lt (Nat.sub_le_sub_right (Nat.add_le_add_right hnatMul q.den) 1)
            (Nat.sub_lt (Nat.add_pos_right _ hdenPos) (by decide)))
      exact Nat.le_of_lt_succ hlt
    have hsqrt : Nat.sqrt (ratCeilNat q) ≤ N - 1 := by
      by_cases hle : Nat.sqrt (ratCeilNat q) ≤ N - 1
      · exact hle
      · exfalso
        have hge : N ≤ Nat.sqrt (ratCeilNat q) := by
          have h1 : N - 1 + 1 ≤ Nat.sqrt (ratCeilNat q) := Nat.succ_le_of_lt (Nat.lt_of_not_ge hle)
          rwa [Nat.sub_add_cancel hN] at h1
        have hsq := Nat.sqrt_le (ratCeilNat q)
        have hmul : N * N ≤ Nat.sqrt (ratCeilNat q) * Nat.sqrt (ratCeilNat q) :=
          Nat.mul_le_mul hge hge
        have hlt' : (N - 1) * (N - 1) < N * N :=
          Nat.mul_lt_mul_of_lt_of_lt (Nat.sub_lt hN (by decide)) (Nat.sub_lt hN (by decide))
        exact Nat.not_lt.mpr (Nat.le_trans hmul (Nat.le_trans hsq hceil)) hlt'
    exact Rat.natCast_le_natCast.mpr (by
      have := Nat.add_le_add_right hsqrt 1; rwa [Nat.sub_add_cancel hN] at this)

public theorem l1_sublevel_le_pow2_200 {m : Nat} {y : RVec m} {lamMin : Rat}
    (hlamPos : 0 < lamMin) (hy : normSq y ≤ 2 * lamMin * pow2Z 200) :
    normSq y / (2 * lamMin) ≤ pow2Z 200 := by
  rw [rat_div_le_iff (rat_mul_pos (by decide) hlamPos), Rat.mul_comm]
  exact hy

public theorem l2_sublevel_ceil_le_pow2_200 {m : Nat} {y : RVec m} {rhoMin : Rat}
    (hrhoPos : 0 < rhoMin)
    (hy : normSq y ≤ rhoMin * ratSq (pow2Z 200 - 1)) :
    coerciveL2SqrtCeil (normSq y / rhoMin) ≤ pow2Z 200 := by
  rw [pow2Z_200_eq_natCast]
  refine coerciveL2SqrtCeil_le_nat_of_sq_le (N := 2 ^ 200) (Nat.one_le_pow _ _ (by decide)) ?_
  rw [rat_div_le_iff hrhoPos]
  have hcast : ((2 ^ 200 - 1 : Nat) : Rat) = pow2Z 200 - 1 := by
    have hadd : ((2 ^ 200 - 1 : Nat) : Rat) + ((1 : Nat) : Rat) = ((2 ^ 200 : Nat) : Rat) := by
      rw [← Rat.natCast_add, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))]
    rw [pow2Z_200_eq_natCast]
    have hsub := congrArg (· - (1 : Rat)) hadd
    change ((2 ^ 200 - 1 : Nat) : Rat) + 1 - 1 = ((2 ^ 200 : Nat) : Rat) - 1 at hsub
    rwa [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at hsub
  rw [hcast, Rat.mul_comm]
  exact hy

end

/-! ## 5. `#assert_std3` Kernel Axiom Audits -/

#assert_std3 coerciveL2SqrtCeil
#assert_std3 normSq_le_of_entry_bound
#assert_std3 coerciveL2SqrtCeil_le_nat_of_sq_le
#assert_std3 l1_sublevel_le_pow2_200
#assert_std3 l2_sublevel_ceil_le_pow2_200
#assert_std3 l1_coercive_sublevel_l1Norm_le
#assert_std3 l1_coercive_sublevel_linf_le
#assert_std3 l1_coercive_sublevel_zero_linf_le
#assert_std3 l2_coercive_sublevel_normSq_le
#assert_std3 l2_coercive_sublevel_linf_le
#assert_std3 l2_coercive_sublevel_zero_linf_le
#assert_std3 l1_coercive_opt_in_box
#assert_std3 l2_coercive_opt_in_box
#assert_std3 coercive_box_opt_implies_unconstrained
#assert_std3 monotone_orbit_in_coercive_box_l1
#assert_std3 monotone_orbit_in_coercive_box_l2
#assert_std3 coordTarget_wide_box_eq_sublevel
#assert_std3 coerciveEnetRegime
#assert_std3 coerciveLassoRegime
#assert_std3 dbox_pos_of_sublevel_box

end LeanQbe.T.Examples.NumOpt.Spec
