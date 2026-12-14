/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0El0psScreen
import Init.Grind
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Spec.L0El0psTricks`: Pure Tier-0 Formal Soundness Proofs for `EL0PS-1..4`

Umbrella Tier-0 specification re-exporting `EL0PS-1..3` (`L0El0psScreen`) and proving
**`EL0PS-4` — Kelley Outer-Approximation Multi-Cut Aggregated Dual Bound & Multi-Cut
Reduced-Cost Screening (With Exact Minimax Exchange & Strict 2-Cut Gap Witness!)**
over `ℚ^p` and any `[ArchimedeanField R]`.
-/

set_option autoImplicit false

universe u

namespace LeanQbe.T.Examples.NumOpt.Spec

open ArchimedeanField

/-! ## 0. Local `[ArchimedeanField R]` `grind` Instances & Real Node Predicates -/

private def powREl {R : Type u} [ArchimedeanField R] (a : R) : Nat → R
  | 0 => ofRat 1
  | n + 1 => powREl a n * a

private theorem archOfNatEl_eq {R : Type u} [ArchimedeanField R] (n : Nat) :
    @OfNat.ofNat R n
        (match n with | 0 => inferInstance | k + 1 => ⟨ofRat ((k + 1 : Nat) : Rat)⟩) =
      ofRat (n : Rat) := by
  cases n with
  | zero => exact ofRat_zero.symm
  | succ _ => rfl

private instance (priority := low) instGrindCommRingEl {R : Type u} [ArchimedeanField R] :
    Lean.Grind.CommRing R where
  ofNat := fun | 0 => inferInstance | n + 1 => ⟨ofRat ((n + 1 : Nat) : Rat)⟩
  natCast := ⟨fun n => ofRat (n : Rat)⟩
  intCast := ⟨fun z => ofRat (z : Rat)⟩
  npow := ⟨powREl⟩
  nsmul := ⟨fun n a => ofRat (n : Rat) * a⟩
  zsmul := ⟨fun z a => ofRat (z : Rat) * a⟩
  add_assoc := add_assoc; add_comm := add_comm; add_zero := add_zero
  neg_add_cancel := neg_add_cancel; sub_eq_add_neg := sub_eq_add_neg
  mul_assoc := mul_assoc; mul_comm := mul_comm; mul_one := mul_one; one_mul := one_mul
  left_distrib := left_distrib; right_distrib := right_distrib
  zero_mul := zero_mul; mul_zero := mul_zero; pow_zero _ := rfl; pow_succ _ _ := rfl
  ofNat_succ n := by
    change ofRat ((n + 1 : Nat) : Rat) =
      @OfNat.ofNat R n
          (match n with | 0 => inferInstance | k + 1 => ⟨ofRat ((k + 1 : Nat) : Rat)⟩)
        + ofRat ((1 : Nat) : Rat)
    rw [archOfNatEl_eq n, Rat.natCast_add, ofRat_add]
  ofNat_eq_natCast n := archOfNatEl_eq n
  intCast_neg i := by
    change ofRat ((-i : Int) : Rat) = -ofRat (i : Rat); rw [Rat.intCast_neg, ofRat_neg]
  neg_zsmul i a := by
    change ofRat ((-i : Int) : Rat) * a = -(ofRat (i : Rat) * a)
    rw [Rat.intCast_neg, ofRat_neg, neg_mul]
  intCast_ofNat n := by
    rw [archOfNatEl_eq n]; change ofRat ((n : Int) : Rat) = ofRat (n : Rat)
    rw [Rat.intCast_natCast]

private instance (priority := low) instStdLinearOrderEl {R : Type u} [ArchimedeanField R] :
    Std.IsLinearOrder R where
  le_refl := le_refl; le_trans _ _ _ := le_trans; le_antisymm _ _ := le_antisymm
  le_total := le_total
private instance (priority := low) instStdLawfulLTEl {R : Type u} [ArchimedeanField R] :
    Std.LawfulOrderLT R where lt_iff _ _ := lt_iff_le_not_le
private instance (priority := low) instGrindOrderedAddEl {R : Type u} [ArchimedeanField R] :
    Lean.Grind.OrderedAdd R where
  add_le_left_iff c := ⟨fun h => add_le_add_right h c, le_of_add_le_add_right⟩
private instance (priority := low) instGrindOrderedRingEl {R : Type u} [ArchimedeanField R] :
    Lean.Grind.OrderedRing R where
  add_le_left_iff c := ⟨fun h => add_le_add_right h c, le_of_add_le_add_right⟩
  zero_lt_one := zero_lt_one
  mul_lt_mul_of_pos_left h hc := mul_lt_mul_of_pos_left h hc
  mul_lt_mul_of_pos_right h hc := mul_lt_mul_of_pos_right h hc

@[local grind =] private theorem ofRat_zero_el {R : Type u} [ArchimedeanField R] :
    ofRat (R := R) 0 = (0 : R) := ofRat_zero
@[local grind =] private theorem ofRat_one_mul_el {R : Type u} [ArchimedeanField R] (x : R) :
    ofRat (R := R) 1 * x = x := one_mul x
@[local grind =] private theorem mul_ofRat_one_el {R : Type u} [ArchimedeanField R] (x : R) :
    x * ofRat (R := R) 1 = x := mul_one x
@[local grind =] private theorem ofRat_two_mul_el {R : Type u} [ArchimedeanField R] (x : R) :
    ofRat (R := R) 2 * x = x + x := by
  have h2 : ofRat (R := R) 2 = ofRat 1 + ofRat 1 := by
    rw [← ofRat_add]; exact congrArg ofRat (by grind)
  rw [h2, right_distrib, one_mul]
@[local grind =] private theorem mul_ofRat_two_el {R : Type u} [ArchimedeanField R] (x : R) :
    x * ofRat (R := R) 2 = x + x := by rw [mul_comm, ofRat_two_mul_el]

private theorem screenRefines_refl {p : Nat} (ν : Fin p → NodeState) : ScreenRefines ν ν :=
  fun _ => Or.inl rfl

private theorem screenRefines_trans {p : Nat} {ν₁ ν₂ ν₃ : Fin p → NodeState}
    (h12 : ScreenRefines ν₁ ν₂) (h23 : ScreenRefines ν₂ ν₃) : ScreenRefines ν₁ ν₃ := by
  intro j; rcases h23 j with heq23 | ⟨hu2, hf3⟩
  · rw [heq23]; exact h12 j
  · rcases h12 j with heq12 | ⟨_, hf2 | hf2⟩
    · exact Or.inr ⟨heq12 ▸ hu2, hf3⟩
    · rw [hf2] at hu2; cases hu2
    · rw [hf2] at hu2; cases hu2

private theorem rat_max_zero_nonpos {a : Rat} (ha : a ≤ 0) : max (0 : Rat) a = 0 := by
  change (if (0 : Rat) ≤ a then a else 0) = 0; split <;> grind

private theorem rat_max_zero_nonneg {a : Rat} (ha : 0 ≤ a) : max (0 : Rat) a = a := by
  change (if (0 : Rat) ≤ a then a else 0) = a; simp [ha]

private theorem rat_max_le {a b c : Rat} (ha : a ≤ c) (hb : b ≤ c) : max a b ≤ c := by
  change (if a ≤ b then b else a) ≤ c; split <;> assumption

private theorem rat_add_max_zero (a μ : Rat) : μ + max (0 : Rat) (a - μ) = max μ a := by
  change μ + (if (0 : Rat) ≤ a - μ then a - μ else 0) = if μ ≤ a then a else μ
  split <;> split <;> grind

private theorem consistent_of_supp_iff {R : Type u} [ArchimedeanField R] {p : Nat}
    {ν : Fin p → NodeState} {β : Fin p → R} {q : RVec p}
    (hcons : ConsistentR ν β) (hsupp : ∀ j : Fin p, q j = 0 ↔ β j = 0) :
    Consistent ν q := fun j =>
  ⟨fun hf0 => (hsupp j).mpr ((hcons j).1 hf0),
   fun hf1 hqz => (hcons j).2 hf1 ((hsupp j).mp hqz)⟩

private theorem compDistinct_of_supp_iff {R : Type u} [ArchimedeanField R] {p nComp : Nat}
    {compId : Fin p → Fin nComp} {β : Fin p → R} {q : RVec p}
    (hcomp : CompDistinctFeasR compId β) (hsupp : ∀ j : Fin p, q j = 0 ↔ β j = 0) :
    CompDistinctFeas compId q := by
  intro j₁ j₂ hne hcid
  rcases hcomp j₁ j₂ hne hcid with hz1 | hz2
  · exact Or.inl ((hsupp j₁).mpr hz1)
  · exact Or.inr ((hsupp j₂).mpr hz2)

/-! ## 2. `EL0PS-2` — Iterated Cardinality `FIX1` `r_rem` `μ`-Cascade (`simpruning`) -/

/-- Cached `μ`-shifted cardinality dual lower bound from `(c_lo, g_hi)` (`O(p)`). -/
@[expose] public def cachedCardDualObj {p : Nat} (c_lo : Rat) (g_hi : Fin p → Rat)
    (ν : Fin p → NodeState) (K : Nat) (μ : Rat) : Rat :=
  c_lo - ((K - nodeFixed1Count ν : Nat) : Rat) * μ -
    finSum (fun j : Fin p =>
      match ν j with | .fixed0 => 0 | .fixed1 => g_hi j | .undec => max 0 (g_hi j - μ))

/-- One `EL0PS-2` `simpruning` cascade round on cached `(c_lo, g_hi)` at `μ ≥ 0`. -/
@[expose] public def simpruneStep {p : Nat} (c_lo : Rat) (g_hi : Fin p → Rat)
    (K : Nat) (cutoff : Rat) (ν : Fin p → NodeState) (μ : Rat) : Fin p → NodeState :=
  let G := cutoff - cachedCardDualObj c_lo g_hi ν K μ
  fun j => match ν j with
    | .undec =>
      if K ≤ nodeFixed1Count ν then .fixed0
      else if g_hi j + G < μ then .fixed0
      else if μ + G < g_hi j then .fixed1 else .undec
    | s => s

/-- Finite `k`-step `EL0PS-2` `simpruning` cascade across thresholds `μs : List Rat`. -/
@[expose] public def iterSimprune {p : Nat} (c_lo : Rat) (g_hi : Fin p → Rat)
    (K : Nat) (cutoff : Rat) (ν₀ : Fin p → NodeState) (μs : List Rat) : Fin p → NodeState :=
  μs.foldl (simpruneStep c_lo g_hi K cutoff) ν₀

private theorem cachedCardDualObj_eq_split {p : Nat} (c_lo : Rat) (g_hi : Fin p → Rat)
    (ν : Fin p → NodeState) (K : Nat) (μ : Rat) :
    cachedCardDualObj c_lo g_hi ν K μ =
      c_lo - ((K - nodeFixed1Count ν : Nat) : Rat) * μ -
      finSum (fun j => if ν j = .fixed1 then g_hi j else 0) -
      finSum (fun j => if ν j = .undec then max 0 (g_hi j - μ) else 0) := by
  unfold cachedCardDualObj
  have hs : finSum (fun j =>
      match ν j with | .fixed0 => 0 | .fixed1 => g_hi j | .undec => max 0 (g_hi j - μ)) =
      finSum (fun j => if ν j = .fixed1 then g_hi j else 0) +
      finSum (fun j => if ν j = .undec then max 0 (g_hi j - μ) else 0) := by
    rw [← finSum_add]; refine finSum_congr fun j => ?_; cases ν j <;> simp <;> grind
  rw [hs]; grind

private theorem cachedCardDualObj_le_cardNodeDualObj {m p : Nat} (P : L0BwenProb m p)
    {c_lo : Rat} {g_hi : Fin p → Rat} {θ : RVec m}
    (hc : c_lo ≤ dot P.y θ - (1 / 2) * normSq θ)
    (hg : ∀ j : Fin p, P.conjCoord j (P.xtVec θ j) - P.lam0 j ≤ g_hi j)
    (ν : Fin p → NodeState) (K : Nat) (μ : Rat) :
    cachedCardDualObj c_lo g_hi ν K μ ≤ P.cardNodeDualObj ν K θ μ := by
  unfold cachedCardDualObj L0BwenProb.cardNodeDualObj
  have hsum : finSum (fun j : Fin p => P.cardNodeConjCoord j (ν j) (P.xtVec θ j) μ) ≤
      finSum (fun j : Fin p =>
        match ν j with
        | .fixed0 => 0
        | .fixed1 => g_hi j
        | .undec => max 0 (g_hi j - μ)) := by
    refine finSum_le fun j => ?_
    unfold L0BwenProb.cardNodeConjCoord
    cases ν j with
    | fixed0 => exact Rat.le_refl
    | fixed1 => exact hg j
    | undec =>
      have hgj := hg j
      exact rat_max_le (L0BwenProb.rat_max_ge_left 0 _)
        (Rat.le_trans (by grind : P.conjCoord j (P.xtVec θ j) - P.lam0 j - μ ≤ g_hi j - μ)
          (L0BwenProb.rat_max_ge_right 0 _))
  grind

private theorem cachedCardDualObj_fix0_eq {p : Nat} (c_lo : Rat) (g_hi : Fin p → Rat)
    (ν : Fin p → NodeState) (K : Nat) (μ : Rat) {j : Fin p} (hu : ν j = .undec) :
    cachedCardDualObj c_lo g_hi (setAssign ν j .fixed0) K μ =
      cachedCardDualObj c_lo g_hi ν K μ + max 0 (g_hi j - μ) := by
  unfold cachedCardDualObj
  rw [nodeFixed1Count_setAssign_fixed0 ν j hu]
  have hdiff : finSum (fun i : Fin p =>
        match setAssign ν j .fixed0 i with
        | .fixed0 => 0 | .fixed1 => g_hi i | .undec => max 0 (g_hi i - μ)) -
      finSum (fun i : Fin p =>
        match ν i with
        | .fixed0 => 0 | .fixed1 => g_hi i | .undec => max 0 (g_hi i - μ)) =
      -max 0 (g_hi j - μ) := by
    rw [← finSum_sub]
    have hc : finSum (fun i : Fin p =>
        (match setAssign ν j .fixed0 i with
         | .fixed0 => 0 | .fixed1 => g_hi i | .undec => max 0 (g_hi i - μ)) -
        (match ν i with
         | .fixed0 => 0 | .fixed1 => g_hi i | .undec => max 0 (g_hi i - μ))) =
        finSum (fun i : Fin p => if i = j then -max 0 (g_hi j - μ) else 0) := by
      refine finSum_congr fun i => ?_
      unfold setAssign
      by_cases hij : i = j
      · subst hij; simp [hu]; grind
      · simp [hij]; grind
    rw [hc, finSum_ite_eq]
  grind

private theorem cachedCardDualObj_fix1_eq {p : Nat} (c_lo : Rat) (g_hi : Fin p → Rat)
    {ν : Fin p → NodeState} {K : Nat} (hlt : nodeFixed1Count ν < K) (μ : Rat)
    {j : Fin p} (hu : ν j = .undec) :
    cachedCardDualObj c_lo g_hi (setAssign ν j .fixed1) K μ =
      cachedCardDualObj c_lo g_hi ν K μ + max 0 (μ - g_hi j) := by
  unfold cachedCardDualObj
  have hcnt := nodeFixed1Count_setAssign_fixed1 ν j hu
  have hbud : ((K - nodeFixed1Count (setAssign ν j .fixed1) : Nat) : Rat) =
      ((K - nodeFixed1Count ν : Nat) : Rat) - 1 := by
    rw [hcnt]
    have hnat : K - (nodeFixed1Count ν + 1) + 1 = K - nodeFixed1Count ν := by omega
    have hc : (((K - (nodeFixed1Count ν + 1) + 1 : Nat) : Rat)) =
        ((K - nodeFixed1Count ν : Nat) : Rat) := congrArg (fun n : Nat => (n : Rat)) hnat
    rw [Rat.natCast_add] at hc; grind
  have hdiff : finSum (fun i : Fin p =>
        match setAssign ν j .fixed1 i with
        | .fixed0 => 0 | .fixed1 => g_hi i | .undec => max 0 (g_hi i - μ)) -
      finSum (fun i : Fin p =>
        match ν i with
        | .fixed0 => 0 | .fixed1 => g_hi i | .undec => max 0 (g_hi i - μ)) =
      g_hi j - max 0 (g_hi j - μ) := by
    rw [← finSum_sub]
    have hc : finSum (fun i : Fin p =>
        (match setAssign ν j .fixed1 i with
         | .fixed0 => 0 | .fixed1 => g_hi i | .undec => max 0 (g_hi i - μ)) -
        (match ν i with
         | .fixed0 => 0 | .fixed1 => g_hi i | .undec => max 0 (g_hi i - μ))) =
        finSum (fun i : Fin p => if i = j then g_hi j - max 0 (g_hi j - μ) else 0) := by
      refine finSum_congr fun i => ?_
      unfold setAssign
      by_cases hij : i = j
      · subst hij; simp [hu]
      · simp [hij]; grind
    rw [hc, finSum_ite_eq]
  have hmax : μ + max 0 (g_hi j - μ) - g_hi j = max 0 (μ - g_hi j) := by
    change μ + (if (0 : Rat) ≤ g_hi j - μ then g_hi j - μ else 0) - g_hi j =
      if (0 : Rat) ≤ μ - g_hi j then μ - g_hi j else 0
    split <;> split <;> grind
  rw [hbud]; grind

public section

/-- `simpruneStep` satisfies `ScreenRefines`. -/
public theorem simpruneStep_refines {p : Nat} (c_lo : Rat) (g_hi : Fin p → Rat)
    (K : Nat) (cutoff : Rat) (ν : Fin p → NodeState) (μ : Rat) :
    ScreenRefines ν (simpruneStep c_lo g_hi K cutoff ν μ) := by
  intro j; unfold simpruneStep
  cases ν j with
  | fixed0 => exact Or.inl rfl
  | fixed1 => exact Or.inl rfl
  | undec =>
    by_cases h1 : K ≤ nodeFixed1Count ν
    · simp [h1]
    · by_cases h2 : g_hi j + (cutoff - cachedCardDualObj c_lo g_hi ν K μ) < μ
      · simp [h1, h2]
      · by_cases h3 : μ + (cutoff - cachedCardDualObj c_lo g_hi ν K μ) < g_hi j
        · simp [h1, h2, h3]
        · simp [h1, h2, h3]

/-- `iterSimprune` satisfies `ScreenRefines` and never increases `stackCardPotential`. -/
public theorem iterSimprune_refines {p : Nat} (c_lo : Rat) (g_hi : Fin p → Rat)
    (K : Nat) (cutoff : Rat) (ν₀ : Fin p → NodeState) (μs : List Rat) :
    ScreenRefines ν₀ (iterSimprune c_lo g_hi K cutoff ν₀ μs) := by
  induction μs generalizing ν₀ with
  | nil => exact screenRefines_refl ν₀
  | cons μ rest ih =>
    unfold iterSimprune; simp only [List.foldl_cons]
    exact screenRefines_trans (simpruneStep_refines c_lo g_hi K cutoff ν₀ μ)
      (ih (simpruneStep c_lo g_hi K cutoff ν₀ μ))

/-- Master `[ArchimedeanField R]` single-step `simpruning` soundness for ANY `(c_lo, g_hi)` whose
rational `cachedCardDualObj` is a valid lower bound across all sub-assignments (reused by BOTH
`EL0PS-2` single-cut `simpruning` AND `EL0PS-4` Kelley multi-cut reduced-cost screening!). -/
private theorem simpruneStep_master_sound_R {R : Type u} [ArchimedeanField R]
    {m p : Nat} (P : L0BwenProb m p) {c_lo : Rat} {g_hi : Fin p → Rat} {K : Nat}
    (hlb : ∀ (ν_a : Fin p → NodeState) (μ_a : Rat), 0 ≤ μ_a →
      ∀ q : RVec p, P.BoxFeas q → Consistent ν_a q → supportCount q ≤ K →
        cachedCardDualObj c_lo g_hi ν_a K μ_a ≤ P.primalL0Obj q)
    {ν : Fin p → NodeState} {cutoff μ μ' : Rat} (hμ : 0 ≤ μ) (hμ' : 0 ≤ μ')
    {β : Fin p → R} (hβ : P.toBwenProblem.BoxFeasR β) (hcons : ConsistentR ν β)
    (hcard : supportSizeR β ≤ K) (hU : P.objR β ≤ ofRat cutoff) :
    let ν' := simpruneStep c_lo g_hi K cutoff ν μ
    ConsistentR ν' β ∧ ofRat (R := R) (cachedCardDualObj c_lo g_hi ν' K μ') ≤ P.objR β := by
  have hcached_R : ∀ (ν_a : Fin p → NodeState) (μ_a : Rat), 0 ≤ μ_a →
      ConsistentR ν_a β → ofRat (R := R) (cachedCardDualObj c_lo g_hi ν_a K μ_a) ≤ P.objR β := by
    intro ν_a μ_a hμa hca
    apply le_of_forall_pos_lt; intro ε hε
    have hme0 : MinEffectFeasR (R := R) 0 β := fun i =>
      Or.inr (by rw [ofRat_zero]; exact absR_nonneg (β i))
    rcases P.exists_rat_approx_same_supp (R := R) Rat.le_refl β hβ hme0 hε with
      ⟨q, hq_feas, hq_supp, hq_card_eq, _, hnear⟩
    have hqc := consistent_of_supp_iff hca hq_supp
    have hqc_card : supportCount q ≤ K := by rw [hq_card_eq]; exact hcard
    have hbd : ofRat (R := R) (cachedCardDualObj c_lo g_hi ν_a K μ_a) ≤
        P.objR (fun j => ofRat (q j)) := by
      rw [P.objR_ofRat]; exact ofRat_le (hlb ν_a μ_a hμa q hq_feas hqc hqc_card)
    have := le_absR (P.objR (fun j => ofRat (q j)) - P.objR β); grind
  have hcons' : ConsistentR (simpruneStep c_lo g_hi K cutoff ν μ) β := by
    intro j; unfold simpruneStep
    cases hs : ν j with
    | fixed0 => exact ⟨fun _ => (hcons j).1 hs, fun hf => (by cases hf)⟩
    | fixed1 => exact ⟨fun hf => (by cases hf), fun _ => (hcons j).2 hs⟩
    | undec =>
      by_cases hsat : K ≤ nodeFixed1Count ν
      · simp only [hsat, ↓reduceIte]
        refine ⟨fun _ => ?_, fun hf => (by cases hf)⟩
        have hme0 : MinEffectFeasR (R := R) 0 β := fun i =>
          Or.inr (by rw [ofRat_zero]; exact absR_nonneg (β i))
        rcases P.exists_rat_approx_same_supp (R := R) Rat.le_refl β hβ hme0 (zero_lt_one (R := R))
          with ⟨q, _, hq_supp, hq_card_eq, _, _⟩
        have hqc := consistent_of_supp_iff hcons hq_supp
        have hqc_card : supportCount q ≤ K := by rw [hq_card_eq]; exact hcard
        have hle1 := consistent_fixed1_le_supportCount hqc
        exact (hq_supp j).mp ((l0_card_collapse_eq (by omega) hqc hqc_card).1 j hs)
      · simp only [hsat, ↓reduceIte]
        have hltK : nodeFixed1Count ν < K := by omega
        by_cases h0 : g_hi j + (cutoff - cachedCardDualObj c_lo g_hi ν K μ) < μ
        · simp only [h0, ↓reduceIte]
          refine ⟨fun _ => ?_, fun hf => (by cases hf)⟩
          by_cases hbz : β j = 0
          · exact hbz
          · exfalso
            have hcons1 : ConsistentR (setAssign ν j .fixed1) β := fun i => by
              unfold setAssign; by_cases hij : i = j
              · subst hij; simp only [↓reduceIte]; exact ⟨fun hf => (by cases hf), fun _ => hbz⟩
              · simp [hij]; exact hcons i
            have hbd := hcached_R (setAssign ν j .fixed1) μ hμ hcons1
            rw [cachedCardDualObj_fix1_eq c_lo g_hi hltK μ hs] at hbd
            have := (ofRat_le_iff (R := R)).mp (le_trans hbd hU)
            have := L0BwenProb.rat_max_ge_right 0 (μ - g_hi j); grind
        · simp only [h0, ↓reduceIte]
          by_cases h1 : μ + (cutoff - cachedCardDualObj c_lo g_hi ν K μ) < g_hi j
          · simp only [h1, ↓reduceIte]
            refine ⟨fun hf => (by cases hf), fun _ hbz => ?_⟩
            have hcons0 : ConsistentR (setAssign ν j .fixed0) β := fun i => by
              unfold setAssign; by_cases hij : i = j
              · subst hij; simp only [↓reduceIte]; exact ⟨fun _ => hbz, fun hf => (by cases hf)⟩
              · simp [hij]; exact hcons i
            have hbd := hcached_R (setAssign ν j .fixed0) μ hμ hcons0
            rw [cachedCardDualObj_fix0_eq c_lo g_hi ν K μ hs] at hbd
            have := (ofRat_le_iff (R := R)).mp (le_trans hbd hU)
            have := L0BwenProb.rat_max_ge_right 0 (g_hi j - μ); grind
          · simp only [h1, ↓reduceIte]; exact ⟨fun hf => (by cases hf), fun hf => (by cases hf)⟩
  exact ⟨hcons', hcached_R _ μ' hμ' hcons'⟩

/-- **`EL0PS-2` Theorem 1 (`[ArchimedeanField R]`) — Single `μ`-Cascade Step Lift:** -/
public theorem l0_el0ps_mu_cascade_step_sound_R {R : Type u} [ArchimedeanField R]
    {m p : Nat} (P : L0BwenProb m p)
    {c_lo : Rat} {g_hi : Fin p → Rat} {θ : RVec m}
    (hc : c_lo ≤ dot P.y θ - (1 / 2) * normSq θ)
    (hg : ∀ j : Fin p, P.conjCoord j (P.xtVec θ j) - P.lam0 j ≤ g_hi j)
    {ν : Fin p → NodeState} {K : Nat} {cutoff μ μ' : Rat} (hμ : 0 ≤ μ) (hμ' : 0 ≤ μ')
    {β : Fin p → R} (hβ : P.toBwenProblem.BoxFeasR β) (hcons : ConsistentR ν β)
    (hcard : supportSizeR β ≤ K) (hU : P.objR β ≤ ofRat cutoff) :
    let ν' := simpruneStep c_lo g_hi K cutoff ν μ
    ConsistentR ν' β ∧ ofRat (R := R) (cachedCardDualObj c_lo g_hi ν' K μ') ≤ P.objR β :=
  simpruneStep_master_sound_R P
    (fun ν_a μ_a hμa _q hqf hqc hqcard =>
      Rat.le_trans (cachedCardDualObj_le_cardNodeDualObj P hc hg ν_a K μ_a)
        (Rat.le_trans (P.l0_card_mu_weak_duality hqf hqc hqcard θ hμa).1
          (P.l0_card_mu_weak_duality hqf hqc hqcard θ hμa).2))
    hμ hμ' hβ hcons hcard hU

/-- **`EL0PS-2` Theorem 1 (`ℚ^p`) — Single `r_rem` `μ`-Cascade Step Soundness:** -/
public theorem l0_el0ps_mu_cascade_step_sound {m p : Nat} (P : L0BwenProb m p)
    {c_lo : Rat} {g_hi : Fin p → Rat} {θ : RVec m}
    (hc : c_lo ≤ dot P.y θ - (1 / 2) * normSq θ)
    (hg : ∀ j : Fin p, P.conjCoord j (P.xtVec θ j) - P.lam0 j ≤ g_hi j)
    {ν : Fin p → NodeState} {K : Nat} {cutoff μ μ' : Rat} (hμ : 0 ≤ μ) (hμ' : 0 ≤ μ') :
    let ν' := simpruneStep c_lo g_hi K cutoff ν μ
    ScreenRefines ν ν' ∧
    K - nodeFixed1Count ν' ≤ K - nodeFixed1Count ν ∧
    (∀ β : RVec p, P.BoxFeas β → Consistent ν β → supportCount β ≤ K →
      P.primalL0Obj β ≤ cutoff →
      Consistent ν' β ∧ cachedCardDualObj c_lo g_hi ν' K μ' ≤ P.primalL0Obj β) := by
  have href := simpruneStep_refines c_lo g_hi K cutoff ν μ
  have ⟨_, hf1_le, _, _⟩ := screenRefines_counts href
  refine ⟨href, by omega, fun β hβ hcons hcard hU => ?_⟩
  have hobj : P.objR (R := Rat) β = P.primalL0Obj β := P.objR_ofRat (R := Rat) β
  have hsz : supportSizeR (R := Rat) β = supportCount β :=
    L0BwenProb.supportSizeR_ofRat (R := Rat) β
  have hr := l0_el0ps_mu_cascade_step_sound_R (R := Rat) (β := β) P hc hg (ν := ν) (K := K)
    (cutoff := cutoff) hμ hμ' ((P.toBwenProblem.boxFeasR_ofRat_iff (R := Rat) β).mpr hβ) hcons
    (hsz ▸ hcard) (by rw [hobj]; exact hU)
  dsimp only [ofRat, id] at hr; rw [hobj] at hr; exact hr

/-- **`EL0PS-2` Theorem 2 (`[ArchimedeanField R]`) — Iterated `k`-Step `μ`-Cascade Lift:** -/
public theorem l0_el0ps_mu_cascade_iter_sound_R {R : Type u} [ArchimedeanField R]
    {m p : Nat} (P : L0BwenProb m p)
    {c_lo : Rat} {g_hi : Fin p → Rat} {θ : RVec m}
    (hc : c_lo ≤ dot P.y θ - (1 / 2) * normSq θ)
    (hg : ∀ j : Fin p, P.conjCoord j (P.xtVec θ j) - P.lam0 j ≤ g_hi j)
    (ν₀ : Fin p → NodeState) (K : Nat) (cutoff : Rat)
    (μs : List Rat) (hμs : ∀ μ ∈ μs, 0 ≤ μ)
    {μ_final : Rat} (hμf : 0 ≤ μ_final)
    {β : Fin p → R} (hβ : P.toBwenProblem.BoxFeasR β) (hcons : ConsistentR ν₀ β)
    (hcard : supportSizeR β ≤ K) (hU : P.objR β ≤ ofRat cutoff) :
    let ν_end := iterSimprune c_lo g_hi K cutoff ν₀ μs
    ConsistentR ν_end β ∧
      ofRat (R := R) (cachedCardDualObj c_lo g_hi ν_end K μ_final) ≤ P.objR β := by
  induction μs generalizing ν₀ with
  | nil =>
    unfold iterSimprune; simp only [List.foldl_nil]
    refine ⟨hcons, ?_⟩
    apply le_of_forall_pos_lt; intro ε hε
    have hme0 : MinEffectFeasR (R := R) 0 β := fun i =>
      Or.inr (by rw [ofRat_zero]; exact absR_nonneg (β i))
    rcases P.exists_rat_approx_same_supp (R := R) Rat.le_refl β hβ hme0 hε with
      ⟨q, hq_feas, hq_supp, hq_card_eq, _, hnear⟩
    have hqc := consistent_of_supp_iff hcons hq_supp
    have hqc_card : supportCount q ≤ K := by rw [hq_card_eq]; exact hcard
    have hwd := P.l0_card_mu_weak_duality hq_feas hqc hqc_card θ hμf
    have hle := cachedCardDualObj_le_cardNodeDualObj P hc hg ν₀ K μ_final
    have hbd : ofRat (R := R) (cachedCardDualObj c_lo g_hi ν₀ K μ_final) ≤
        P.objR (fun j => ofRat (q j)) := by
      rw [P.objR_ofRat]; exact ofRat_le (by grind)
    have := le_absR (P.objR (fun j => ofRat (q j)) - P.objR β); grind
  | cons μ tail ih =>
    unfold iterSimprune; simp only [List.foldl_cons]
    have hμ0 : 0 ≤ μ := hμs μ List.mem_cons_self
    have hstep := l0_el0ps_mu_cascade_step_sound_R P hc hg (ν := ν₀) (K := K) (cutoff := cutoff)
      hμ0 hμf hβ hcons hcard hU
    exact ih (simpruneStep c_lo g_hi K cutoff ν₀ μ)
      (fun m hm => hμs m (List.mem_cons_of_mem μ hm)) hstep.1

/-- **`EL0PS-2` Theorem 2 (`ℚ^p`) — Finite `k`-Step Iterated `μ`-Cascade (`iterSimprune`):** -/
public theorem l0_el0ps_mu_cascade_iter_sound {m p : Nat} (P : L0BwenProb m p)
    {c_lo : Rat} {g_hi : Fin p → Rat} {θ : RVec m}
    (hc : c_lo ≤ dot P.y θ - (1 / 2) * normSq θ)
    (hg : ∀ j : Fin p, P.conjCoord j (P.xtVec θ j) - P.lam0 j ≤ g_hi j)
    (ν₀ : Fin p → NodeState) (K : Nat) (cutoff : Rat)
    (μs : List Rat) (hμs : ∀ μ ∈ μs, 0 ≤ μ)
    {μ_final : Rat} (hμf : 0 ≤ μ_final)
    (rest : List (Fin p → NodeState)) :
    let ν_end := iterSimprune c_lo g_hi K cutoff ν₀ μs
    ScreenRefines ν₀ ν_end ∧
    stackCardPotential K (ν_end :: rest) ≤ stackCardPotential K (ν₀ :: rest) ∧
    (∀ β : RVec p, P.BoxFeas β → Consistent ν₀ β → supportCount β ≤ K →
      P.primalL0Obj β ≤ cutoff →
      Consistent ν_end β ∧ cachedCardDualObj c_lo g_hi ν_end K μ_final ≤ P.primalL0Obj β) := by
  have href := iterSimprune_refines c_lo g_hi K cutoff ν₀ μs
  refine ⟨href, stackCardPotential_screen K href rest, fun β hβ hcons hcard hU => ?_⟩
  have hobj : P.objR (R := Rat) β = P.primalL0Obj β := P.objR_ofRat (R := Rat) β
  have hsz : supportSizeR (R := Rat) β = supportCount β :=
    L0BwenProb.supportSizeR_ofRat (R := Rat) β
  have hr := l0_el0ps_mu_cascade_iter_sound_R (R := Rat) (β := β) P hc hg ν₀ K cutoff μs hμs hμf
    ((P.toBwenProblem.boxFeasR_ofRat_iff (R := Rat) β).mpr hβ) hcons
    (hsz ▸ hcard) (by rw [hobj]; exact hU)
  dsimp only [ofRat, id] at hr; rw [hobj] at hr; exact hr

/-- **`EL0PS-2` Top-`M` Rashomon Pool Preservation (`L0TopMPoolInv`):**
Running `iterSimprune` for any number of rounds at cutoff `U_M = pool[M - 1].pHi` preserves
`L0TopMPoolInv`! -/
public theorem l0_el0ps_mu_cascade_topm_screen {m p : Nat} {P : L0BwenProb m p}
    {mode : CardMode} {M : Nat} {pool : TopMPool p} {tol U_M c_lo : Rat}
    {g_hi : Fin p → Rat} {θ : RVec m}
    {ν : Fin p → NodeState} {rest : List (Fin p → NodeState)}
    (hinv : L0TopMPoolInv P mode M pool tol (ν :: rest))
    (hthresh : poolThreshold M pool = some U_M) (htol : 0 ≤ tol)
    (hc : c_lo ≤ dot P.y θ - (1 / 2) * normSq θ)
    (hg : ∀ j : Fin p, P.conjCoord j (P.xtVec θ j) - P.lam0 j ≤ g_hi j)
    (μs : List Rat) (hμs : ∀ μ ∈ μs, 0 ≤ μ) :
    L0TopMPoolInv P mode M pool tol
      (iterSimprune c_lo g_hi mode.cap U_M ν μs :: rest) := by
  have ⟨hMpos, _, hUeq⟩ := poolThreshold_eq_some_iff.mp hthresh
  have hfull : pool.len = M := by have := hinv.1.1; omega
  refine ⟨hinv.1, fun β hβ hmode => ?_⟩
  rcases hinv.2 β hβ hmode with hpool | ⟨b, hb, hcons⟩ | hcut
  · exact Or.inl hpool
  · simp only [List.mem_cons] at hb
    rcases hb with rfl | hrest
    · by_cases hU : P.primalL0Obj β ≤ U_M
      · have hiter := (l0_el0ps_mu_cascade_iter_sound P hc hg b mode.cap U_M μs hμs
          (μ_final := 0) Rat.le_refl rest).2.2 β hβ hcons (cardFeas_le_cap hmode) hU
        exact Or.inr (Or.inl ⟨iterSimprune c_lo g_hi mode.cap U_M b μs, by simp, hiter.1⟩)
      · exact Or.inr (Or.inr ⟨hfull, hMpos, by grind⟩)
    · exact Or.inr (Or.inl ⟨b, List.mem_cons_of_mem _ hrest, hcons⟩)
  · exact Or.inr (Or.inr hcut)

end

/-! ## 4. `EL0PS-4` — Kelley Outer-Approximation Multi-Cut Aggregated Dual & Screening -/

/-- Quadratic data-fit dual term `⟨y, θ⟩ - ½ ‖θ‖₂²`. -/
@[expose] public def dataFitDual {m : Nat} (y θ : RVec m) : Rat :=
  dot y θ - (1 / 2) * normSq θ

/-- Kelley `w`-aggregated multi-cut data-fit constant `c_agg := ∑_t w_t * dataFitDual(y, θ_t)`. -/
@[expose] public def kelleyDataFit {m T : Nat} (y : RVec m) (w : Fin T → Rat)
    (θ : Fin T → RVec m) : Rat :=
  finSum fun t => w t * dataFitDual y (θ t)

/-- Kelley `w`-aggregated per-column net conjugate
`g_agg j := ∑_t w_t * (h_j*(X_jᵀ θ_t) - λ_{0,j})`. -/
@[expose] public def kelleyCoordGain {m p T : Nat} (P : L0BwenProb m p) (w : Fin T → Rat)
    (θ : Fin T → RVec m) (j : Fin p) : Rat :=
  finSum fun t => w t * (P.conjCoord j (P.xtVec (θ t) j) - P.lam0 j)

/-- Exact zero-sorting `TopSum_r` DP over `l : List α` filtered by `pred : α → Bool`. -/
@[expose] public def listTopSumWhere {α : Type} (pred : α → Bool) (g : α → Rat) :
    Nat → List α → Rat
  | 0, _ => 0
  | _ + 1, [] => 0
  | r + 1, x :: xs =>
    if pred x then
      max (listTopSumWhere pred g (r + 1) xs) (max 0 (g x) + listTopSumWhere pred g r xs)
    else
      listTopSumWhere pred g (r + 1) xs

/-- Exact `TopSum_r(FREE, g)` over undecided coordinates `ν j = .undec`. -/
@[expose] public def topSumFree {p : Nat} (ν : Fin p → NodeState) (r : Nat)
    (g : Fin p → Rat) : Rat :=
  listTopSumWhere (fun j => ν j == .undec) g r (List.finRange p)

/-- Kelley multi-cut `TopSum_r` cardinality dual bound:
`c_agg_lo - ∑_{j ∈ FIX1} g_agg_hi j - TopSum_r(FREE, g_agg_hi)`. -/
@[expose] public def kelleyTopSumDualObj {p : Nat} (c_agg_lo : Rat) (g_agg_hi : Fin p → Rat)
    (ν : Fin p → NodeState) (K : Nat) : Rat :=
  c_agg_lo - finSum (fun j => if ν j = .fixed1 then g_agg_hi j else 0) -
    topSumFree ν (K - nodeFixed1Count ν) g_agg_hi

/-- Kelley multi-cut `μ`-shifted cardinality dual bound:
`c_agg_lo - (K - |S₁|) * μ - ∑_{j ∈ FIX1} g_agg_hi j - ∑_{j ∈ FREE} max(0, g_agg_hi j - μ)`. -/
public abbrev kelleyMuDualObj {p : Nat} (c_agg_lo : Rat) (g_agg_hi : Fin p → Rat)
    (ν : Fin p → NodeState) (K : Nat) (μ : Rat) : Rat :=
  cachedCardDualObj c_agg_lo g_agg_hi ν K μ

/-- Kelley multi-cut `COMP_DISTINCT` cluster-max `TopSum_r` dual bound. -/
@[expose] public def kelleyClusterTopSumDualObj {p nComp : Nat} (compId : Fin p → Fin nComp)
    (c_agg_lo : Rat) (g_agg_hi : Fin p → Rat) (ν : Fin p → NodeState) (K : Nat) : Rat :=
  c_agg_lo - finSum (fun j => if ν j = .fixed1 then g_agg_hi j else 0) -
    listTopSumWhere (fun _ => true) (clusterGain compId ν g_agg_hi)
      (K - nodeFixed1Count ν) (List.finRange nComp)

/-- Kelley multi-cut `COMP_DISTINCT` cluster-max `μ`-shifted dual bound. -/
@[expose] public def kelleyClusterMuDualObj {p nComp : Nat} (compId : Fin p → Fin nComp)
    (c_agg_lo : Rat) (g_agg_hi : Fin p → Rat) (ν : Fin p → NodeState) (K : Nat)
    (μ : Rat) : Rat :=
  c_agg_lo - ((K - nodeFixed1Count ν : Nat) : Rat) * μ -
    finSum (fun j => if ν j = .fixed1 then g_agg_hi j else 0) -
    finSum (fun c : Fin nComp => max 0 (clusterGain compId ν g_agg_hi c - μ))

private theorem list_foldl_add_shift_rat {α : Type} (l : List α) (f : α → Rat) (init : Rat) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => grind
  | cons a t ih => simp only [List.foldl_cons]; rw [ih (init + f a), ih (0 + f a)]; grind

private theorem list_foldl_cnt_shift {α : Type} (l : List α) (S : α → Bool) (init : Nat) :
    l.foldl (fun acc x => if S x then acc + 1 else acc) init =
      init + l.foldl (fun acc x => if S x then acc + 1 else acc) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons]
    cases S a with
    | true => simp only [↓reduceIte]; rw [ih (init + 1), ih 1]; omega
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; rw [ih init]

private theorem listTopSumWhere_nonneg {α : Type} (pred : α → Bool) (g : α → Rat)
    (r : Nat) (l : List α) : 0 ≤ listTopSumWhere pred g r l := by
  induction l generalizing r with
  | nil => cases r <;> simp [listTopSumWhere]
  | cons x xs ih =>
    cases r with
    | zero => simp [listTopSumWhere]
    | succ r' =>
      change 0 ≤ if pred x then
        max (listTopSumWhere pred g (r' + 1) xs) (max 0 (g x) + listTopSumWhere pred g r' xs)
      else listTopSumWhere pred g (r' + 1) xs
      split
      · exact Rat.le_trans (ih (r' + 1)) (L0BwenProb.rat_max_ge_left _ _)
      · exact ih (r' + 1)

private theorem listTopSumWhere_ge_subset {α : Type} (pred S : α → Bool) (g : α → Rat)
    (l : List α) (r : Nat) (hsub : ∀ x ∈ l, S x = true → pred x = true)
    (hcnt : l.foldl (fun acc x => if S x then acc + 1 else acc) 0 ≤ r) :
    l.foldl (fun acc x => acc + if S x then g x else 0) 0 ≤ listTopSumWhere pred g r l := by
  induction l generalizing r with
  | nil => simp only [List.foldl_nil]; exact listTopSumWhere_nonneg pred g r []
  | cons x xs ih =>
    simp only [List.foldl_cons] at hcnt ⊢
    rw [list_foldl_add_shift_rat]
    have hsub' : ∀ y ∈ xs, S y = true → pred y = true :=
      fun y hy => hsub y (List.mem_cons_of_mem x hy)
    cases hSx : S x with
    | false =>
      simp only [hSx, Bool.false_eq_true, ↓reduceIte] at hcnt ⊢
      have ih1 := ih r hsub' hcnt
      cases r with
      | zero =>
        simp only [listTopSumWhere] at ih1 ⊢
        grind
      | succ r' =>
        have hstep : listTopSumWhere pred g (r' + 1) xs ≤
            listTopSumWhere pred g (r' + 1) (x :: xs) := by
          change _ ≤ if pred x then
            max (listTopSumWhere pred g (r' + 1) xs) (max 0 (g x) + listTopSumWhere pred g r' xs)
          else listTopSumWhere pred g (r' + 1) xs
          split
          · exact L0BwenProb.rat_max_ge_left _ _
          · exact Rat.le_refl
        grind
    | true =>
      have hpx := hsub x List.mem_cons_self hSx
      simp only [hSx, ↓reduceIte] at hcnt ⊢
      rw [list_foldl_cnt_shift xs S 1] at hcnt
      cases r with
      | zero => omega
      | succ r' =>
        have ih1 := ih r' hsub' (by omega)
        have hstep : max 0 (g x) + listTopSumWhere pred g r' xs ≤
            listTopSumWhere pred g (r' + 1) (x :: xs) := by
          change _ ≤ if pred x then
            max (listTopSumWhere pred g (r' + 1) xs) (max 0 (g x) + listTopSumWhere pred g r' xs)
          else listTopSumWhere pred g (r' + 1) xs
          simp only [hpx, ↓reduceIte]; exact L0BwenProb.rat_max_ge_right _ _
        have hg0 := L0BwenProb.rat_max_ge_right 0 (g x)
        grind

private theorem listTopSumWhere_le_mu_shift {α : Type} (pred : α → Bool) (g : α → Rat)
    (l : List α) (r : Nat) {μ : Rat} (hμ : 0 ≤ μ) :
    listTopSumWhere pred g r l ≤
      (r : Rat) * μ + l.foldl (fun acc x => acc + if pred x then max 0 (g x - μ) else 0) 0 := by
  induction l generalizing r with
  | nil =>
    have hm := Rat.mul_nonneg (Rat.natCast_nonneg (a := r)) hμ
    cases r <;> simp only [listTopSumWhere, List.foldl_nil] <;> grind
  | cons x xs ih =>
    simp only [List.foldl_cons]; rw [list_foldl_add_shift_rat]
    cases r with
    | zero =>
      simp only [listTopSumWhere]
      have h1 : (0 : Rat) ≤ if pred x then max 0 (g x - μ) else 0 := by
        split
        · exact L0BwenProb.rat_max_ge_left 0 _
        · exact Rat.le_refl
      have h2 := ih 0; simp only [listTopSumWhere] at h2; grind
    | succ r' =>
      change (if pred x then
          max (listTopSumWhere pred g (r' + 1) xs) (max 0 (g x) + listTopSumWhere pred g r' xs)
        else listTopSumWhere pred g (r' + 1) xs) ≤ _
      cases hpx : pred x with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have ih1 := ih (r' + 1); grind
      | true =>
        simp only [↓reduceIte]
        have ih1 := ih (r' + 1)
        have ih0 := ih r'
        have hrc : ((r' + 1 : Nat) : Rat) * μ = (r' : Rat) * μ + μ := by
          rw [Rat.natCast_add]; grind
        have hmx0 := L0BwenProb.rat_max_ge_left 0 (g x - μ)
        have hmx_le : max 0 (g x) ≤ μ + max 0 (g x - μ) := by
          rw [rat_add_max_zero]
          exact rat_max_le (by grind) (L0BwenProb.rat_max_ge_right μ (g x))
        exact rat_max_le (by grind) (by grind)

private theorem listTopSumWhere_convex_comb {α : Type} {T : Nat} (pred : α → Bool)
    (w : Fin T → Rat) (hw : ∀ t, 0 ≤ w t) (gs : Fin T → α → Rat) (l : List α) (r : Nat) :
    listTopSumWhere pred (fun x => finSum fun t => w t * gs t x) r l ≤
      finSum (fun t => w t * listTopSumWhere pred (gs t) r l) := by
  induction l generalizing r with
  | nil =>
    cases r <;> simp only [listTopSumWhere] <;>
      exact finSum_nonneg fun t => Rat.mul_nonneg (hw t) Rat.le_refl
  | cons x xs ih =>
    cases r with
    | zero =>
      simp only [listTopSumWhere]
      exact finSum_nonneg fun t => Rat.mul_nonneg (hw t) Rat.le_refl
    | succ r' =>
      have hcons_eq : ∀ (f : α → Rat),
          listTopSumWhere pred f (r' + 1) (x :: xs) =
            if pred x then
              max (listTopSumWhere pred f (r' + 1) xs) (max 0 (f x) + listTopSumWhere pred f r' xs)
            else listTopSumWhere pred f (r' + 1) xs := fun _ => rfl
      rw [hcons_eq]
      cases hpx : pred x with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [finSum_congr (g := fun t => w t * listTopSumWhere pred (gs t) (r' + 1) xs)
          (fun t => by rw [hcons_eq (gs t), hpx]; rfl)]
        exact ih (r' + 1)
      | true =>
        simp only [↓reduceIte]
        have ih1 := ih (r' + 1)
        have ih0 := ih r'
        have hb1 : listTopSumWhere pred (fun y => finSum fun t => w t * gs t y) (r' + 1) xs ≤
            finSum (fun t => w t * listTopSumWhere pred (gs t) (r' + 1) (x :: xs)) := by
          refine Rat.le_trans ih1 (finSum_le fun t => Rat.mul_le_mul_of_nonneg_left ?_ (hw t))
          rw [hcons_eq (gs t), hpx]; simp only [↓reduceIte]
          exact L0BwenProb.rat_max_ge_left _ _
        have hmx : max 0 (finSum fun t => w t * gs t x) ≤
            finSum (fun t => w t * max 0 (gs t x)) :=
          rat_max_le
            (finSum_nonneg fun t => Rat.mul_nonneg (hw t) (L0BwenProb.rat_max_ge_left 0 _))
            (finSum_le fun t =>
              Rat.mul_le_mul_of_nonneg_left (L0BwenProb.rat_max_ge_right 0 _) (hw t))
        have hb2 : max 0 (finSum fun t => w t * gs t x) +
            listTopSumWhere pred (fun y => finSum fun t => w t * gs t y) r' xs ≤
            finSum (fun t => w t * listTopSumWhere pred (gs t) (r' + 1) (x :: xs)) := by
          have hadd : finSum (fun t => w t * max 0 (gs t x)) +
              finSum (fun t => w t * listTopSumWhere pred (gs t) r' xs) =
              finSum (fun t =>
                w t * (max 0 (gs t x) + listTopSumWhere pred (gs t) r' xs)) := by
            rw [← finSum_add]; exact finSum_congr fun t => by grind
          have hle_r : finSum (fun t =>
                w t * (max 0 (gs t x) + listTopSumWhere pred (gs t) r' xs)) ≤
              finSum (fun t => w t * listTopSumWhere pred (gs t) (r' + 1) (x :: xs)) := by
            refine finSum_le fun t => Rat.mul_le_mul_of_nonneg_left ?_ (hw t)
            rw [hcons_eq (gs t), hpx]; simp only [↓reduceIte]
            exact L0BwenProb.rat_max_ge_right _ _
          grind
        exact rat_max_le hb1 hb2

private theorem kelley_primal_lower_decomp {m p T : Nat} (P : L0BwenProb m p)
    {w : Fin T → Rat} (hw : ∀ t, 0 ≤ w t) (hw1 : finSum w = 1) (θ : Fin T → RVec m)
    {c_agg_lo : Rat} {g_agg_hi : Fin p → Rat}
    (hc : c_agg_lo ≤ kelleyDataFit P.y w θ)
    (hg : ∀ j : Fin p, kelleyCoordGain P w θ j ≤ g_agg_hi j)
    {ν : Fin p → NodeState} {β : RVec p} (hβ : P.BoxFeas β) (hcons : Consistent ν β) :
    c_agg_lo - finSum (fun j => if ν j = .fixed1 then g_agg_hi j else 0) -
      finSum (fun j => if ν j = .undec ∧ β j ≠ 0 then g_agg_hi j else 0) ≤
      P.primalL0Obj β := by
  let v_agg : Fin p → Rat := fun j => finSum fun t => w t * P.xtVec (θ t) j
  have hfit_t : ∀ t : Fin T,
      dataFitDual P.y (θ t) ≤ (1 / 2) * normSq (P.res β) +
        finSum (fun j => β j * P.xtVec (θ t) j) := fun t => by
    have hdot : dot (P.res β) (θ t) = dot P.y (θ t) - dot (P.matVec β) (θ t) := by
      unfold dot BwenProblem.res vecSub; rw [← finSum_sub]
      exact finSum_congr fun i => by grind
    have hns : normSq (vecSub (P.res β) (θ t)) =
        normSq (P.res β) - 2 * dot (P.res β) (θ t) + normSq (θ t) := by
      unfold normSq dot vecSub ratSq
      rw [finSum_congr (g := fun i => P.res β i * P.res β i +
          ((-2) * (P.res β i * θ t i) + θ t i * θ t i)) (fun i => by grind),
        finSum_add, finSum_add, finSum_mul_left]; grind
    have hnn := normSq_nonneg (vecSub (P.res β) (θ t))
    rw [P.toBwenProblem.dot_matVec β (θ t)] at hdot
    unfold dataFitDual; grind
  have hfit_agg : kelleyDataFit P.y w θ ≤
      (1 / 2) * normSq (P.res β) + finSum (fun j => β j * v_agg j) := by
    unfold kelleyDataFit
    have h1 : finSum (fun t => w t * dataFitDual P.y (θ t)) ≤
        finSum (fun t => w t * ((1 / 2) * normSq (P.res β) +
          finSum (fun j => β j * P.xtVec (θ t) j))) :=
      finSum_le fun t => Rat.mul_le_mul_of_nonneg_left (hfit_t t) (hw t)
    have h2 : finSum (fun t => w t * ((1 / 2) * normSq (P.res β) +
          finSum (fun j => β j * P.xtVec (θ t) j))) =
        finSum (fun t => w t * ((1 / 2) * normSq (P.res β))) +
        finSum (fun t => finSum (fun j => w t * (β j * P.xtVec (θ t) j))) := by
      rw [← finSum_add]; refine finSum_congr fun t => ?_
      rw [Rat.mul_add, ← finSum_mul_left]
    have h3 : finSum (fun t => w t * ((1 / 2) * normSq (P.res β))) =
        (1 / 2) * normSq (P.res β) := by
      rw [finSum_congr (g := fun t => ((1 / 2) * normSq (P.res β)) * w t) (fun _ => by grind),
        finSum_mul_left, hw1]; grind
    have h4 : finSum (fun t => finSum (fun j => w t * (β j * P.xtVec (θ t) j))) =
        finSum (fun j => β j * v_agg j) := by
      rw [finSum_swap]; refine finSum_congr fun j => ?_
      dsimp only [v_agg]; rw [← finSum_mul_left]
      exact finSum_congr fun t => by grind
    grind
  have hcoord : ∀ j : Fin p, β j ≠ 0 →
      β j * v_agg j - P.primalL0Coord j (β j) ≤ g_agg_hi j := fun j hnz => by
    have ht : ∀ t : Fin T,
        w t * (β j * P.xtVec (θ t) j - P.primalL0Coord j (β j)) ≤
        w t * (P.conjCoord j (P.xtVec (θ t) j) - P.lam0 j) := fun t => by
      refine Rat.mul_le_mul_of_nonneg_left ?_ (hw t)
      unfold L0BwenProb.primalL0Coord; simp only [hnz, ↓reduceIte]
      have hf := P.toBwenProblem.penCoord_fenchel_ineq j (P.xtVec (θ t) j) (hβ j); grind
    have hs := finSum_le ht
    have hL : finSum (fun t => w t * (β j * P.xtVec (θ t) j - P.primalL0Coord j (β j))) =
        β j * v_agg j - P.primalL0Coord j (β j) := by
      rw [finSum_congr (g := fun t => β j * (w t * P.xtVec (θ t) j) -
          P.primalL0Coord j (β j) * w t) (fun _ => by grind),
        finSum_sub, finSum_mul_left, finSum_mul_left, hw1]; dsimp only [v_agg]; grind
    have hgj := hg j; unfold kelleyCoordGain at hgj; grind
  have hsum_coord : finSum (fun j => β j * v_agg j - P.primalL0Coord j (β j)) ≤
      finSum (fun j => if ν j = .fixed1 then g_agg_hi j else 0) +
      finSum (fun j => if ν j = .undec ∧ β j ≠ 0 then g_agg_hi j else 0) := by
    rw [← finSum_add]; refine finSum_le fun j => ?_
    cases hs : ν j with
    | fixed0 =>
      have hz := (hcons j).1 hs; rw [hz]; unfold L0BwenProb.primalL0Coord
      rw [P.penCoord_zero j]; simp; grind
    | fixed1 =>
      have hnz := (hcons j).2 hs
      have hne1u : (NodeState.fixed1 = NodeState.undec) = False := by decide
      simp only [↓reduceIte, hne1u, false_and]; have := hcoord j hnz; grind
    | undec =>
      by_cases h0 : β j = 0
      · rw [h0]; unfold L0BwenProb.primalL0Coord; rw [P.penCoord_zero j]; simp; grind
      · have hneu1 : (NodeState.undec = NodeState.fixed1) = False := by decide
        simp only [hneu1, h0, ne_eq, not_false_eq_true, true_and, ↓reduceIte]
        have := hcoord j h0; grind
  rw [finSum_sub] at hsum_coord
  unfold L0BwenProb.primalL0Obj; grind

public section

/-- **`EL0PS-4` Theorem 1 (`ℚ^p`) — Kelley Multi-Cut Aggregated Weak Duality (`TopSum_r` & `μ`):**
For ANY `T ≥ 1` dual cuts `θ : Fin T → RVec m`, simplex weights `w` (`∀ t, 0 ≤ w t`, `∑_t w_t = 1`),
outward-rounded bounds `c_agg_lo ≤ c_agg` and `g_agg_hi ≥ g_agg`, ANY `0 ≤ μ`, and EVERY
node-feasible `β` (`‖β‖₀ ≤ K`):
`kelleyMuDualObj ≤ kelleyTopSumDualObj ≤ P.primalL0Obj β`! -/
public theorem l0_el0ps_kelley_multicut_weak_duality {m p T : Nat} (P : L0BwenProb m p)
    {w : Fin T → Rat} (hw : ∀ t, 0 ≤ w t) (hw1 : finSum w = 1) (θ : Fin T → RVec m)
    {c_agg_lo : Rat} {g_agg_hi : Fin p → Rat}
    (hc : c_agg_lo ≤ kelleyDataFit P.y w θ)
    (hg : ∀ j : Fin p, kelleyCoordGain P w θ j ≤ g_agg_hi j)
    {ν : Fin p → NodeState} {K : Nat} {μ : Rat} (hμ : 0 ≤ μ) :
    kelleyMuDualObj c_agg_lo g_agg_hi ν K μ ≤ kelleyTopSumDualObj c_agg_lo g_agg_hi ν K ∧
    (∀ β : RVec p, P.BoxFeas β → Consistent ν β → supportCount β ≤ K →
      kelleyTopSumDualObj c_agg_lo g_agg_hi ν K ≤ P.primalL0Obj β ∧
      kelleyMuDualObj c_agg_lo g_agg_hi ν K μ ≤ P.primalL0Obj β) := by
  have hmu_le : kelleyMuDualObj c_agg_lo g_agg_hi ν K μ ≤
      kelleyTopSumDualObj c_agg_lo g_agg_hi ν K := by
    have hub := listTopSumWhere_le_mu_shift (fun j : Fin p => ν j == .undec) g_agg_hi
      (List.finRange p) (K - nodeFixed1Count ν) hμ
    have hsplit := cachedCardDualObj_eq_split c_agg_lo g_agg_hi ν K μ
    have hfold_eq : (List.finRange p).foldl (fun acc j =>
        acc + if (ν j == .undec) then max 0 (g_agg_hi j - μ) else 0) 0 =
        finSum (fun j : Fin p => if ν j = .undec then max 0 (g_agg_hi j - μ) else 0) :=
      finSum_congr fun j => by cases ν j <;> rfl
    rw [hfold_eq] at hub
    unfold kelleyMuDualObj kelleyTopSumDualObj topSumFree
    rw [hsplit]; grind
  refine ⟨hmu_le, fun β hβ hcons hcard => ?_⟩
  have hdec := kelley_primal_lower_decomp P hw hw1 θ hc hg hβ hcons
  let S : Fin p → Bool := fun j => (ν j == .undec) && (if β j = 0 then false else true)
  have hcnt : (List.finRange p).foldl (fun acc j => if S j then acc + 1 else acc) 0 ≤
      K - nodeFixed1Count ν := by
    have hsd := consistent_supportCount_decomp hcons
    change undecActiveCount ν β ≤ K - nodeFixed1Count ν; omega
  have hts := listTopSumWhere_ge_subset (fun j : Fin p => ν j == .undec) S g_agg_hi
    (List.finRange p) (K - nodeFixed1Count ν)
    (fun j _ hj => by dsimp only [S] at hj; simp only [Bool.and_eq_true] at hj; exact hj.1) hcnt
  have hS_eq : (List.finRange p).foldl (fun acc j => acc + if S j then g_agg_hi j else 0) 0 =
      finSum (fun j => if ν j = .undec ∧ β j ≠ 0 then g_agg_hi j else 0) :=
    finSum_congr fun j => by
      dsimp only [S]
      by_cases hu : ν j = .undec <;> by_cases h0 : β j = 0 <;> simp [hu, h0]
  rw [hS_eq] at hts
  unfold kelleyTopSumDualObj topSumFree at hmu_le ⊢
  exact ⟨by grind, by grind⟩

/-- **`EL0PS-4` Theorem 1 (`[ArchimedeanField R]`) — Kelley Multi-Cut Weak Duality Lift:** -/
public theorem l0_el0ps_kelley_multicut_weak_duality_R {R : Type u} [ArchimedeanField R]
    {m p T : Nat} (P : L0BwenProb m p)
    {w : Fin T → Rat} (hw : ∀ t, 0 ≤ w t) (hw1 : finSum w = 1) (θ : Fin T → RVec m)
    {c_agg_lo : Rat} {g_agg_hi : Fin p → Rat}
    (hc : c_agg_lo ≤ kelleyDataFit P.y w θ)
    (hg : ∀ j : Fin p, kelleyCoordGain P w θ j ≤ g_agg_hi j)
    {ν : Fin p → NodeState} {K : Nat} {μ : Rat} (hμ : 0 ≤ μ)
    {β : Fin p → R} (hβ : P.toBwenProblem.BoxFeasR β) (hcons : ConsistentR ν β)
    (hcard : supportSizeR β ≤ K) :
    ofRat (R := R) (kelleyMuDualObj c_agg_lo g_agg_hi ν K μ) ≤
      ofRat (kelleyTopSumDualObj c_agg_lo g_agg_hi ν K) ∧
    ofRat (R := R) (kelleyTopSumDualObj c_agg_lo g_agg_hi ν K) ≤ P.objR β := by
  have hQ := l0_el0ps_kelley_multicut_weak_duality P hw hw1 θ hc hg (ν := ν) (K := K) hμ
  refine ⟨ofRat_le hQ.1, ?_⟩
  apply le_of_forall_pos_lt; intro ε hε
  have hme0 : MinEffectFeasR (R := R) 0 β := fun i =>
    Or.inr (by rw [ofRat_zero]; exact absR_nonneg (β i))
  rcases P.exists_rat_approx_same_supp (R := R) Rat.le_refl β hβ hme0 hε with
    ⟨q, hq_feas, hq_supp, hq_card_eq, _, hnear⟩
  have hqc_card : supportCount q ≤ K := by rw [hq_card_eq]; exact hcard
  have hbd : ofRat (R := R) (kelleyTopSumDualObj c_agg_lo g_agg_hi ν K) ≤
      P.objR (fun j => ofRat (q j)) := by
    rw [P.objR_ofRat]
    exact ofRat_le (hQ.2 q hq_feas (consistent_of_supp_iff hcons hq_supp) hqc_card).1
  have := le_absR (P.objR (fun j => ofRat (q j)) - P.objR β); grind

/-- **`EL0PS-4` Theorem 1b (`ℚ^p` & `[ArchimedeanField R]`) — Kelley `COMP_DISTINCT` Cluster Weak
Duality (`TopSum_r` & `μ`-Shifted):** -/
public theorem l0_el0ps_kelley_cluster_weak_duality_R {R : Type u} [ArchimedeanField R]
    {m p nComp T : Nat} (P : L0BwenProb m p) (compId : Fin p → Fin nComp)
    {w : Fin T → Rat} (hw : ∀ t, 0 ≤ w t) (hw1 : finSum w = 1) (θ : Fin T → RVec m)
    {c_agg_lo : Rat} {g_agg_hi : Fin p → Rat}
    (hc : c_agg_lo ≤ kelleyDataFit P.y w θ)
    (hg : ∀ j : Fin p, kelleyCoordGain P w θ j ≤ g_agg_hi j)
    {ν : Fin p → NodeState} {K : Nat} {μ : Rat} (hμ : 0 ≤ μ)
    {β : Fin p → R} (hβ : P.toBwenProblem.BoxFeasR β) (hcons : ConsistentR ν β)
    (hcomp : CompDistinctFeasR compId β) (hcard : supportSizeR β ≤ K) :
    ofRat (R := R) (kelleyClusterMuDualObj compId c_agg_lo g_agg_hi ν K μ) ≤
      ofRat (kelleyClusterTopSumDualObj compId c_agg_lo g_agg_hi ν K) ∧
    ofRat (R := R) (kelleyClusterTopSumDualObj compId c_agg_lo g_agg_hi ν K) ≤ P.objR β := by
  have hmu_le : kelleyClusterMuDualObj compId c_agg_lo g_agg_hi ν K μ ≤
      kelleyClusterTopSumDualObj compId c_agg_lo g_agg_hi ν K := by
    unfold kelleyClusterMuDualObj kelleyClusterTopSumDualObj
    have hub := listTopSumWhere_le_mu_shift (fun (_ : Fin nComp) => true)
      (clusterGain compId ν g_agg_hi) (List.finRange nComp) (K - nodeFixed1Count ν) hμ
    simp only [↓reduceIte] at hub
    change listTopSumWhere _ _ _ _ ≤ _ + finSum _ at hub; grind
  refine ⟨ofRat_le hmu_le, ?_⟩
  apply le_of_forall_pos_lt; intro ε hε
  have hme0 : MinEffectFeasR (R := R) 0 β := fun i =>
    Or.inr (by rw [ofRat_zero]; exact absR_nonneg (β i))
  rcases P.exists_rat_approx_same_supp (R := R) Rat.le_refl β hβ hme0 hε with
    ⟨q, hq_feas, hq_supp, hq_card_eq, _, hnear⟩
  have hqc := consistent_of_supp_iff hcons hq_supp
  have hqcomp := compDistinct_of_supp_iff hcomp hq_supp
  have hqcard : supportCount q ≤ K := by rw [hq_card_eq]; exact hcard
  have hdec := kelley_primal_lower_decomp P hw hw1 θ hc hg hq_feas hqc
  let Scl : Fin nComp → Bool := fun c =>
    (List.finRange p).any (fun j =>
      (compId j == c) && (ν j == .undec) && (if q j = 0 then false else true))
  have hcnt_rat : (finCount Scl : Rat) ≤ (undecActiveCount ν q : Rat) := by
    unfold undecActiveCount
    rw [finCount_cast_rat, finCount_cast_rat]
    have h1 : finSum (fun c : Fin nComp => if Scl c then (1 : Rat) else 0) ≤
        finSum (fun c : Fin nComp => finSum (fun j : Fin p =>
          if compId j = c ∧ ν j = .undec ∧ q j ≠ 0 then (1 : Rat) else 0)) := by
      refine finSum_le fun c => ?_
      by_cases hsc : Scl c = true
      · simp only [hsc, ↓reduceIte]; dsimp only [Scl] at hsc; rw [List.any_eq_true] at hsc
        rcases hsc with ⟨j₀, _, hj0⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hj0
        have hnz0 : q j₀ ≠ 0 := fun hz => by simp [hz] at hj0
        have hle := finSum_le_of_nonneg_single
          (f := fun j : Fin p => if compId j = c ∧ ν j = .undec ∧ q j ≠ 0 then (1 : Rat) else 0)
          (fun j => by split <;> decide) j₀
        simpa [hj0.1.1, hj0.1.2, hnz0] using hle
      · simp only [hsc, Bool.false_eq_true, ↓reduceIte]
        exact finSum_nonneg fun _ => by split <;> decide
    have h2 : finSum (fun c : Fin nComp => finSum (fun j : Fin p =>
          if compId j = c ∧ ν j = .undec ∧ q j ≠ 0 then (1 : Rat) else 0)) =
        finSum (fun j : Fin p =>
          if ((ν j == .undec) && (if q j = 0 then false else true)) then (1 : Rat) else 0) := by
      rw [finSum_swap]; refine finSum_congr fun j => ?_
      rw [finSum_congr (g := fun c : Fin nComp =>
          if c = compId j then
            (if ν j = .undec ∧ q j ≠ 0 then (1 : Rat) else 0) else 0)
        (fun c => by by_cases h : c = compId j <;> simp [h, eq_comm]), finSum_ite_eq]
      cases ν j <;> by_cases hz : q j = 0 <;> simp [hz]
    grind
  have hcnt : (List.finRange nComp).foldl (fun acc c => if Scl c then acc + 1 else acc) 0 ≤
      K - nodeFixed1Count ν := by
    have hle_n : finCount Scl ≤ undecActiveCount ν q := Rat.natCast_le_natCast.mp hcnt_rat
    have hsd := consistent_supportCount_decomp hqc
    change finCount Scl ≤ K - nodeFixed1Count ν; omega
  have hts := listTopSumWhere_ge_subset (fun (_ : Fin nComp) => true) Scl
    (clusterGain compId ν g_agg_hi) (List.finRange nComp) (K - nodeFixed1Count ν)
    (fun _ _ _ => rfl) hcnt
  have hcl_ge : finSum (fun j : Fin p => if ν j = .undec ∧ q j ≠ 0 then g_agg_hi j else 0) ≤
      (List.finRange nComp).foldl
        (fun acc c => acc + if Scl c then clusterGain compId ν g_agg_hi c else 0) 0 := by
    change _ ≤ finSum _
    have hpart : finSum (fun j : Fin p => if ν j = .undec ∧ q j ≠ 0 then g_agg_hi j else 0) =
        finSum (fun c : Fin nComp => finSum (fun j : Fin p =>
          if compId j = c then (if ν j = .undec ∧ q j ≠ 0 then g_agg_hi j else 0) else 0)) := by
      rw [finSum_swap]; refine finSum_congr fun j => ?_
      rw [finSum_congr (g := fun c =>
          if c = compId j then (if ν j = .undec ∧ q j ≠ 0 then g_agg_hi j else 0) else 0)
        (fun c => by by_cases h : c = compId j <;> simp [h, eq_comm]), finSum_ite_eq]
    rw [hpart]; refine finSum_le fun c => ?_
    have hmono : ∀ (l' : List (Fin p)) (v : Rat),
        v ≤ l'.foldl (fun acc j =>
          if compId j == c && ν j == .undec then max acc (g_agg_hi j) else acc) v := by
      intro l'; induction l' with
      | nil => intro _; exact Rat.le_refl
      | cons b ts iht =>
        intro v; simp only [List.foldl_cons]; split
        · exact Rat.le_trans (L0BwenProb.rat_max_ge_left _ _) (iht _)
        · exact iht v
    by_cases hex : ∃ j₀ : Fin p, compId j₀ = c ∧ ν j₀ = .undec ∧ q j₀ ≠ 0
    · rcases hex with ⟨j₀, hc0, hu0, hnz0⟩
      have hsc : Scl c = true := by
        dsimp only [Scl]; rw [List.any_eq_true]
        exact ⟨j₀, List.mem_finRange j₀, by simp [hc0, hu0, hnz0]⟩
      have hnf1 : clusterHasFixed1 compId ν c = false := by
        cases h : clusterHasFixed1 compId ν c with
        | false => rfl
        | true =>
          exfalso; unfold clusterHasFixed1 at h; rw [List.any_eq_true] at h
          rcases h with ⟨i, _, hi⟩; simp only [Bool.and_eq_true, beq_iff_eq] at hi
          have hnzi := (hqc i).2 hi.2
          have hne : i ≠ j₀ := fun heq => by rw [heq, hu0] at hi; cases hi.2
          exact (hqcomp i j₀ hne (hi.1.trans hc0.symm)).elim hnzi hnz0
      have hsingle : finSum (fun j : Fin p =>
          if compId j = c then (if ν j = .undec ∧ q j ≠ 0 then g_agg_hi j else 0) else 0) =
          g_agg_hi j₀ := by
        rw [finSum_congr (g := fun j => if j = j₀ then g_agg_hi j₀ else 0) (fun j => by
          by_cases hj : j = j₀
          · subst hj; simp [hc0, hu0, hnz0]
          · simp only [hj, ↓reduceIte]
            by_cases hcj : compId j = c
            · rcases hqcomp j j₀ hj (hcj.trans hc0.symm) with hzj | hz0
              · simp [hcj, hzj]
              · exact absurd hz0 hnz0
            · simp [hcj]), finSum_ite_eq]
      rw [hsingle]; simp only [hsc, ↓reduceIte]
      unfold clusterGain; simp only [hnf1, Bool.false_eq_true, ↓reduceIte]
      have hmem : ∀ (l : List (Fin p)) (init : Rat), j₀ ∈ l →
          g_agg_hi j₀ ≤ l.foldl
            (fun acc j => if compId j == c && ν j == .undec then max acc (g_agg_hi j) else acc)
            init := by
        intro l; induction l with
        | nil => intro _ hm; cases hm
        | cons a t ih =>
          intro init hm; simp only [List.foldl_cons, List.mem_cons] at hm ⊢
          rcases hm with rfl | ht
          · simp only [hc0, beq_self_eq_true, hu0, Bool.and_self, ↓reduceIte]
            exact Rat.le_trans (L0BwenProb.rat_max_ge_right _ _) (hmono t _)
          · split <;> exact ih _ ht
      exact hmem (List.finRange p) 0 (List.mem_finRange j₀)
    · rw [finSum_congr (g := fun _ => (0 : Rat)) (fun j => by
        by_cases hcj : compId j = c
        · by_cases hu : ν j = .undec
          · by_cases hnz : q j = 0
            · simp [hcj, hnz]
            · exact False.elim (hex ⟨j, hcj, hu, hnz⟩)
          · simp [hcj, hu]
        · simp [hcj]), finSum_zero]
      by_cases hsc : Scl c = true
      · simp only [hsc, ↓reduceIte]; unfold clusterGain; split
        · exact Rat.le_refl
        · exact hmono (List.finRange p) 0
      · simp [hsc]
  have hrat_bd : kelleyClusterTopSumDualObj compId c_agg_lo g_agg_hi ν K ≤ P.primalL0Obj q := by
    unfold kelleyClusterTopSumDualObj; grind
  have hbd : ofRat (R := R) (kelleyClusterTopSumDualObj compId c_agg_lo g_agg_hi ν K) ≤
      P.objR (fun j => ofRat (q j)) := by
    rw [P.objR_ofRat]; exact ofRat_le hrat_bd
  have := le_absR (P.objR (fun j => ofRat (q j)) - P.objR β); grind

public theorem l0_el0ps_kelley_cluster_weak_duality {m p nComp T : Nat} (P : L0BwenProb m p)
    (compId : Fin p → Fin nComp) {w : Fin T → Rat} (hw : ∀ t, 0 ≤ w t) (hw1 : finSum w = 1)
    (θ : Fin T → RVec m) {c_agg_lo : Rat} {g_agg_hi : Fin p → Rat}
    (hc : c_agg_lo ≤ kelleyDataFit P.y w θ)
    (hg : ∀ j : Fin p, kelleyCoordGain P w θ j ≤ g_agg_hi j)
    {ν : Fin p → NodeState} {K : Nat} {μ : Rat} (hμ : 0 ≤ μ)
    {β : RVec p} (hβ : P.BoxFeas β) (hcons : Consistent ν β)
    (hcomp : CompDistinctFeas compId β) (hcard : supportCount β ≤ K) :
    kelleyClusterMuDualObj compId c_agg_lo g_agg_hi ν K μ ≤
      kelleyClusterTopSumDualObj compId c_agg_lo g_agg_hi ν K ∧
    kelleyClusterTopSumDualObj compId c_agg_lo g_agg_hi ν K ≤ P.primalL0Obj β := by
  have hobj : P.objR (R := Rat) β = P.primalL0Obj β := P.objR_ofRat (R := Rat) β
  have hsz : supportSizeR (R := Rat) β = supportCount β :=
    L0BwenProb.supportSizeR_ofRat (R := Rat) β
  have hr := l0_el0ps_kelley_cluster_weak_duality_R (R := Rat) (β := β) P compId hw hw1 θ hc hg hμ
    ((P.toBwenProblem.boxFeasR_ofRat_iff (R := Rat) β).mpr hβ) hcons hcomp (hsz ▸ hcard)
  dsimp only [ofRat, id] at hr; rw [hobj] at hr; exact hr

private theorem kelley_fixed1_sum_eq {m p T : Nat} (P : L0BwenProb m p) (w : Fin T → Rat)
    (θ : Fin T → RVec m) (ν : Fin p → NodeState) :
    finSum (fun j => if ν j = .fixed1 then kelleyCoordGain P w θ j else 0) =
      finSum (fun t => w t * finSum (fun j =>
        if ν j = .fixed1 then P.conjCoord j (P.xtVec (θ t) j) - P.lam0 j else 0)) := by
  have h1 : finSum (fun j => if ν j = .fixed1 then kelleyCoordGain P w θ j else 0) =
      finSum (fun j => finSum (fun t =>
        if ν j = .fixed1 then w t * (P.conjCoord j (P.xtVec (θ t) j) - P.lam0 j) else 0)) :=
    finSum_congr fun j => by
      by_cases hf : ν j = .fixed1
      · simp only [hf, ↓reduceIte]; rfl
      · simp [hf, finSum_zero]
  rw [h1, finSum_swap]; refine finSum_congr fun t => ?_
  rw [← finSum_mul_left]; exact finSum_congr fun _ => by split <;> grind

/-- **`EL0PS-4` Theorem 2 (`ℚ` & `[ArchimedeanField R]`) — Minimax Exchange / Dominance over
Convex Average of Single-Cut Dual Bounds:**
1. Exact `TopSum_r` minimax exchange: `∑_t w_t * D_single_topsum(θ_t) ≤ D_kelley_topsum(w, θ)`,
2. Exact `μ`-shifted dominance: for ANY per-cut thresholds `μ : Fin T → Rat` (`∀ t, 0 ≤ μ t`),
   `∑_t w_t * D_single(θ_t, μ_t) ≤ D_kelley_mu(w, θ, ∑_t w_t * μ_t) ≤ D_kelley_topsum(w, θ)`! -/
public theorem l0_el0ps_kelley_dominates_convex_avg {m p T : Nat} (P : L0BwenProb m p)
    {w : Fin T → Rat} (hw : ∀ t, 0 ≤ w t) (hw1 : finSum w = 1) (θ : Fin T → RVec m)
    (ν : Fin p → NodeState) (K : Nat) (μ : Fin T → Rat) (hμ : ∀ t, 0 ≤ μ t) :
    let c_agg := kelleyDataFit P.y w θ; let g_agg := kelleyCoordGain P w θ
    let μ_agg := finSum fun t => w t * μ t
    finSum (fun t => w t * kelleyTopSumDualObj (dataFitDual P.y (θ t))
        (fun j => P.conjCoord j (P.xtVec (θ t) j) - P.lam0 j) ν K) ≤
      kelleyTopSumDualObj c_agg g_agg ν K ∧
    finSum (fun t => w t * P.cardNodeDualObj ν K (θ t) (μ t)) ≤
      kelleyMuDualObj c_agg g_agg ν K μ_agg ∧
    kelleyMuDualObj c_agg g_agg ν K μ_agg ≤ kelleyTopSumDualObj c_agg g_agg ν K := by
  let c_agg := kelleyDataFit P.y w θ
  let g_t : Fin T → Fin p → Rat := fun t j => P.conjCoord j (P.xtVec (θ t) j) - P.lam0 j
  let g_agg := kelleyCoordGain P w θ; let μ_agg := finSum fun t => w t * μ t
  have hμ_agg : 0 ≤ μ_agg := finSum_nonneg fun t => Rat.mul_nonneg (hw t) (hμ t)
  have hf1_eq := kelley_fixed1_sum_eq P w θ ν
  have hts_conv := listTopSumWhere_convex_comb (fun j : Fin p => ν j == .undec) w hw g_t
    (List.finRange p) (K - nodeFixed1Count ν)
  have hdom_ts : finSum (fun t => w t *
        kelleyTopSumDualObj (dataFitDual P.y (θ t)) (g_t t) ν K) ≤
      kelleyTopSumDualObj c_agg g_agg ν K := by
    unfold kelleyTopSumDualObj topSumFree
    have hexp : finSum (fun t => w t * (dataFitDual P.y (θ t) -
        finSum (fun j => if ν j = .fixed1 then g_t t j else 0) -
        listTopSumWhere (fun j => ν j == .undec) (g_t t) (K - nodeFixed1Count ν)
          (List.finRange p))) =
        c_agg - finSum (fun t => w t * finSum (fun j => if ν j = .fixed1 then g_t t j else 0)) -
        finSum (fun t => w t * listTopSumWhere (fun j => ν j == .undec) (g_t t)
          (K - nodeFixed1Count ν) (List.finRange p)) := by
      dsimp only [c_agg]; unfold kelleyDataFit
      rw [← finSum_sub, ← finSum_sub]; exact finSum_congr fun t => by grind
    rw [hexp, ← hf1_eq]
    have hts_eq : listTopSumWhere (fun j => ν j == .undec) g_agg (K - nodeFixed1Count ν)
        (List.finRange p) ≤
        finSum (fun t => w t * listTopSumWhere (fun j => ν j == .undec) (g_t t)
          (K - nodeFixed1Count ν) (List.finRange p)) := hts_conv
    grind
  have hdom_mu : finSum (fun t => w t * P.cardNodeDualObj ν K (θ t) (μ t)) ≤
      kelleyMuDualObj c_agg g_agg ν K μ_agg := by
    have hrmu : ((K - nodeFixed1Count ν : Nat) : Rat) * μ_agg =
        finSum (fun t => w t * (((K - nodeFixed1Count ν : Nat) : Rat) * μ t)) := by
      dsimp only [μ_agg]; rw [← finSum_mul_left]
      exact finSum_congr fun t => by grind
    have hundec_le : finSum (fun j => if ν j = .undec then max 0 (g_agg j - μ_agg) else 0) ≤
        finSum (fun t => w t *
          finSum (fun j => if ν j = .undec then max 0 (g_t t j - μ t) else 0)) := by
      have hswap : finSum (fun t => w t *
            finSum (fun j => if ν j = .undec then max 0 (g_t t j - μ t) else 0)) =
          finSum (fun j => finSum (fun t =>
            if ν j = .undec then w t * max 0 (g_t t j - μ t) else 0)) := by
        rw [← finSum_swap]; refine finSum_congr fun t => ?_
        rw [← finSum_mul_left]; exact finSum_congr fun j => by split <;> grind
      rw [hswap]; refine finSum_le fun j => ?_
      by_cases hu : ν j = .undec
      · simp only [hu, ↓reduceIte]
        have hdiff_eq : g_agg j - μ_agg = finSum (fun t => w t * (g_t t j - μ t)) := by
          dsimp only [g_agg, μ_agg]; unfold kelleyCoordGain
          rw [← finSum_sub]; exact finSum_congr fun t => by dsimp only [g_t]; grind
        rw [hdiff_eq]
        exact rat_max_le
          (finSum_nonneg fun t => Rat.mul_nonneg (hw t) (L0BwenProb.rat_max_ge_left 0 _))
          (finSum_le fun t =>
            Rat.mul_le_mul_of_nonneg_left (L0BwenProb.rat_max_ge_right 0 _) (hw t))
      · simp [hu, finSum_zero]
    have hsplit_all : ∀ t : Fin T,
        P.cardNodeDualObj ν K (θ t) (μ t) =
          dataFitDual P.y (θ t) - ((K - nodeFixed1Count ν : Nat) : Rat) * μ t -
          finSum (fun j => if ν j = .fixed1 then g_t t j else 0) -
          finSum (fun j => if ν j = .undec then max 0 (g_t t j - μ t) else 0) := fun t => by
      unfold L0BwenProb.cardNodeDualObj dataFitDual
      have hs : finSum (fun j => P.cardNodeConjCoord j (ν j) (P.xtVec (θ t) j) (μ t)) =
          finSum (fun j => if ν j = .fixed1 then g_t t j else 0) +
          finSum (fun j => if ν j = .undec then max 0 (g_t t j - μ t) else 0) := by
        rw [← finSum_add]; refine finSum_congr fun j => ?_
        unfold L0BwenProb.cardNodeConjCoord; dsimp only [g_t]
        cases ν j <;> simp <;> grind
      rw [hs]; grind
    have hsum_L : finSum (fun t => w t * P.cardNodeDualObj ν K (θ t) (μ t)) =
        c_agg - finSum (fun t => w t * (((K - nodeFixed1Count ν : Nat) : Rat) * μ t)) -
        finSum (fun t => w t * finSum (fun j => if ν j = .fixed1 then g_t t j else 0)) -
        finSum (fun t => w t *
          finSum (fun j => if ν j = .undec then max 0 (g_t t j - μ t) else 0)) := by
      dsimp only [c_agg]; unfold kelleyDataFit
      rw [← finSum_sub, ← finSum_sub, ← finSum_sub]
      exact finSum_congr fun t => by rw [hsplit_all t]; grind
    have hsum_R : kelleyMuDualObj c_agg g_agg ν K μ_agg =
        c_agg - ((K - nodeFixed1Count ν : Nat) : Rat) * μ_agg -
        finSum (fun j => if ν j = .fixed1 then g_agg j else 0) -
        finSum (fun j => if ν j = .undec then max 0 (g_agg j - μ_agg) else 0) :=
      cachedCardDualObj_eq_split c_agg g_agg ν K μ_agg
    rw [hsum_L, hsum_R, hrmu, hf1_eq]; grind
  have hmu_ts := (l0_el0ps_kelley_multicut_weak_duality P hw hw1 θ
    (c_agg_lo := c_agg) (g_agg_hi := g_agg) Rat.le_refl (fun _ => Rat.le_refl)
    (ν := ν) (K := K) hμ_agg).1
  exact ⟨hdom_ts, hdom_mu, hmu_ts⟩

/-- **`EL0PS-4` Theorem 2 (`[ArchimedeanField R]`) — Minimax Exchange Order Lift:** -/
public theorem l0_el0ps_kelley_dominates_convex_avg_R {R : Type u} [ArchimedeanField R]
    {m p T : Nat} (P : L0BwenProb m p)
    {w : Fin T → Rat} (hw : ∀ t, 0 ≤ w t) (hw1 : finSum w = 1) (θ : Fin T → RVec m)
    (ν : Fin p → NodeState) (K : Nat) (μ : Fin T → Rat) (hμ : ∀ t, 0 ≤ μ t) :
    let c_agg := kelleyDataFit P.y w θ
    let g_agg := kelleyCoordGain P w θ
    let μ_agg := finSum fun t => w t * μ t
    finSumR (fun t => ofRat (R := R) (w t) *
        ofRat (P.cardNodeDualObj ν K (θ t) (μ t))) ≤
      ofRat (kelleyMuDualObj c_agg g_agg ν K μ_agg) ∧
    ofRat (R := R) (kelleyMuDualObj c_agg g_agg ν K μ_agg) ≤
      ofRat (kelleyTopSumDualObj c_agg g_agg ν K) := by
  have hd := l0_el0ps_kelley_dominates_convex_avg P hw hw1 θ ν K μ hμ
  have h1 := ofRat_le (R := R) hd.2.1
  rw [ofRat_finSum] at h1
  have hc : finSumR (fun t => ofRat (R := R) (w t * P.cardNodeDualObj ν K (θ t) (μ t))) =
      finSumR (fun t => ofRat (R := R) (w t) * ofRat (P.cardNodeDualObj ν K (θ t) (μ t))) :=
    finSumR_congr fun t => ofRat_mul _ _
  rw [hc] at h1
  exact ⟨h1, ofRat_le hd.2.2⟩

/-- **`EL0PS-4` Theorem 2b — `COMP_DISTINCT` Cluster Minimax Exchange /
Convex-Average Dominance:** -/
public theorem l0_el0ps_kelley_cluster_dominates_convex_avg {m p nComp T : Nat}
    (P : L0BwenProb m p) (compId : Fin p → Fin nComp)
    {w : Fin T → Rat} (hw : ∀ t, 0 ≤ w t) (_hw1 : finSum w = 1) (θ : Fin T → RVec m)
    (ν : Fin p → NodeState) (K : Nat) (μ : Fin T → Rat) (_hμ : ∀ t, 0 ≤ μ t) :
    let c_agg := kelleyDataFit P.y w θ
    let g_agg := kelleyCoordGain P w θ
    let μ_agg := finSum fun t => w t * μ t
    finSum (fun t => w t * P.cardClusterDualObj compId ν K (θ t) (μ t)) ≤
      kelleyClusterMuDualObj compId c_agg g_agg ν K μ_agg := by
  let c_agg := kelleyDataFit P.y w θ
  let g_t : Fin T → Fin p → Rat := fun t j => P.conjCoord j (P.xtVec (θ t) j) - P.lam0 j
  let g_agg := kelleyCoordGain P w θ; let μ_agg := finSum fun t => w t * μ t
  have hf1_eq := kelley_fixed1_sum_eq P w θ ν
  have hrmu : ((K - nodeFixed1Count ν : Nat) : Rat) * μ_agg =
      finSum (fun t => w t * (((K - nodeFixed1Count ν : Nat) : Rat) * μ t)) := by
    dsimp only [μ_agg]; rw [← finSum_mul_left]; exact finSum_congr fun _ => by grind
  have hcg_conv : ∀ c : Fin nComp,
      clusterGain compId ν g_agg c ≤ finSum (fun t => w t * clusterGain compId ν (g_t t) c) := by
    intro c; unfold clusterGain
    by_cases hhas : clusterHasFixed1 compId ν c = true
    · simp [hhas, finSum_zero]
    · simp only [hhas, Bool.false_eq_true, ↓reduceIte]
      have hfold : ∀ (l : List (Fin p)) (init : Fin T → Rat),
          l.foldl (fun acc j => if compId j == c && ν j == .undec then max acc (g_agg j) else acc)
            (finSum fun t => w t * init t) ≤
          finSum (fun t => w t * l.foldl (fun acc j =>
            if compId j == c && ν j == .undec then max acc (g_t t j) else acc) (init t)) := by
        intro l; induction l with
        | nil => intro _; exact Rat.le_refl
        | cons a ts ih =>
          intro init; simp only [List.foldl_cons]
          by_cases hp : (compId a == c && ν a == .undec) = true
          · simp only [hp, ↓reduceIte]
            have hle_init : max (finSum fun t => w t * init t) (g_agg a) ≤
                finSum (fun t => w t * max (init t) (g_t t a)) :=
              rat_max_le
                (finSum_le fun t =>
                  Rat.mul_le_mul_of_nonneg_left (L0BwenProb.rat_max_ge_left _ _) (hw t))
                (finSum_le fun t =>
                  Rat.mul_le_mul_of_nonneg_left (L0BwenProb.rat_max_ge_right _ _) (hw t))
            have hmono_l : ∀ (l' : List (Fin p)) (u v : Rat), u ≤ v →
                l'.foldl (fun acc j =>
                  if compId j == c && ν j == .undec then max acc (g_agg j) else acc) u ≤
                l'.foldl (fun acc j =>
                  if compId j == c && ν j == .undec then max acc (g_agg j) else acc) v := by
              intro l'; induction l' with
              | nil => intro _ _ huv; exact huv
              | cons b rest ihr =>
                intro u v huv; simp only [List.foldl_cons]; split
                · exact ihr _ _ (rat_max_le
                    (Rat.le_trans huv (L0BwenProb.rat_max_ge_left _ _))
                    (L0BwenProb.rat_max_ge_right _ _))
                · exact ihr u v huv
            exact Rat.le_trans (hmono_l ts _ _ hle_init) (ih fun t => max (init t) (g_t t a))
          · simp only [hp, Bool.false_eq_true, ↓reduceIte]; exact ih init
      have h0 : (0 : Rat) = finSum (fun t => w t * 0) := by simp [finSum_zero]
      have hf := hfold (List.finRange p) (fun _ => 0)
      rwa [← h0] at hf
  have hcl_le : finSum (fun c : Fin nComp => max 0 (clusterGain compId ν g_agg c - μ_agg)) ≤
      finSum (fun t => w t *
        finSum (fun c : Fin nComp => max 0 (clusterGain compId ν (g_t t) c - μ t))) := by
    have hswap : finSum (fun t => w t *
          finSum (fun c : Fin nComp => max 0 (clusterGain compId ν (g_t t) c - μ t))) =
        finSum (fun c : Fin nComp => finSum (fun t =>
          w t * max 0 (clusterGain compId ν (g_t t) c - μ t))) := by
      rw [← finSum_swap]; refine finSum_congr fun t => ?_; rw [← finSum_mul_left]
    rw [hswap]; refine finSum_le fun c => ?_
    have hsub_le : clusterGain compId ν g_agg c - μ_agg ≤
        finSum (fun t => w t * max 0 (clusterGain compId ν (g_t t) c - μ t)) := by
      have h1 := hcg_conv c
      have h2 : finSum (fun t => w t * clusterGain compId ν (g_t t) c) - μ_agg =
          finSum (fun t => w t * (clusterGain compId ν (g_t t) c - μ t)) := by
        dsimp only [μ_agg]; rw [← finSum_sub]; exact finSum_congr fun _ => by grind
      have h3 : finSum (fun t => w t * (clusterGain compId ν (g_t t) c - μ t)) ≤
          finSum (fun t => w t * max 0 (clusterGain compId ν (g_t t) c - μ t)) :=
        finSum_le fun t => Rat.mul_le_mul_of_nonneg_left (L0BwenProb.rat_max_ge_right 0 _) (hw t)
      grind
    exact rat_max_le
      (finSum_nonneg fun t => Rat.mul_nonneg (hw t) (L0BwenProb.rat_max_ge_left 0 _)) hsub_le
  have hsum_L : finSum (fun t => w t * P.cardClusterDualObj compId ν K (θ t) (μ t)) =
      c_agg - finSum (fun t => w t * (((K - nodeFixed1Count ν : Nat) : Rat) * μ t)) -
      finSum (fun t => w t * finSum (fun j => if ν j = .fixed1 then g_t t j else 0)) -
      finSum (fun t => w t *
        finSum (fun c : Fin nComp => max 0 (clusterGain compId ν (g_t t) c - μ t))) := by
    dsimp only [c_agg]; unfold kelleyDataFit L0BwenProb.cardClusterDualObj dataFitDual
    rw [← finSum_sub, ← finSum_sub, ← finSum_sub]
    exact finSum_congr fun t => by dsimp only [g_t]; grind
  rw [hsum_L, ← hrmu, ← hf1_eq]; unfold kelleyClusterMuDualObj; grind

private theorem fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨v, hv⟩
  cases v with
  | zero => exact Or.inl rfl
  | succ k => cases k with | zero => exact Or.inr rfl | succ _ => omega

private theorem finSum_fin2 (f : Fin 2 → Rat) : finSum f = f 0 + f 1 := by
  unfold finSum
  have hr : List.finRange 2 = [0, 1] := rfl
  rw [hr]; simp only [List.foldl_cons, List.foldl_nil]; grind

private def witnessX (i j : Fin 2) : Rat := if i = j then 1 else 0

private theorem witness_hcurv :
    ∀ j : Fin 2, (0 : Rat) < finSum (fun i : Fin 2 => ratSq (witnessX i j)) + 0 := by
  intro j; rw [finSum_fin2]; unfold witnessX ratSq
  rcases fin2_cases j with rfl | rfl <;> simp <;> grind

private def witnessProb : L0BwenProb 2 2 where
  X := witnessX
  y := fun _ => 2
  lamPos := fun _ => 0
  lamNeg := fun _ => 0
  rho := fun _ => 0
  lo := fun _ => -1
  hi := fun _ => 1
  hlam := fun _ => by grind
  hrho := fun _ => by grind
  hbox := fun _ => by grind
  hcurv := witness_hcurv
  lam0 := fun _ => 0
  hlam0 := fun _ => by grind
  hzero := fun _ => ⟨by grind, by grind⟩

private def witnessW : Fin 2 → Rat := fun _ => 1 / 2

private def witnessTheta : Fin 2 → RVec 2 := fun t i => if t = i then 0 else 2

private theorem witness_conjCoord_eq (j : Fin 2) (v : Rat) (hv : 0 ≤ v) :
    witnessProb.conjCoord j v = v := by
  have hrho : witnessProb.rho j = 0 := rfl
  have hlo : witnessProb.lo j = -1 := rfl
  have hhi : witnessProb.hi j = 1 := rfl
  have hpen_z : ∀ z : Rat, witnessProb.penCoord j z = 0 := fun z => by
    unfold BwenProblem.penCoord
    have hlp : witnessProb.lamPos j = 0 := rfl
    have hln : witnessProb.lamNeg j = 0 := rfl
    rw [hlp, hln, hrho]; grind
  unfold BwenProblem.conjCoord
  rw [hrho, hlo, hhi, hpen_z (-1), hpen_z 1]
  have hn0 : ¬((0 : Rat) < 0) := by grind
  have hbox0 : (-1 : Rat) ≤ 0 ∧ (0 : Rat) ≤ 1 := ⟨by grind, by grind⟩
  simp only [hn0, hbox0, and_self, ↓reduceIte]
  change (let m1 := if v * (-1) - 0 ≤ v * 1 - 0 then v * 1 - 0 else v * (-1) - 0;
    if m1 ≤ 0 then 0 else m1) = v
  dsimp only
  split <;> split <;> grind

/-- **`EL0PS-4` Theorem 2c — Explicit 2-Column, 2-Cut Strict Dominance Witness
(`D_kelley > max_t D_single`):**
Exhibits an explicit 2-column, 2-cut `L0BwenProb 2 2` with `K = 1` and `w = (1/2, 1/2)` where:
- Every individual cut's dual bound satisfies `D_single(θ t, μ_t) ≤ 0` across **ALL** `μ_t ≥ 0`
  (`max_t sup_{μ_t ≥ 0} D_single(θ t, μ_t) = 0`), while
- `D_kelley(w, θ) = 1 > 0` (`1` full unit strictly above `max_t D_single(θ t)`)! -/
public theorem l0_el0ps_kelley_strict_gap_witness :
    ∃ (P : L0BwenProb 2 2) (w : Fin 2 → Rat) (θ : Fin 2 → RVec 2),
      (∀ t : Fin 2, 0 ≤ w t) ∧ finSum w = 1 ∧
      (∀ t : Fin 2, ∀ μ_t : Rat, 0 ≤ μ_t →
        P.cardNodeDualObj (fun _ => .undec) 1 (θ t) μ_t ≤ 0) ∧
      (∀ t : Fin 2,
        kelleyTopSumDualObj (dataFitDual P.y (θ t))
          (fun j => P.conjCoord j (P.xtVec (θ t) j) - P.lam0 j) (fun _ => .undec) 1 = 0) ∧
      kelleyMuDualObj (kelleyDataFit P.y w θ) (kelleyCoordGain P w θ)
        (fun _ => .undec) 1 1 = 1 ∧
      kelleyTopSumDualObj (kelleyDataFit P.y w θ) (kelleyCoordGain P w θ)
        (fun _ => .undec) 1 = 1 := by
  have hw1 : finSum witnessW = 1 := by rw [finSum_fin2]; unfold witnessW; grind
  have hnf : nodeFixed1Count (fun (_ : Fin 2) => NodeState.undec) = 0 := nodeFixed1Count_all_undec
  have hdf : ∀ t : Fin 2, dataFitDual witnessProb.y (witnessTheta t) = 2 := fun t => by
    unfold dataFitDual dot normSq ratSq; rw [finSum_fin2, finSum_fin2]
    rcases fin2_cases t with rfl | rfl <;> (dsimp only [witnessProb, witnessTheta]; simp; grind)
  have hxt : ∀ t j : Fin 2, witnessProb.xtVec (witnessTheta t) j = if t = j then 0 else 2 := by
    intro t j; unfold BwenProblem.xtVec BwenProblem.col dot; rw [finSum_fin2]
    rcases fin2_cases t with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      (dsimp only [witnessProb, witnessX, witnessTheta]; simp; grind)
  have hdf0 := hdf 0; have hdf1 := hdf 1
  have hxt00 : witnessProb.xtVec (witnessTheta 0) 0 = 0 := hxt 0 0
  have hxt01 : witnessProb.xtVec (witnessTheta 0) 1 = 2 := hxt 0 1
  have hxt10 : witnessProb.xtVec (witnessTheta 1) 0 = 2 := hxt 1 0
  have hxt11 : witnessProb.xtVec (witnessTheta 1) 1 = 0 := hxt 1 1
  have hc0 : witnessProb.conjCoord 0 0 = 0 := witness_conjCoord_eq 0 0 (by grind)
  have hc02 : witnessProb.conjCoord 0 2 = 2 := witness_conjCoord_eq 0 2 (by grind)
  have hc10 : witnessProb.conjCoord 1 0 = 0 := witness_conjCoord_eq 1 0 (by grind)
  have hc12 : witnessProb.conjCoord 1 2 = 2 := witness_conjCoord_eq 1 2 (by grind)
  have hk_df : kelleyDataFit witnessProb.y witnessW witnessTheta = 2 := by
    unfold kelleyDataFit; rw [finSum_fin2, hdf0, hdf1]; unfold witnessW; grind
  have hk_g0 : kelleyCoordGain witnessProb witnessW witnessTheta 0 = 1 := by
    unfold kelleyCoordGain; rw [finSum_fin2, hxt00, hxt10, hc0, hc02]
    dsimp only [witnessProb, witnessW]; grind
  have hk_g1 : kelleyCoordGain witnessProb witnessW witnessTheta 1 = 1 := by
    unfold kelleyCoordGain; rw [finSum_fin2, hxt01, hxt11, hc12, hc10]
    dsimp only [witnessProb, witnessW]; grind
  have hfr2 : List.finRange 2 = [0, 1] := rfl
  have hneu1 : (NodeState.undec = NodeState.fixed1) = False := by decide
  have hmx_eq : ∀ a b : Rat, max a b = if a ≤ b then b else a := fun _ _ => rfl
  refine ⟨witnessProb, witnessW, witnessTheta, fun _ => by unfold witnessW; grind, hw1,
    ?_, ?_, ?_, ?_⟩
  · intro t μ_t _
    unfold L0BwenProb.cardNodeDualObj L0BwenProb.cardNodeConjCoord
    rw [hnf, finSum_fin2]
    have h1r : ((1 - 0 : Nat) : Rat) = 1 := rfl
    rcases fin2_cases t with rfl | rfl
    · change dataFitDual witnessProb.y (witnessTheta 0) - ((1 - 0 : Nat) : Rat) * μ_t - _ ≤ 0
      rw [hdf0, h1r, hxt00, hxt01, hc0, hc12]; dsimp only [witnessProb]
      have := L0BwenProb.rat_max_ge_left 0 (0 - 0 - μ_t)
      have := L0BwenProb.rat_max_ge_right 0 (2 - 0 - μ_t); grind
    · change dataFitDual witnessProb.y (witnessTheta 1) - ((1 - 0 : Nat) : Rat) * μ_t - _ ≤ 0
      rw [hdf1, h1r, hxt10, hxt11, hc02, hc10]; dsimp only [witnessProb]
      have := L0BwenProb.rat_max_ge_right 0 (2 - 0 - μ_t)
      have := L0BwenProb.rat_max_ge_left 0 (0 - 0 - μ_t); grind
  · intro t
    unfold kelleyTopSumDualObj topSumFree
    rw [hnf, finSum_fin2, hfr2]
    rcases fin2_cases t with rfl | rfl
    · rw [hdf0]; simp only [hneu1, listTopSumWhere, beq_self_eq_true, ↓reduceIte]
      rw [hxt00, hxt01, hc0, hc12]; dsimp only [witnessProb]
      simp only [hmx_eq]; split <;> (try split) <;> (try split) <;> grind
    · rw [hdf1]; simp only [hneu1, listTopSumWhere, beq_self_eq_true, ↓reduceIte]
      rw [hxt10, hxt11, hc02, hc10]; dsimp only [witnessProb]
      simp only [hmx_eq]; split <;> (try split) <;> (try split) <;> grind
  · unfold kelleyMuDualObj cachedCardDualObj
    rw [hk_df, hnf, finSum_fin2]; dsimp only; rw [hk_g0, hk_g1]
    have h1r : ((1 - 0 : Nat) : Rat) = 1 := rfl
    rw [h1r]; simp only [hmx_eq]; split <;> grind
  · unfold kelleyTopSumDualObj topSumFree
    rw [hk_df, hnf, finSum_fin2, hfr2]
    simp only [hneu1, listTopSumWhere, beq_self_eq_true, ↓reduceIte, hk_g0, hk_g1, hmx_eq]
    split <;> (try split) <;> grind

/-- **`EL0PS-4` Theorem 3a (`[ArchimedeanField R]` & `ℚ^p`) — Multi-Cut Reduced-Cost `FIX0`
Screening directly from `g_agg_hi`:** -/
public theorem l0_el0ps_kelley_multicut_screen_fix0_sound_R {R : Type u} [ArchimedeanField R]
    {m p T : Nat} (P : L0BwenProb m p)
    {w : Fin T → Rat} (hw : ∀ t, 0 ≤ w t) (hw1 : finSum w = 1) (θ : Fin T → RVec m)
    {c_agg_lo : Rat} {g_agg_hi : Fin p → Rat}
    (hc : c_agg_lo ≤ kelleyDataFit P.y w θ)
    (hg : ∀ i : Fin p, kelleyCoordGain P w θ i ≤ g_agg_hi i)
    {ν : Fin p → NodeState} {K : Nat} {μ cutoff G : Rat}
    (hμ : 0 ≤ μ) (hG : cutoff - kelleyMuDualObj c_agg_lo g_agg_hi ν K μ ≤ G)
    {β : Fin p → R} (hβ : P.toBwenProblem.BoxFeasR β) (hcons : ConsistentR ν β)
    (hcard : supportSizeR β ≤ K) (hU : P.objR β ≤ ofRat cutoff)
    (j : Fin p) (hu : ν j = .undec) (hscr : g_agg_hi j + G < μ) :
    β j = 0 := by
  have hstep := (simpruneStep_master_sound_R P
    (fun ν_a μ_a hμa q hqf hqc hqcard =>
      (l0_el0ps_kelley_multicut_weak_duality P hw hw1 θ hc hg (ν := ν_a) (K := K) hμa).2
        q hqf hqc hqcard |>.2)
    hμ hμ hβ hcons hcard hU).1 j
  unfold simpruneStep at hstep; rw [hu] at hstep; dsimp only at hstep
  by_cases hsat : K ≤ nodeFixed1Count ν
  · simp only [hsat, ↓reduceIte] at hstep; exact hstep.1 trivial
  · have h0 : g_agg_hi j + (cutoff - cachedCardDualObj c_agg_lo g_agg_hi ν K μ) < μ := by
      unfold kelleyMuDualObj at hG; grind
    simp only [hsat, h0, ↓reduceIte] at hstep; exact hstep.1 trivial

public theorem l0_el0ps_kelley_multicut_screen_fix0_sound {m p T : Nat} (P : L0BwenProb m p)
    {w : Fin T → Rat} (hw : ∀ t, 0 ≤ w t) (hw1 : finSum w = 1) (θ : Fin T → RVec m)
    {c_agg_lo : Rat} {g_agg_hi : Fin p → Rat}
    (hc : c_agg_lo ≤ kelleyDataFit P.y w θ)
    (hg : ∀ i : Fin p, kelleyCoordGain P w θ i ≤ g_agg_hi i)
    {ν : Fin p → NodeState} {K : Nat} {μ cutoff G : Rat}
    (hμ : 0 ≤ μ) (hG : cutoff - kelleyMuDualObj c_agg_lo g_agg_hi ν K μ ≤ G)
    {β : RVec p} (hβ : P.BoxFeas β) (hcons : Consistent ν β)
    (hcard : supportCount β ≤ K) (hU : P.primalL0Obj β ≤ cutoff)
    (j : Fin p) (hu : ν j = .undec) (hscr : g_agg_hi j + G < μ) :
    β j = 0 := by
  have hobj : P.objR (R := Rat) β = P.primalL0Obj β := P.objR_ofRat (R := Rat) β
  have hsz : supportSizeR (R := Rat) β = supportCount β :=
    L0BwenProb.supportSizeR_ofRat (R := Rat) β
  exact l0_el0ps_kelley_multicut_screen_fix0_sound_R (R := Rat) (β := β) P hw hw1 θ hc hg hμ hG
    ((P.toBwenProblem.boxFeasR_ofRat_iff (R := Rat) β).mpr hβ) hcons
    (hsz ▸ hcard) (by rw [hobj]; exact hU) j hu hscr

/-- **`EL0PS-4` Theorem 3b (`[ArchimedeanField R]` & `ℚ^p`) — Multi-Cut Reduced-Cost `FIX1`
Screening directly from `g_agg_hi`:** -/
public theorem l0_el0ps_kelley_multicut_screen_fix1_sound_R {R : Type u} [ArchimedeanField R]
    {m p T : Nat} (P : L0BwenProb m p)
    {w : Fin T → Rat} (hw : ∀ t, 0 ≤ w t) (hw1 : finSum w = 1) (θ : Fin T → RVec m)
    {c_agg_lo : Rat} {g_agg_hi : Fin p → Rat}
    (hc : c_agg_lo ≤ kelleyDataFit P.y w θ)
    (hg : ∀ i : Fin p, kelleyCoordGain P w θ i ≤ g_agg_hi i)
    {ν : Fin p → NodeState} {K : Nat} {μ cutoff G : Rat}
    (hμ : 0 ≤ μ) (hG : cutoff - kelleyMuDualObj c_agg_lo g_agg_hi ν K μ ≤ G)
    {β : Fin p → R} (hβ : P.toBwenProblem.BoxFeasR β) (hcons : ConsistentR ν β)
    (hcard : supportSizeR β ≤ K) (hU : P.objR β ≤ ofRat cutoff)
    (j : Fin p) (hu : ν j = .undec) (hscr : μ + G < g_agg_hi j) :
    β j ≠ 0 := by
  intro hbz
  have hcons0 : ConsistentR (setAssign ν j .fixed0) β := fun i => by
    unfold setAssign; by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; exact ⟨fun _ => hbz, fun hf => (by cases hf)⟩
    · simp [hij]; exact hcons i
  have hwd0 := l0_el0ps_kelley_multicut_weak_duality_R P hw hw1 θ hc hg
    (ν := setAssign ν j .fixed0) (K := K) hμ hβ hcons0 hcard
  have hle_rat := (ofRat_le_iff (R := R)).mp (le_trans hwd0.1 (le_trans hwd0.2 hU))
  unfold kelleyMuDualObj at hle_rat hG
  rw [cachedCardDualObj_fix0_eq c_agg_lo g_agg_hi ν K μ hu] at hle_rat
  have := L0BwenProb.rat_max_ge_right 0 (g_agg_hi j - μ); grind

public theorem l0_el0ps_kelley_multicut_screen_fix1_sound {m p T : Nat} (P : L0BwenProb m p)
    {w : Fin T → Rat} (hw : ∀ t, 0 ≤ w t) (hw1 : finSum w = 1) (θ : Fin T → RVec m)
    {c_agg_lo : Rat} {g_agg_hi : Fin p → Rat}
    (hc : c_agg_lo ≤ kelleyDataFit P.y w θ)
    (hg : ∀ i : Fin p, kelleyCoordGain P w θ i ≤ g_agg_hi i)
    {ν : Fin p → NodeState} {K : Nat} {μ cutoff G : Rat}
    (hμ : 0 ≤ μ) (hG : cutoff - kelleyMuDualObj c_agg_lo g_agg_hi ν K μ ≤ G)
    {β : RVec p} (hβ : P.BoxFeas β) (hcons : Consistent ν β)
    (hcard : supportCount β ≤ K) (hU : P.primalL0Obj β ≤ cutoff)
    (j : Fin p) (hu : ν j = .undec) (hscr : μ + G < g_agg_hi j) :
    β j ≠ 0 := by
  have hobj : P.objR (R := Rat) β = P.primalL0Obj β := P.objR_ofRat (R := Rat) β
  have hsz : supportSizeR (R := Rat) β = supportCount β :=
    L0BwenProb.supportSizeR_ofRat (R := Rat) β
  exact l0_el0ps_kelley_multicut_screen_fix1_sound_R (R := Rat) (β := β) P hw hw1 θ hc hg hμ hG
    ((P.toBwenProblem.boxFeasR_ofRat_iff (R := Rat) β).mpr hβ) hcons
    (hsz ▸ hcard) (by rw [hobj]; exact hU) j hu hscr

/-- **`EL0PS-4` Theorem 3c — Top-`M` Rashomon Pool (`L0TopMPoolInv`) Preservation under Kelley
Multi-Cut Reduced-Cost Screening (+ Iterated `simpruning`!):** -/
public theorem l0_el0ps_kelley_multicut_topm_screen {m p T : Nat} {P : L0BwenProb m p}
    {mode : CardMode} {M : Nat} {pool : TopMPool p} {tol U_M c_agg_lo μ : Rat}
    {w : Fin T → Rat} (hw : ∀ t, 0 ≤ w t) (hw1 : finSum w = 1) {θ : Fin T → RVec m}
    {g_agg_hi : Fin p → Rat} {ν : Fin p → NodeState} {rest : List (Fin p → NodeState)}
    (hinv : L0TopMPoolInv P mode M pool tol (ν :: rest))
    (hthresh : poolThreshold M pool = some U_M) (htol : 0 ≤ tol)
    (hc : c_agg_lo ≤ kelleyDataFit P.y w θ)
    (hg : ∀ i : Fin p, kelleyCoordGain P w θ i ≤ g_agg_hi i) (hμ : 0 ≤ μ) :
    L0TopMPoolInv P mode M pool tol
      (simpruneStep c_agg_lo g_agg_hi mode.cap U_M ν μ :: rest) := by
  have ⟨hMpos, _, hUeq⟩ := poolThreshold_eq_some_iff.mp hthresh
  have hfull : pool.len = M := by have := hinv.1.1; omega
  refine ⟨hinv.1, fun β hβ hmode => ?_⟩
  rcases hinv.2 β hβ hmode with hpool | ⟨b, hb, hcons⟩ | hcut
  · exact Or.inl hpool
  · simp only [List.mem_cons] at hb
    rcases hb with rfl | hrest
    · by_cases hU : P.primalL0Obj β ≤ U_M
      · have hobj : P.objR (R := Rat) β = P.primalL0Obj β := P.objR_ofRat (R := Rat) β
        have hsz : supportSizeR (R := Rat) β = supportCount β :=
          L0BwenProb.supportSizeR_ofRat (R := Rat) β
        have hstep := (simpruneStep_master_sound_R (R := Rat) (β := β) P
          (fun ν_a μ_a hμa q hqf hqc hqcard =>
            (l0_el0ps_kelley_multicut_weak_duality P hw hw1 θ hc hg
              (ν := ν_a) (K := mode.cap) hμa).2 q hqf hqc hqcard |>.2)
          hμ hμ ((P.toBwenProblem.boxFeasR_ofRat_iff (R := Rat) β).mpr hβ) hcons
          (hsz ▸ cardFeas_le_cap hmode) (by rw [hobj]; exact hU)).1
        exact Or.inr (Or.inl ⟨simpruneStep c_agg_lo g_agg_hi mode.cap U_M b μ, by simp, hstep⟩)
      · exact Or.inr (Or.inr ⟨hfull, hMpos, by grind⟩)
    · exact Or.inr (Or.inl ⟨b, List.mem_cons_of_mem _ hrest, hcons⟩)
  · exact Or.inr (Or.inr hcut)

end

/-! ## 5. `<= std3` Compile-Time Axiom Guards (`EL0PS-2` & `EL0PS-4`) -/

#assert_std3 simpruneStep_refines
#assert_std3 iterSimprune_refines
#assert_std3 l0_el0ps_mu_cascade_step_sound
#assert_std3 l0_el0ps_mu_cascade_step_sound_R
#assert_std3 l0_el0ps_mu_cascade_iter_sound
#assert_std3 l0_el0ps_mu_cascade_iter_sound_R
#assert_std3 l0_el0ps_mu_cascade_topm_screen
#assert_std3 l0_el0ps_kelley_multicut_weak_duality
#assert_std3 l0_el0ps_kelley_multicut_weak_duality_R
#assert_std3 l0_el0ps_kelley_cluster_weak_duality
#assert_std3 l0_el0ps_kelley_cluster_weak_duality_R
#assert_std3 l0_el0ps_kelley_dominates_convex_avg
#assert_std3 l0_el0ps_kelley_dominates_convex_avg_R
#assert_std3 l0_el0ps_kelley_cluster_dominates_convex_avg
#assert_std3 l0_el0ps_kelley_strict_gap_witness
#assert_std3 l0_el0ps_kelley_multicut_screen_fix0_sound
#assert_std3 l0_el0ps_kelley_multicut_screen_fix0_sound_R
#assert_std3 l0_el0ps_kelley_multicut_screen_fix1_sound
#assert_std3 l0_el0ps_kelley_multicut_screen_fix1_sound_R
#assert_std3 l0_el0ps_kelley_multicut_topm_screen

end LeanQbe.T.Examples.NumOpt.Spec
