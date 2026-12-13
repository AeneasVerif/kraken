/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanLifts
import Init.Grind

/-!
# `NumOpt.Spec.Convex.GapSafeScreen`: Universal `[ArchimedeanField R]` Dual Sphere & Screening

Pure Tier-0 (`Init`-only, `0` Mathlib, `<= std3`, universe-polymorphic over any
`[ArchimedeanField R]`) theory for certified Gap-Safe zero-support and box-saturation screening:
1. **`UnifiedProb.dual_gap_sphere_R`**: lifts `UnifiedProb.dual_gap_sphere` across ALL 3 block
   kinds (`BWEN`, `ELITIST_L12`, `GROUP_SGL`) and arbitrary `Option Rat` box bounds to **every**
   `[ArchimedeanField R]` (`ℝ`, constructive `CReal`, or `ℚ`):
   `‖P.resR β* - ofRat ∘ θ‖₂² ≤ ofRat (2 * gap)`!
2. **Exact 1D Gap-Safe Screening Rules over `[ArchimedeanField R]`**:
   For any coordinate `j` in a `BWEN` (or zero-weight) block and any global minimizer `(β*, s*)`:
   - `screen_zero_of_corrR_bounds`: `β* j = 0`
   - `screen_lo_of_corrR_bounds`: `β* j = ofRat lj`
   - `screen_hi_of_corrR_bounds`: `β* j = ofRat hj`
3. **Universe-0 Certificate Predicate `ScreenFlagCert`** (`1#8` = ZERO, `2#8` = LO, `3#8` = HI)
   with **`UnifiedProb.screenFlagCert_archimedean`** lifting `bwen_cert_screen` /
   `bwen_verified_solve_arena` output bytes `screen[0..p)` directly to every `[ArchimedeanField R]`.
-/

set_option autoImplicit false

universe u

namespace LeanQbe.T.Examples.NumOpt.Spec

open ArchimedeanField

/-! ## 1. Local `grind` Ring/Order Instances for `[ArchimedeanField R]` -/

private def powRGS {R : Type u} [ArchimedeanField R] (a : R) : Nat → R
  | 0 => ofRat 1
  | n + 1 => powRGS a n * a

private theorem archOfNatGS_eq {R : Type u} [ArchimedeanField R] (n : Nat) :
    @OfNat.ofNat R n
        (match n with | 0 => inferInstance | k + 1 => ⟨ofRat ((k + 1 : Nat) : Rat)⟩) =
      ofRat (n : Rat) := by
  cases n with
  | zero => exact ofRat_zero.symm
  | succ _ => rfl

private instance (priority := low) instGrindCommRingGS {R : Type u} [ArchimedeanField R] :
    Lean.Grind.CommRing R where
  ofNat := fun | 0 => inferInstance | n + 1 => ⟨ofRat ((n + 1 : Nat) : Rat)⟩
  natCast := ⟨fun n => ofRat (n : Rat)⟩
  intCast := ⟨fun z => ofRat (z : Rat)⟩
  npow := ⟨powRGS⟩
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
    rw [archOfNatGS_eq n, Rat.natCast_add, ofRat_add]
  ofNat_eq_natCast n := archOfNatGS_eq n
  intCast_neg i := by
    change ofRat ((-i : Int) : Rat) = -ofRat (i : Rat); rw [Rat.intCast_neg, ofRat_neg]
  neg_zsmul i a := by
    change ofRat ((-i : Int) : Rat) * a = -(ofRat (i : Rat) * a)
    rw [Rat.intCast_neg, ofRat_neg, neg_mul]
  intCast_ofNat n := by
    rw [archOfNatGS_eq n]
    change ofRat ((n : Int) : Rat) = ofRat (n : Rat); rw [Rat.intCast_natCast]

private instance (priority := low) instStdLinearOrderGS {R : Type u} [ArchimedeanField R] :
    Std.IsLinearOrder R where
  le_refl := le_refl; le_trans _ _ _ := le_trans; le_antisymm _ _ := le_antisymm
  le_total := le_total

private instance (priority := low) instStdLawfulLTGS {R : Type u} [ArchimedeanField R] :
    Std.LawfulOrderLT R where
  lt_iff _ _ := lt_iff_le_not_le

private instance (priority := low) instGrindOrderedAddGS {R : Type u} [ArchimedeanField R] :
    Lean.Grind.OrderedAdd R where
  add_le_left_iff c := ⟨fun h => add_le_add_right h c, le_of_add_le_add_right⟩

private instance (priority := low) instGrindOrderedRingGS {R : Type u} [ArchimedeanField R] :
    Lean.Grind.OrderedRing R where
  add_le_left_iff c := ⟨fun h => add_le_add_right h c, le_of_add_le_add_right⟩
  zero_lt_one := zero_lt_one
  mul_lt_mul_of_pos_left h hc := mul_lt_mul_of_pos_left h hc
  mul_lt_mul_of_pos_right h hc := mul_lt_mul_of_pos_right h hc

@[local grind =] private theorem ofRat_zero_gs {R : Type u} [ArchimedeanField R] :
    ofRat (R := R) 0 = (0 : R) := ofRat_zero
@[local grind =] private theorem ofRat_one_mul_gs {R : Type u} [ArchimedeanField R] (x : R) :
    ofRat (R := R) 1 * x = x := one_mul x
@[local grind =] private theorem mul_ofRat_one_gs {R : Type u} [ArchimedeanField R] (x : R) :
    x * ofRat (R := R) 1 = x := mul_one x
@[local grind =] private theorem ofRat_two_mul_gs {R : Type u} [ArchimedeanField R] (x : R) :
    ofRat (R := R) 2 * x = x + x := by
  have h2 : ofRat (R := R) 2 = ofRat 1 + ofRat 1 := by
    rw [← ofRat_add]; exact congrArg ofRat (by grind)
  rw [h2, right_distrib, one_mul]
@[local grind =] private theorem mul_ofRat_two_gs {R : Type u} [ArchimedeanField R] (x : R) :
    x * ofRat (R := R) 2 = x + x := by rw [mul_comm, ofRat_two_mul_gs]

/-! ## 2. Correlation over `[ArchimedeanField R]` & Universal Dual Sphere Lift -/

namespace UnifiedProb

/-- Residual correlation `⟨X[:, j], resR β⟩` over any `[ArchimedeanField R]`. -/
@[expose] public noncomputable def corrR {R : Type u} [ArchimedeanField R] (P : UnifiedProb)
    (β : Fin P.p → R) (j : Fin P.p) : R :=
  finSumR fun i : Fin P.n => ofRat (P.X i j) * P.resR β i

/-- Coordinate column squared Euclidean norm `‖X[:, j]‖₂²` over `R`. -/
@[expose] public noncomputable def colSqR {R : Type u} [ArchimedeanField R] (P : UnifiedProb)
    (j : Fin P.p) : R :=
  finSumR fun i : Fin P.n => sqR (ofRat (R := R) (P.X i j))

end UnifiedProb

private theorem setCoordR_resR {R : Type u} [ArchimedeanField R] (P : UnifiedProb)
    (β : Fin P.p → R) (j : Fin P.p) (z : R) (i : Fin P.n) :
    P.resR (fun k => if k = j then z else β k) i =
      P.resR β i - (z - β j) * ofRat (P.X i j) := by
  unfold UnifiedProb.resR UnifiedProb.matVecR
  have hd : finSumR (fun k => ofRat (P.X i k) * (if k = j then z else β k)) -
      finSumR (fun k => ofRat (P.X i k) * β k) = ofRat (P.X i j) * z - ofRat (P.X i j) * β j := by
    rw [← finSumR_sub]
    have hc : finSumR (fun k => ofRat (P.X i k) * (if k = j then z else β k) -
          ofRat (P.X i k) * β k) =
        finSumR (fun k => if k = j then ofRat (P.X i j) * z - ofRat (P.X i j) * β j else 0) :=
      finSumR_congr fun k => by by_cases hkj : k = j <;> simp [hkj] <;> grind
    rw [hc, finSumR_ite_eq]
  grind

private theorem resR_sphere_continuous {R : Type u} [ArchimedeanField R] (P : UnifiedProb)
    (θ : RVec P.n) (β : Fin P.p → R) {ε : R} (hε : 0 < ε) :
    ∃ δ : R, 0 < δ ∧ ∀ γ : Fin P.p → R,
      (∀ j : Fin P.p, absR (γ j - β j) < δ) →
      absR (ofRat (1 / 2) * normSqR (fun i => P.resR γ i - ofRat (θ i)) -
        ofRat (1 / 2) * normSqR (fun i => P.resR β i - ofRat (θ i))) < ε := by
  let Lrow : Fin P.n → R := fun i => finSumR (fun j : Fin P.p => absR (ofRat (R := R) (P.X i j)))
  let A : Fin P.n → R := fun i => absR (P.resR β i - ofRat (θ i))
  let C : R := finSumR fun i : Fin P.n => (ofRat 2 * A i + Lrow i) * Lrow i
  have hLrow_nn : ∀ i, 0 ≤ Lrow i := fun i => finSumR_nonneg fun j => absR_nonneg _
  have hC_nn : 0 ≤ C := finSumR_nonneg fun i =>
    mul_nonneg (by
      have := mul_nonneg (le_of_lt (ofRat_two_pos (R := R)))
        (absR_nonneg (P.resR β i - ofRat (θ i)))
      have := hLrow_nn i; grind) (hLrow_nn i)
  have hden_pos : 0 < C + ofRat 1 := by have := zero_lt_one (R := R); grind
  let δ : R := minR (ofRat 1) (ε / (C + ofRat 1))
  have hδ_pos : 0 < δ := lt_minR zero_lt_one (div_pos hε hden_pos)
  refine ⟨δ, hδ_pos, fun γ hγ => ?_⟩
  have hδ1 : δ ≤ ofRat 1 := minR_le_left _ _
  have hdiff_i : ∀ i : Fin P.n, absR ((P.resR γ i - ofRat (θ i)) - (P.resR β i - ofRat (θ i))) ≤
      Lrow i * δ := fun i => by
    have hsub : (P.resR γ i - ofRat (θ i)) - (P.resR β i - ofRat (θ i)) =
        -(finSumR fun j => ofRat (P.X i j) * (γ j - β j)) := by
      unfold UnifiedProb.resR UnifiedProb.matVecR
      have hc : finSumR (fun j => ofRat (P.X i j) * (γ j - β j)) =
          finSumR (fun j => ofRat (P.X i j) * γ j) - finSumR (fun j => ofRat (P.X i j) * β j) := by
        rw [← finSumR_sub]; exact finSumR_congr fun j => by grind
      rw [hc]; grind
    rw [hsub, absR_neg]
    refine le_trans (finSumR_absR_le _) ?_
    have hs : finSumR (fun j => absR (ofRat (P.X i j) * (γ j - β j))) ≤
        finSumR (fun j => absR (ofRat (R := R) (P.X i j)) * δ) :=
      finSumR_le fun j => by
        rw [absR_mul]; exact mul_le_mul_of_nonneg_left (le_of_lt (hγ j)) (absR_nonneg _)
    have hr : finSumR (fun j => absR (ofRat (R := R) (P.X i j)) * δ) = Lrow i * δ := by
      dsimp only [Lrow]; rw [mul_comm (Lrow i) δ, ← finSumR_mul_left]
      exact finSumR_congr fun j => by grind
    rwa [hr] at hs
  have hsq_i : ∀ i : Fin P.n,
      absR (sqR (P.resR γ i - ofRat (θ i)) - sqR (P.resR β i - ofRat (θ i))) ≤
        ((ofRat 2 * A i + Lrow i) * Lrow i) * δ := fun i => by
    have h1 := sqR_sub_absR_le (P.resR β i - ofRat (θ i)) (P.resR γ i - ofRat (θ i))
    have hdi := hdiff_i i
    have hdi1 : absR ((P.resR γ i - ofRat (θ i)) - (P.resR β i - ofRat (θ i))) ≤ Lrow i := by
      have hm := mul_le_mul_of_nonneg_left hδ1 (hLrow_nn i); rw [mul_one] at hm; grind
    have hfac_nn : 0 ≤ ofRat 2 * A i + Lrow i := by
      have := mul_nonneg (le_of_lt (ofRat_two_pos (R := R)))
        (absR_nonneg (P.resR β i - ofRat (θ i)))
      have := hLrow_nn i; grind
    have hle := le_trans h1 (le_trans (mul_le_mul_of_nonneg_right
      (by dsimp only [A]; grind : ofRat 2 * absR (P.resR β i - ofRat (θ i)) +
        absR ((P.resR γ i - ofRat (θ i)) - (P.resR β i - ofRat (θ i))) ≤ ofRat 2 * A i + Lrow i)
      (absR_nonneg _)) (mul_le_mul_of_nonneg_left hdi hfac_nn))
    grind
  have htot : absR (normSqR (fun i => P.resR γ i - ofRat (θ i)) -
      normSqR (fun i => P.resR β i - ofRat (θ i))) ≤ C * δ := by
    unfold normSqR; rw [← finSumR_sub]
    refine le_trans (finSumR_absR_le _) ?_
    have hs := finSumR_le hsq_i
    have hr : finSumR (fun i => ((ofRat 2 * A i + Lrow i) * Lrow i) * δ) = C * δ := by
      dsimp only [C]; rw [mul_comm C δ, ← finSumR_mul_left]
      exact finSumR_congr fun i => by grind
    rwa [hr] at hs
  have hhalf_le : absR (ofRat (1 / 2) * normSqR (fun i => P.resR γ i - ofRat (θ i)) -
      ofRat (1 / 2) * normSqR (fun i => P.resR β i - ofRat (θ i))) ≤ ofRat (1 / 2) * (C * δ) := by
    rw [show ofRat (1 / 2) * normSqR (fun i => P.resR γ i - ofRat (θ i)) -
        ofRat (1 / 2) * normSqR (fun i => P.resR β i - ofRat (θ i)) =
      ofRat (1 / 2) * (normSqR (fun i => P.resR γ i - ofRat (θ i)) -
        normSqR (fun i => P.resR β i - ofRat (θ i))) by grind,
      absR_mul, absR_of_nonneg (le_of_lt ofRat_half_pos)]
    exact mul_le_mul_of_nonneg_left htot (le_of_lt ofRat_half_pos)
  have hCd : C * δ < ε := by
    have hle := mul_le_mul_of_nonneg_left (minR_le_right (ofRat 1) (ε / (C + ofRat 1))) hC_nn
    have hlt : C * (ε / (C + ofRat 1)) < (C + ofRat 1) * (ε / (C + ofRat 1)) :=
      mul_lt_mul_of_pos_right (by have := zero_lt_one (R := R); grind) (div_pos hε hden_pos)
    rw [mul_comm (C + ofRat 1), div_mul_cancel (by grind)] at hlt; grind
  have hhalf1 : ofRat (R := R) (1 / 2) ≤ ofRat 1 := ofRat_le (by grind)
  have hCd_nn : 0 ≤ C * δ := mul_nonneg hC_nn (le_of_lt hδ_pos)
  have hm := mul_le_mul_of_nonneg_right hhalf1 hCd_nn; rw [one_mul] at hm; grind

private theorem exists_rat_approx_feas {R : Type u} [ArchimedeanField R] (P : UnifiedProb)
    {β' : Fin P.p → R} {s' : Fin P.effNg → R}
    (hβ' : P.BoxFeasR β') (hs' : P.NormBoundsR β' s') {δ : R} (hδ : 0 < δ) :
    ∃ (q : RVec P.p) (t : Fin P.effNg → Rat),
      P.BoxFeas q ∧ P.NormBounds q t ∧
      (∀ j : Fin P.p, absR (ofRat (R := R) (q j) - β' j) < δ) ∧
      (∀ g : Fin P.effNg, absR (ofRat (R := R) (t g) - s' g) < δ) := by
  have ht_ex : ∀ g : Fin P.effNg,
      ∃ tg : Rat, 0 ≤ tg ∧ absR (ofRat (R := R) tg - s' g) < δ ∧
        (s' g = 0 → tg = 0) ∧ (0 < s' g → s' g < ofRat (R := R) tg) := fun g => by
    have hs0 := (hs' g).1
    by_cases hz : s' g = 0
    · refine ⟨0, Rat.le_refl, ?_, fun _ => rfl, fun hpos => absurd hz (by grind)⟩
      rw [hz, ofRat_zero, show (0 : R) - 0 = 0 by grind, absR_zero]; exact hδ
    · rcases exists_rat_between (R := R) (by grind : s' g < s' g + δ) with ⟨tg, h1, h2⟩
      refine ⟨tg, Rat.le_of_lt ((ofRat_lt_iff (R := R)).mp (by rw [ofRat_zero]; grind)), ?_,
        fun h0 => absurd h0 hz, fun _ => h1⟩
      rw [absR_lt_iff]; grind
  let t : Fin P.effNg → Rat := fun g => Classical.choose (ht_ex g)
  have ht := fun g => Classical.choose_spec (ht_ex g)
  have hblk_ex : ∀ j : Fin P.p, ∃ g : Fin P.effNg, P.g0 g ≤ j.val ∧ j.val < P.g1 g ∧
      ∀ g' : Fin P.effNg, (P.g0 g' ≤ j.val ∧ j.val < P.g1 g') → g' = g := fun j =>
    partition_unique_blockR P.effNg P.gPtr P.hgPtrMono j.val
      (by rw [P.hgPtr0]; exact Nat.zero_le _) (by rw [P.hgPtrLast]; exact j.isLt)
  let blk : Fin P.p → Fin P.effNg := fun j => Classical.choose (hblk_ex j)
  have hblk := fun j => Classical.choose_spec (hblk_ex j)
  have hp_pos : (0 : R) < ofRat (P.p : Rat) := ofRat_pos (Rat.natCast_pos.mpr P.hp.1)
  have hq_ex : ∀ j : Fin P.p,
      ∃ qj : Rat, loSat (P.lo j) qj ∧ hiSat (P.hi j) qj ∧
        absR (ofRat (R := R) qj - β' j) < δ ∧ (s' (blk j) = 0 → qj = 0) ∧
        (0 < s' (blk j) →
          sqR (ofRat (R := R) qj) - sqR (β' j) ≤
            (sqR (ofRat (R := R) (t (blk j))) - sqR (s' (blk j))) / ofRat (P.p : Rat)) := by
    intro j; let g := blk j; have hs0 := (hs' g).1
    by_cases hz : s' g = 0
    · have hle0 : sqR (β' j) ≤ 0 := by
        have h1 := rangeSumR_le_of_nonneg_single (R := R) (p := P.p) (g0 := P.g0 g) (g1 := P.g1 g)
          (f := fun k => sqR (β' k)) (fun k _ _ => sq_nonneg (β' k)) (hblk j).1 (hblk j).2.1
        have h2 := (hs' g).2
        rw [hz, show sqR (0 : R) = 0 by unfold sqR; grind] at h2; grind
      have hβ0 : β' j = 0 := sqR_eq_zero_iff.mp (by have := sq_nonneg (β' j); grind)
      have hlo0 : loSat (P.lo j) 0 := by
        have h := (hβ' j).1; rw [hβ0] at h
        cases hlo : P.lo j with
        | none => trivial
        | some l => rw [hlo] at h; exact (ofRat_le_iff (R := R)).mp (by rw [ofRat_zero]; exact h)
      have hhi0 : hiSat (P.hi j) 0 := by
        have h := (hβ' j).2; rw [hβ0] at h
        cases hhi : P.hi j with
        | none => trivial
        | some h' => rw [hhi] at h; exact (ofRat_le_iff (R := R)).mp (by rw [ofRat_zero]; exact h)
      refine ⟨0, hlo0, hhi0, ?_, fun _ => rfl, fun hpos => absurd hz (by grind)⟩
      rw [hβ0, ofRat_zero, show (0 : R) - 0 = 0 by grind, absR_zero]; exact hδ
    · have hpos : 0 < s' g := by grind
      have ht_gt : s' g < ofRat (R := R) (t g) := (ht g).2.2.2 hpos
      have hΔ_pos : 0 < sqR (ofRat (R := R) (t g)) - sqR (s' g) := by
        have := mul_pos (by grind : 0 < ofRat (R := R) (t g) - s' g)
          (by grind : 0 < ofRat (R := R) (t g) + s' g)
        unfold sqR; grind
      let fac : R := ofRat 2 * absR (β' j) + ofRat 1
      have hfac_pos : 0 < fac := by
        have := mul_nonneg (le_of_lt (ofRat_two_pos (R := R))) (absR_nonneg (β' j))
        have := zero_lt_one (R := R); grind
      let margin : R := (sqR (ofRat (R := R) (t g)) - sqR (s' g)) / ofRat (P.p : Rat)
      let δj : R := minR δ (minR (ofRat 1) (margin / fac))
      have hδj_pos : 0 < δj :=
        lt_minR hδ (lt_minR zero_lt_one (div_pos (div_pos hΔ_pos hp_pos) hfac_pos))
      rcases exists_rat_approx_in_box_opt (P.lo j) (P.hi j) (β' j) (hβ' j).1 (hβ' j).2 hδj_pos
        with ⟨qj, hloq, hhiq, hdist⟩
      have hdist_1 : absR (ofRat (R := R) qj - β' j) ≤ ofRat 1 := by
        have := minR_le_right δ (minR (ofRat 1) (margin / fac))
        have := minR_le_left (ofRat (R := R) 1) (margin / fac); grind
      have hdist_m : absR (ofRat (R := R) qj - β' j) ≤ margin / fac := by
        have := minR_le_right δ (minR (ofRat 1) (margin / fac))
        have := minR_le_right (ofRat (R := R) 1) (margin / fac); grind
      have hdist_δ : absR (ofRat (R := R) qj - β' j) < δ := by
        have := minR_le_left δ (minR (ofRat 1) (margin / fac)); grind
      refine ⟨qj, hloq, hhiq, hdist_δ, fun h0 => absurd h0 hz, fun _ => ?_⟩
      have hle2 : absR (sqR (ofRat (R := R) qj) - sqR (β' j)) ≤ fac * (margin / fac) :=
        le_trans (sqR_sub_absR_le (β' j) (ofRat qj))
          (le_trans (mul_le_mul_of_nonneg_right (by dsimp only [fac]; grind) (absR_nonneg _))
            (mul_le_mul_of_nonneg_left hdist_m (le_of_lt hfac_pos)))
      rw [mul_comm, div_mul_cancel (by grind)] at hle2
      have := le_absR (sqR (ofRat (R := R) qj) - sqR (β' j)); grind
  let q : RVec P.p := fun j => Classical.choose (hq_ex j)
  have hq := fun j => Classical.choose_spec (hq_ex j)
  have hq_norm : P.NormBounds q t := by
    intro g; refine ⟨(ht g).1, ?_⟩
    rw [← ofRat_le_iff (R := R), ofRat_rangeSum, ofRat_sq,
      rangeSumR_congr (fun j _ _ => ofRat_sq (q j))]
    by_cases hz : s' g = 0
    · have h0 : rangeSumR (P.g0 g) (P.g1 g) (fun j => sqR (ofRat (R := R) (q j))) = 0 := by
        unfold rangeSumR
        rw [finSumR_congr (g := fun _ => (0 : R)) (fun j => by
          by_cases hr : P.g0 g ≤ j.val ∧ j.val < P.g1 g
          · simp only [hr]
            have hgb : g = blk j := (hblk j).2.2 g hr
            have hqj0 : q j = 0 := (hq j).2.2.2.1 (hgb ▸ hz)
            rw [hqj0, ofRat_zero]; unfold sqR; grind
          · simp [hr]), finSumR_zero]
      rw [h0]; exact sq_nonneg _
    · have hpos : 0 < s' g := by have := (hs' g).1; grind
      have hΔ_nn : 0 ≤ (sqR (ofRat (R := R) (t g)) - sqR (s' g)) / ofRat (P.p : Rat) := by
        have ht_gt := (ht g).2.2.2 hpos
        have := mul_pos (by grind : 0 < ofRat (R := R) (t g) - s' g)
          (by grind : 0 < ofRat (R := R) (t g) + s' g)
        exact div_nonneg (by unfold sqR; grind) hp_pos
      have hdiff_le :
          rangeSumR (P.g0 g) (P.g1 g) (fun j => sqR (ofRat (R := R) (q j))) -
          rangeSumR (P.g0 g) (P.g1 g) (fun j => sqR (β' j)) ≤
          sqR (ofRat (R := R) (t g)) - sqR (s' g) := by
        rw [← rangeSumR_sub]; unfold rangeSumR
        have hs := finSumR_le (f := fun j : Fin P.p =>
            if P.g0 g ≤ j.val ∧ j.val < P.g1 g then sqR (ofRat (R := R) (q j)) - sqR (β' j) else 0)
          (g := fun _ => (sqR (ofRat (R := R) (t g)) - sqR (s' g)) / ofRat (P.p : Rat))
          (fun j => by
            by_cases hr : P.g0 g ≤ j.val ∧ j.val < P.g1 g
            · simp only [hr, and_self, ↓reduceIte]
              have hgb : g = blk j := (hblk j).2.2 g hr
              exact hgb ▸ (hq j).2.2.2.2 (hgb ▸ hpos)
            · simp [hr, hΔ_nn])
        rw [finSumR_const, mul_comm, div_mul_cancel (by grind)] at hs; exact hs
      have := (hs' g).2; grind
  exact ⟨q, t, fun j => ⟨(hq j).1, (hq j).2.1⟩, hq_norm,
    fun j => (hq j).2.2.1, fun g => (ht g).2.1⟩

/-- **Universal `[ArchimedeanField R]` Dual Sphere for ALL `UnifiedProb` (`BWEN` + `ELITIST_L12` +
`GROUP_SGL`, arbitrary box bounds, `<= std3`):**
For ANY rational `(β, s)` and dual `(θ, C)` with certified gap `≤ gap`, EVERY global minimizer
`(β*, s*)` over **any** `[ArchimedeanField R]` lies inside the residual sphere
`‖P.resR β* - ofRat ∘ θ‖₂² ≤ ofRat (2 * gap)`! -/
public theorem UnifiedProb.dual_gap_sphere_R {R : Type u} [ArchimedeanField R] (P : UnifiedProb)
    {β : RVec P.p} {s : Fin P.effNg → Rat} {θ : RVec P.n} {C : Fin P.effNg → Rat} {gap : Rat}
    (hβ : P.BoxFeas β) (hs : P.NormBounds β s)
    (hC : ∀ g : Fin P.effNg, P.BlockConjBound g (P.xtVec θ) (C g))
    (hgap : P.unifiedObj β s - (dot P.y θ - (1 / 2) * normSq θ - finSum C) ≤ gap)
    {βstar : Fin P.p → R} {sStar : Fin P.effNg → R}
    (hstar : P.BoxFeasR βstar) (hsStar : P.NormBoundsR βstar sStar)
    (hmin : ∀ (z : Fin P.p → R) (sz : Fin P.effNg → R),
      P.BoxFeasR z → P.NormBoundsR z sz → P.objR βstar sStar ≤ P.objR z sz) :
    normSqR (fun i => P.resR βstar i - ofRat (θ i)) ≤ ofRat (2 * gap) := by
  let Dθ : Rat := dot P.y θ - (1 / 2) * normSq θ - finSum C
  have hlower : ofRat (R := R) Dθ ≤
      P.objR βstar sStar - ofRat (1 / 2) * normSqR (fun i => P.resR βstar i - ofRat (θ i)) := by
    apply le_of_forall_pos_lt; intro ε hε
    have hε2 : 0 < ε / ofRat 2 := div_pos hε ofRat_two_pos
    rcases P.objR_continuous βstar sStar hε2 with ⟨δ1, hδ1, hcont1⟩
    rcases resR_sphere_continuous P θ βstar hε2 with ⟨δ2, hδ2, hcont2⟩
    let δ : R := minR δ1 δ2
    have hδ : 0 < δ := lt_minR hδ1 hδ2
    rcases exists_rat_approx_feas P hstar hsStar hδ with ⟨q, t, hq, ht, hqd, htd⟩
    have h1 := hcont1 (fun j => ofRat (q j)) (fun g => ofRat (t g))
      (fun j => by have := hqd j; have := minR_le_left δ1 δ2; grind)
      (fun g => by have := htd g; have := minR_le_left δ1 δ2; grind)
    have h2 := hcont2 (fun j => ofRat (q j))
      (fun j => by have := hqd j; have := minR_le_right δ1 δ2; grind)
    have hsphQ := P.dual_gap_sphere hq ht hC
    have hrat_le : Dθ ≤ P.unifiedObj q t - (1 / 2) * normSq (vecSub (P.res q) θ) := by
      dsimp only [Dθ]; grind
    have hR_le : ofRat (R := R) Dθ ≤
        P.objR (fun j => ofRat (q j)) (fun g => ofRat (t g)) -
        ofRat (1 / 2) * normSqR (fun i => P.resR (fun j => ofRat (q j)) i - ofRat (θ i)) := by
      have hof := ofRat_le (R := R) hrat_le
      rw [ofRat_sub (P.unifiedObj q t), ofRat_mul,
        ofRat_normSq (R := R) (vecSub (P.res q) θ)] at hof
      rw [← P.objR_ofRat (R := R) q t] at hof
      have hresEq : normSqR (fun i => ofRat (R := R) (vecSub (P.res q) θ i)) =
          normSqR (fun i => P.resR (fun j => ofRat (q j)) i - ofRat (θ i)) := by
        unfold normSqR; exact finSumR_congr fun i => by
          dsimp only; unfold vecSub; rw [ofRat_sub, ← P.resR_ofRat]
      rwa [hresEq] at hof
    have h1a := (absR_lt_iff.mp h1).2
    have h2a := (absR_lt_iff.mp h2).1
    have hhalf2 : ε / ofRat 2 + ε / ofRat 2 = ε := by
      rw [← ofRat_two_mul_gs, mul_comm, div_mul_cancel (by have := ofRat_two_pos (R := R); grind)]
    grind
  have hopt : P.objR βstar sStar ≤ ofRat (P.unifiedObj β s) := by
    rw [← P.objR_ofRat]
    exact hmin (fun j => ofRat (β j)) (fun g => ofRat (s g))
      ((P.boxFeasR_ofRat_iff β).mpr hβ) ((P.normBoundsR_ofRat_iff β s).mpr hs)
  have hgapR : ofRat (R := R) (P.unifiedObj β s) - ofRat Dθ ≤ ofRat gap := by
    rw [← ofRat_sub]; exact ofRat_le hgap
  have hhalf_le : ofRat (1 / 2) * normSqR (fun i => P.resR βstar i - ofRat (θ i)) ≤
      ofRat gap := by grind
  have hmul := mul_le_mul_of_nonneg_left hhalf_le (le_of_lt (ofRat_two_pos (R := R)))
  have h2half : ofRat (R := R) 2 * ofRat (1 / 2) = ofRat 1 := by
    rw [← ofRat_mul]; exact congrArg ofRat (by grind)
  rw [← mul_assoc, h2half, one_mul, ← ofRat_mul] at hmul
  exact hmul

/-- Dual-sphere correlation bracket over ANY `[ArchimedeanField R]`. -/
public theorem UnifiedProb.corrR_bracket_of_sphere {R : Type u} [ArchimedeanField R]
    (P : UnifiedProb) {βstar : Fin P.p → R} {θ : RVec P.n} (j : Fin P.p)
    {tmpLo tmpHi cn rad delta vlo vhi : Rat}
    (hcn0 : 0 ≤ cn) (hcnSq : finSum (fun i : Fin P.n => ratSq (P.X i j)) ≤ ratSq cn)
    (hrad0 : 0 ≤ rad)
    (hsph : normSqR (fun i => P.resR βstar i - ofRat (θ i)) ≤ ofRat (ratSq rad))
    (hdotLo : tmpLo ≤ P.xtVec θ j) (hdotHi : P.xtVec θ j ≤ tmpHi)
    (hdel : cn * rad ≤ delta)
    (hvlo : vlo ≤ tmpLo - delta) (hvhi : tmpHi + delta ≤ vhi) :
    ofRat vlo ≤ P.corrR βstar j ∧ P.corrR βstar j ≤ ofRat vhi := by
  have hcs := cauchy_schwarz_sqR (R := R)
    (fun i : Fin P.n => ofRat (P.X i j)) (fun i : Fin P.n => P.resR βstar i - ofRat (θ i))
  have hdiff_eq : finSumR (fun i : Fin P.n =>
      ofRat (P.X i j) * (P.resR βstar i - ofRat (θ i))) =
      P.corrR βstar j - ofRat (P.xtVec θ j) := by
    unfold UnifiedProb.corrR UnifiedProb.xtVec UnifiedProb.col dot
    rw [ofRat_finSum, ← finSumR_sub]
    exact finSumR_congr fun i => by rw [ofRat_mul]; grind
  unfold dotR at hcs
  rw [hdiff_eq] at hcs
  have hcolSqR : normSqR (fun i : Fin P.n => ofRat (R := R) (P.X i j)) ≤ sqR (ofRat cn) := by
    rw [← ofRat_sq]; unfold normSqR
    have heq : finSumR (fun i : Fin P.n => sqR (ofRat (R := R) (P.X i j))) =
        ofRat (R := R) (finSum (fun i : Fin P.n => ratSq (P.X i j))) := by
      rw [ofRat_finSum]; exact finSumR_congr fun i => (ofRat_sq (P.X i j)).symm
    rw [heq]; exact ofRat_le hcnSq
  have hsq_le : sqR (absR (P.corrR βstar j - ofRat (P.xtVec θ j))) ≤
      sqR (ofRat (cn * rad)) := by
    rw [absR_sq, ofRat_mul]
    have h1 := mul_le_mul_of_nonneg_right hcolSqR
      (normSqR_nonneg (R := R) (fun i => P.resR βstar i - ofRat (θ i)))
    have h2 := mul_le_mul_of_nonneg_left (by rwa [ofRat_sq] at hsph) (sq_nonneg (ofRat cn))
    have h3 : sqR (ofRat (R := R) cn) * sqR (ofRat rad) = sqR (ofRat cn * ofRat rad) := by
      unfold sqR; grind
    grind
  have habs : absR (P.corrR βstar j - ofRat (P.xtVec θ j)) ≤ ofRat (cn * rad) :=
    le_of_sqR_le (ofRat_nonneg (Rat.mul_nonneg hcn0 hrad0)) hsq_le
  have hle1 := le_absR (P.corrR βstar j - ofRat (P.xtVec θ j))
  have hle2 := neg_le_absR (P.corrR βstar j - ofRat (P.xtVec θ j))
  have hdl := ofRat_le (R := R) hdotLo
  have hdh := ofRat_le (R := R) hdotHi
  have hde := ofRat_le (R := R) hdel
  have hvl := ofRat_le (R := R) hvlo; rw [ofRat_sub] at hvl
  have hvh := ofRat_le (R := R) hvhi; rw [ofRat_add] at hvh
  grind

/-! ## 3. Exact 1D Gap-Safe Screening Rules over `[ArchimedeanField R]` -/

private theorem min_coord_excess_R {R : Type u} [ArchimedeanField R] (P : UnifiedProb)
    {βstar : Fin P.p → R} {sStar : Fin P.effNg → R}
    (hstar : P.BoxFeasR βstar) (hsStar : P.NormBoundsR βstar sStar)
    (hmin : ∀ (z : Fin P.p → R) (sz : Fin P.effNg → R),
      P.BoxFeasR z → P.NormBoundsR z sz → P.objR βstar sStar ≤ P.objR z sz)
    (j : Fin P.p)
    (hbwen : ∀ g : Fin P.effNg, P.g0 g ≤ j.val → j.val < P.g1 g →
      P.gKind g = .bwen ∨ P.gWeight g = 0)
    {z : R} (hlo : loSatR (P.lo j) z) (hhi : hiSatR (P.hi j) z) :
    0 ≤ ofRat (1 / 2) * P.colSqR j * sqR (z - βstar j) -
        P.corrR βstar j * (z - βstar j) +
        (P.penCoordR j z - P.penCoordR j (βstar j)) := by
  let β' : Fin P.p → R := fun k => if k = j then z else βstar k
  let s' : Fin P.effNg → R := fun g =>
    if P.g0 g ≤ j.val ∧ j.val < P.g1 g then sStar g + absR (z - βstar j) else sStar g
  have hβ'_feas : P.BoxFeasR β' := fun k => by
    dsimp only [β']; by_cases hkj : k = j
    · subst hkj; simp [hlo, hhi]
    · simp [hkj, hstar k]
  have hs'_norm : P.NormBoundsR β' s' := fun g => by
    dsimp only [s']; by_cases hmem : P.g0 g ≤ j.val ∧ j.val < P.g1 g
    · simp only [hmem, and_self, ↓reduceIte]
      refine ⟨by have := (hsStar g).1; have := absR_nonneg (z - βstar j); grind, ?_⟩
      have hdiff : rangeSumR (P.g0 g) (P.g1 g) (fun k => sqR (β' k)) -
          rangeSumR (P.g0 g) (P.g1 g) (fun k => sqR (βstar k)) = sqR z - sqR (βstar j) := by
        rw [← rangeSumR_sub]; unfold rangeSumR
        rw [finSumR_congr (g := fun k => if k = j then sqR z - sqR (βstar j) else 0) (fun k => by
          by_cases hkj : k = j
          · subst hkj; simp [β', hmem]
          · dsimp only [β']; simp [hkj]; grind), finSumR_ite_eq]
      have hsq_b : sqR (βstar j) ≤ sqR (sStar g) :=
        le_trans (rangeSumR_le_of_nonneg_single (fun k _ _ => sq_nonneg (βstar k)) hmem.1 hmem.2)
          (hsStar g).2
      have habs_b : absR (βstar j) ≤ sStar g := by
        rw [← absR_sq] at hsq_b; exact le_of_sqR_le (hsStar g).1 hsq_b
      have hsq_z : sqR z - sqR (βstar j) ≤
          ofRat 2 * sStar g * absR (z - βstar j) + sqR (absR (z - βstar j)) := by
        have h1 := sqR_sub_absR_le (βstar j) z
        have hle := le_absR (sqR z - sqR (βstar j))
        have hm := mul_le_mul_of_nonneg_right
          (by have := mul_le_mul_of_nonneg_left habs_b (le_of_lt (ofRat_two_pos (R := R))); grind :
            ofRat 2 * absR (βstar j) + absR (z - βstar j) ≤ ofRat 2 * sStar g + absR (z - βstar j))
          (absR_nonneg (z - βstar j))
        have htrans := le_trans (le_trans hle h1) hm
        unfold sqR at htrans ⊢; grind
      have hsq_s' : sqR (sStar g + absR (z - βstar j)) =
          sqR (sStar g) + ofRat 2 * sStar g * absR (z - βstar j) + sqR (absR (z - βstar j)) := by
        unfold sqR; grind
      have := (hsStar g).2; grind
    · simp only [hmem, ↓reduceIte]
      have heq : rangeSumR (P.g0 g) (P.g1 g) (fun k => sqR (β' k)) =
          rangeSumR (P.g0 g) (P.g1 g) (fun k => sqR (βstar k)) :=
        rangeSumR_congr fun k h0 h1 => by
          have hne : k ≠ j := fun h => hmem (h ▸ ⟨h0, h1⟩)
          simp [β', hne]
      rw [heq]; exact hsStar g
  have hopt := hmin β' s' hβ'_feas hs'_norm
  have hfit : ofRat (1 / 2) * normSqR (P.resR β') - ofRat (1 / 2) * normSqR (P.resR βstar) =
      ofRat (1 / 2) * P.colSqR j * sqR (z - βstar j) - P.corrR βstar j * (z - βstar j) := by
    have hns : normSqR (P.resR β') - normSqR (P.resR βstar) =
        P.colSqR j * sqR (z - βstar j) - ofRat 2 * P.corrR βstar j * (z - βstar j) := by
      unfold normSqR UnifiedProb.colSqR UnifiedProb.corrR
      rw [← finSumR_sub, mul_comm _ (sqR (z - βstar j)), ← finSumR_mul_left,
        show ofRat 2 * finSumR (fun i => ofRat (P.X i j) * P.resR βstar i) * (z - βstar j) =
          finSumR (fun i => ofRat 2 * (z - βstar j) * (ofRat (P.X i j) * P.resR βstar i)) by
          rw [mul_assoc, mul_comm (finSumR _), ← mul_assoc, ← finSumR_mul_left],
        ← finSumR_sub]
      exact finSumR_congr fun i => by
        rw [setCoordR_resR P βstar j z i]; unfold sqR; grind
    have hhalf2 : ofRat (R := R) (1 / 2) * ofRat 2 = ofRat 1 := by
      rw [← ofRat_mul]; exact congrArg ofRat (by grind)
    have h1 : ofRat (1 / 2) * (normSqR (P.resR β') - normSqR (P.resR βstar)) =
        ofRat (1 / 2) * P.colSqR j * sqR (z - βstar j) - P.corrR βstar j * (z - βstar j) := by
      rw [hns]
      have h2 : ofRat (1 / 2) * (P.colSqR j * sqR (z - βstar j) -
          ofRat 2 * P.corrR βstar j * (z - βstar j)) =
          ofRat (1 / 2) * P.colSqR j * sqR (z - βstar j) -
          (ofRat (1 / 2) * ofRat 2) * (P.corrR βstar j * (z - βstar j)) := by grind
      rw [h2, hhalf2, one_mul]
    grind
  have hpen : finSumR (fun g => P.blockPenR g β' (s' g)) -
      finSumR (fun g => P.blockPenR g βstar (sStar g)) =
      P.penCoordR j z - P.penCoordR j (βstar j) := by
    rw [← finSumR_sub]
    obtain ⟨g0, hg0, hg1, huniq⟩ := partition_unique_blockR P.effNg P.gPtr P.hgPtrMono j.val
      (by rw [P.hgPtr0]; exact Nat.zero_le _) (by rw [P.hgPtrLast]; exact j.isLt)
    have hcongr : finSumR (fun g => P.blockPenR g β' (s' g) - P.blockPenR g βstar (sStar g)) =
        finSumR (fun g => if g = g0 then P.penCoordR j z - P.penCoordR j (βstar j) else 0) := by
      refine finSumR_congr fun g => ?_
      by_cases hgg : g = g0
      · subst hgg; simp only [↓reduceIte]
        have hbase_diff : rangeSumR (P.g0 g) (P.g1 g) (fun k => P.penCoordR k (β' k)) -
            rangeSumR (P.g0 g) (P.g1 g) (fun k => P.penCoordR k (βstar k)) =
            P.penCoordR j z - P.penCoordR j (βstar j) := by
          rw [← rangeSumR_sub]; unfold rangeSumR
          rw [finSumR_congr (g := fun k => if k = j then
              P.penCoordR j z - P.penCoordR j (βstar j) else 0) (fun k => by
            by_cases hkj : k = j
            · subst hkj; dsimp only [β', UnifiedProb.g0, UnifiedProb.g1]
              simp only [hg0, hg1, and_self, ↓reduceIte]
            · dsimp only [β']; simp only [hkj, ↓reduceIte]; split <;> grind), finSumR_ite_eq]
        unfold UnifiedProb.blockPenR
        rcases hbwen g hg0 hg1 with hk | hw
        · rw [hk]; exact hbase_diff
        · have hw0 : ofRat (R := R) (P.gWeight g) = 0 := by rw [hw, ofRat_zero]
          have hw20 : ofRat (R := R) (P.gWeight g / 2) = 0 := by
            rw [hw, show (0 : Rat) / 2 = 0 by grind, ofRat_zero]
          cases P.gKind g <;> simp only [hw0, hw20, zero_mul, add_zero] <;> exact hbase_diff
      · simp only [hgg, ↓reduceIte]
        have hnot : ¬(P.g0 g ≤ j.val ∧ j.val < P.g1 g) := fun hm => hgg (huniq g hm)
        have hβeq : ∀ k : Fin P.p, P.g0 g ≤ k.val → k.val < P.g1 g → β' k = βstar k := by
          intro k h0 h1; have hne : k ≠ j := fun h => hnot (h ▸ ⟨h0, h1⟩); simp [β', hne]
        have hseq : s' g = sStar g := by simp [s', hnot]
        unfold UnifiedProb.blockPenR
        have hbase : rangeSumR (P.g0 g) (P.g1 g) (fun k => P.penCoordR k (β' k)) =
            rangeSumR (P.g0 g) (P.g1 g) (fun k => P.penCoordR k (βstar k)) :=
          rangeSumR_congr fun k h0 h1 => by rw [hβeq k h0 h1]
        have habs : rangeSumR (P.g0 g) (P.g1 g) (fun k => absR (β' k)) =
            rangeSumR (P.g0 g) (P.g1 g) (fun k => absR (βstar k)) :=
          rangeSumR_congr fun k h0 h1 => by rw [hβeq k h0 h1]
        cases P.gKind g <;> simp only [hbase, habs, hseq] <;> grind
    rw [hcongr, finSumR_ite_eq]
  unfold UnifiedProb.objR at hopt; grind

private theorem quad_nonneg_implies_lin_nonneg {R : Type u} [ArchimedeanField R]
    {A B Δ : R} (hA : 0 ≤ A) (hΔ : 0 < Δ)
    (h : ∀ ε : R, 0 < ε → ε ≤ Δ → 0 ≤ A * sqR ε + B * ε) : 0 ≤ B := by
  by_cases hB : 0 ≤ B
  · exact hB
  · exfalso
    have hBneg : 0 < -B := by grind
    have hden : 0 < A + ofRat 1 := by have := zero_lt_one (R := R); grind
    let ε : R := minR Δ ((-B) / (ofRat 2 * (A + ofRat 1)))
    have hε_pos : 0 < ε := lt_minR hΔ (div_pos hBneg (mul_pos ofRat_two_pos hden))
    have hε_le : ε ≤ Δ := minR_le_left _ _
    have hε_bd : ε ≤ (-B) / (ofRat 2 * (A + ofRat 1)) := minR_le_right _ _
    have hq := h ε hε_pos hε_le
    have hAε : A * ε ≤ (-B) / ofRat 2 := by
      have hm1 := mul_le_mul_of_nonneg_left hε_bd hA
      have hm2 := mul_le_mul_of_nonneg_right
        (by have := zero_lt_one (R := R); grind : A ≤ A + ofRat 1)
        (div_nonneg (le_of_lt hBneg) (mul_pos ofRat_two_pos hden))
      have hcancel : (A + ofRat 1) * ((-B) / (ofRat 2 * (A + ofRat 1))) = (-B) / ofRat 2 := by
        have h2ne : ofRat (R := R) 2 ≠ 0 := by have := ofRat_two_pos (R := R); grind
        apply mul_right_cancel h2ne
        rw [div_mul_cancel h2ne,
          show (A + ofRat 1) * ((-B) / (ofRat 2 * (A + ofRat 1))) * ofRat 2 =
            ((-B) / (ofRat 2 * (A + ofRat 1))) * (ofRat 2 * (A + ofRat 1)) by grind,
          div_mul_cancel (by have := ofRat_two_pos (R := R); grind)]
      grind
    have hlt : A * ε + B < 0 := by
      have hhalf : (-B) / ofRat 2 < -B := by rw [div_lt_iff ofRat_two_pos]; grind
      grind
    have hprod : (A * ε + B) * ε < 0 := by
      have := mul_lt_mul_of_pos_right hlt hε_pos; rwa [zero_mul] at this
    unfold sqR at hq; grind

private theorem penCoordR_right_slope {R : Type u} [ArchimedeanField R] (P : UnifiedProb)
    (j : Fin P.p) {x ε : R} (hx : 0 < x) (_hε0 : 0 < ε) (hεx : ε ≤ x) :
    P.penCoordR j (x - ε) - P.penCoordR j x =
      -ε * (ofRat (P.lamPos j) + ofRat (P.rho j) * x) + ofRat (P.rho j / 2) * sqR ε := by
  have hx0 : 0 ≤ x := le_of_lt hx
  have hxe : 0 ≤ x - ε := by grind
  unfold UnifiedProb.penCoordR posPartR negPartR
  have hnx : ¬(x ≤ 0) := by grind
  have hr2 : ofRat (R := R) (P.rho j / 2) * ofRat 2 = ofRat (P.rho j) := by
    rw [← ofRat_mul]; exact congrArg ofRat (by grind)
  by_cases hze : x - ε ≤ 0
  · simp only [hx0, hxe, hnx, hze, ↓reduceIte]; unfold sqR; grind
  · simp only [hx0, hxe, hnx, hze, ↓reduceIte]; unfold sqR; grind

private theorem penCoordR_left_slope {R : Type u} [ArchimedeanField R] (P : UnifiedProb)
    (j : Fin P.p) {x ε : R} (hx : x < 0) (_hε0 : 0 < ε) (hεx : ε ≤ -x) :
    P.penCoordR j (x + ε) - P.penCoordR j x =
      -ε * (ofRat (P.lamNeg j) - ofRat (P.rho j) * x) + ofRat (P.rho j / 2) * sqR ε := by
  have hxe : x + ε ≤ 0 := by grind
  unfold UnifiedProb.penCoordR posPartR negPartR
  have hnx : ¬(0 ≤ x) := by grind
  have hxle : x ≤ 0 := le_of_lt hx
  have hr2 : ofRat (R := R) (P.rho j / 2) * ofRat 2 = ofRat (P.rho j) := by
    rw [← ofRat_mul]; exact congrArg ofRat (by grind)
  by_cases hze : 0 ≤ x + ε
  · simp only [hze, hxe, hnx, hxle, ↓reduceIte]; unfold sqR; grind
  · simp only [hze, hxe, hnx, hxle, ↓reduceIte]; unfold sqR; grind

private theorem penCoordR_step_down_pos_or_neg {R : Type u} [ArchimedeanField R] (P : UnifiedProb)
    (j : Fin P.p) {x ε : R} (hε0 : 0 < ε) :
    (0 < x → ε ≤ x →
      P.penCoordR j (x - ε) - P.penCoordR j x =
        -ε * (ofRat (P.lamPos j) + ofRat (P.rho j) * x) + ofRat (P.rho j / 2) * sqR ε) ∧
    (x ≤ 0 →
      P.penCoordR j (x - ε) - P.penCoordR j x =
        ε * (ofRat (P.lamNeg j) - ofRat (P.rho j) * x) + ofRat (P.rho j / 2) * sqR ε) := by
  refine ⟨fun hx hεx => penCoordR_right_slope P j hx hε0 hεx, fun hx => ?_⟩
  have hxe : x - ε ≤ 0 := by grind
  have hnxe : ¬(0 ≤ x - ε) := by grind
  have hr2 : ofRat (R := R) (P.rho j / 2) * ofRat 2 = ofRat (P.rho j) := by
    rw [← ofRat_mul]; exact congrArg ofRat (by grind)
  unfold UnifiedProb.penCoordR posPartR negPartR
  by_cases hz : 0 ≤ x
  · simp only [hnxe, hxe, hz, hx, ↓reduceIte]; unfold sqR; grind
  · simp only [hnxe, hxe, hz, hx, ↓reduceIte]; unfold sqR; grind

private theorem penCoordR_step_up_pos_or_neg {R : Type u} [ArchimedeanField R] (P : UnifiedProb)
    (j : Fin P.p) {x ε : R} (hε0 : 0 < ε) :
    (0 ≤ x →
      P.penCoordR j (x + ε) - P.penCoordR j x =
        ε * (ofRat (P.lamPos j) + ofRat (P.rho j) * x) + ofRat (P.rho j / 2) * sqR ε) ∧
    (x < 0 → ε ≤ -x →
      P.penCoordR j (x + ε) - P.penCoordR j x =
        -ε * (ofRat (P.lamNeg j) - ofRat (P.rho j) * x) + ofRat (P.rho j / 2) * sqR ε) := by
  refine ⟨fun hx => ?_, fun hx hεx => penCoordR_left_slope P j hx hε0 hεx⟩
  have hxe : 0 ≤ x + ε := by grind
  have hnxe : ¬(x + ε ≤ 0) := by grind
  have hr2 : ofRat (R := R) (P.rho j / 2) * ofRat 2 = ofRat (P.rho j) := by
    rw [← ofRat_mul]; exact congrArg ofRat (by grind)
  unfold UnifiedProb.penCoordR posPartR negPartR
  by_cases hz : x ≤ 0
  · simp only [hxe, hnxe, hx, hz, ↓reduceIte]; unfold sqR; grind
  · simp only [hxe, hnxe, hx, hz, ↓reduceIte]; unfold sqR; grind

/-- **Rule 1 (Gap-Safe Zero Screening over `[ArchimedeanField R]`):** -/
public theorem UnifiedProb.screen_zero_of_corrR_bounds {R : Type u} [ArchimedeanField R]
    (P : UnifiedProb) {βstar : Fin P.p → R} {sStar : Fin P.effNg → R}
    (hstar : P.BoxFeasR βstar) (hsStar : P.NormBoundsR βstar sStar)
    (hmin : ∀ (z : Fin P.p → R) (sz : Fin P.effNg → R),
      P.BoxFeasR z → P.NormBoundsR z sz → P.objR βstar sStar ≤ P.objR z sz)
    (j : Fin P.p)
    (hbwen : ∀ g : Fin P.effNg, P.g0 g ≤ j.val → j.val < P.g1 g →
      P.gKind g = .bwen ∨ P.gWeight g = 0)
    {vlo vhi : Rat}
    (hlo0 : loSat (P.lo j) 0) (hhi0 : hiSat (P.hi j) 0)
    (hcLo : ofRat vlo ≤ P.corrR βstar j) (hcHi : P.corrR βstar j ≤ ofRat vhi)
    (hpos : vhi < P.lamPos j ∨ ∃ h, P.hi j = some h ∧ h ≤ 0)
    (hneg : -P.lamNeg j < vlo ∨ ∃ l, P.lo j = some l ∧ 0 ≤ l) :
    βstar j = 0 := by
  have hcurv_nn : (0 : R) ≤ ofRat (1 / 2) * P.colSqR j + ofRat (P.rho j / 2) := by
    have hc : (0 : R) ≤ P.colSqR j := finSumR_nonneg (R := R) fun _ => sq_nonneg _
    have hm := mul_nonneg (le_of_lt (ofRat_half_pos (R := R))) hc
    have hr := ofRat_nonneg (R := R) (rat_div_nonneg (P.hrho j) (by decide : (0 : Rat) < 2))
    grind
  by_cases hgt : 0 < βstar j
  · exfalso
    have hvp : vhi < P.lamPos j := by
      rcases hpos with h | ⟨h, hEq, hle⟩
      · exact h
      · have hhiS := (hstar j).2; rw [hEq] at hhiS; unfold hiSatR at hhiS
        have := ofRat_le (R := R) hle; rw [ofRat_zero] at this; grind
    have hslope : 0 ≤ P.corrR βstar j - ofRat (P.lamPos j) - ofRat (P.rho j) * βstar j := by
      apply quad_nonneg_implies_lin_nonneg hcurv_nn hgt
      intro ε hε0 hεle
      have hlo_z : loSatR (P.lo j) (βstar j - ε) := by
        cases hlo : P.lo j with
        | none => trivial
        | some l =>
          rw [hlo] at hlo0; unfold loSat at hlo0; unfold loSatR
          have := ofRat_le (R := R) hlo0; rw [ofRat_zero] at this; grind
      have hhi_z : hiSatR (P.hi j) (βstar j - ε) := by
        have hhiS := (hstar j).2; cases hhi : P.hi j with
        | none => trivial
        | some h' => rw [hhi] at hhiS; unfold hiSatR at hhiS ⊢; grind
      have hex := min_coord_excess_R P hstar hsStar hmin j hbwen hlo_z hhi_z
      rw [penCoordR_right_slope P j hgt hε0 hεle] at hex
      have hsqe : sqR (βstar j - ε - βstar j) = sqR ε := by unfold sqR; grind
      rw [hsqe] at hex; grind
    have hrho_nn : 0 ≤ ofRat (P.rho j) * βstar j :=
      mul_nonneg (ofRat_nonneg (P.hrho j)) (le_of_lt hgt)
    have hvlt := ofRat_lt (R := R) hvp; grind
  · by_cases hlt : βstar j < 0
    · exfalso
      have hvn : -P.lamNeg j < vlo := by
        rcases hneg with h | ⟨l, hEq, hge⟩
        · exact h
        · have hloS := (hstar j).1; rw [hEq] at hloS; unfold loSatR at hloS
          have := ofRat_le (R := R) hge; rw [ofRat_zero] at this; grind
      have hslope : 0 ≤ -P.corrR βstar j - ofRat (P.lamNeg j) + ofRat (P.rho j) * βstar j := by
        apply quad_nonneg_implies_lin_nonneg hcurv_nn (by grind : 0 < -βstar j)
        intro ε hε0 hεle
        have hlo_z : loSatR (P.lo j) (βstar j + ε) := by
          have hloS := (hstar j).1; cases hlo : P.lo j with
          | none => trivial
          | some l => rw [hlo] at hloS; unfold loSatR at hloS ⊢; grind
        have hhi_z : hiSatR (P.hi j) (βstar j + ε) := by
          cases hhi : P.hi j with
          | none => trivial
          | some h' =>
            rw [hhi] at hhi0; unfold hiSat at hhi0; unfold hiSatR
            have := ofRat_le (R := R) hhi0; rw [ofRat_zero] at this; grind
        have hex := min_coord_excess_R P hstar hsStar hmin j hbwen hlo_z hhi_z
        rw [penCoordR_left_slope P j hlt hε0 hεle] at hex
        have hsqe : sqR (βstar j + ε - βstar j) = sqR ε := by unfold sqR; grind
        rw [hsqe] at hex; grind
      have hrho_nn : 0 ≤ ofRat (P.rho j) * (-βstar j) :=
        mul_nonneg (ofRat_nonneg (P.hrho j)) (by grind)
      have hvgt := ofRat_lt (R := R) hvn; rw [ofRat_neg] at hvgt; grind
    · grind

/-- **Rule 2 (Gap-Safe Lower-Box Saturation over `[ArchimedeanField R]`):** -/
public theorem UnifiedProb.screen_lo_of_corrR_bounds {R : Type u} [ArchimedeanField R]
    (P : UnifiedProb) {βstar : Fin P.p → R} {sStar : Fin P.effNg → R}
    (hstar : P.BoxFeasR βstar) (hsStar : P.NormBoundsR βstar sStar)
    (hmin : ∀ (z : Fin P.p → R) (sz : Fin P.effNg → R),
      P.BoxFeasR z → P.NormBoundsR z sz → P.objR βstar sStar ≤ P.objR z sz)
    (j : Fin P.p)
    (hbwen : ∀ g : Fin P.effNg, P.g0 g ≤ j.val → j.val < P.g1 g →
      P.gKind g = .bwen ∨ P.gWeight g = 0)
    {lj vhi : Rat} (hloEq : P.lo j = some lj)
    (hcHi : P.corrR βstar j ≤ ofRat vhi)
    (hlt : vhi < (if 0 ≤ lj then P.lamPos j else -P.lamNeg j) + P.rho j * lj) :
    βstar j = ofRat lj := by
  have hloS := (hstar j).1; rw [hloEq] at hloS; unfold loSatR at hloS
  have hcurv_nn : (0 : R) ≤ ofRat (1 / 2) * P.colSqR j + ofRat (P.rho j / 2) := by
    have hc : (0 : R) ≤ P.colSqR j := finSumR_nonneg (R := R) fun _ => sq_nonneg _
    have hm := mul_nonneg (le_of_lt (ofRat_half_pos (R := R))) hc
    have hr := ofRat_nonneg (R := R) (rat_div_nonneg (P.hrho j) (by decide : (0 : Rat) < 2))
    grind
  by_cases hgt : ofRat lj < βstar j
  · exfalso
    have hrho_le : ofRat (P.rho j) * ofRat lj ≤ ofRat (P.rho j) * βstar j :=
      mul_le_mul_of_nonneg_left (le_of_lt hgt) (ofRat_nonneg (P.hrho j))
    by_cases hpos : 0 < βstar j
    · let Δ : R := minR (βstar j - ofRat lj) (βstar j)
      have hΔ : 0 < Δ := lt_minR (by grind) hpos
      have hslope : 0 ≤ P.corrR βstar j - ofRat (P.lamPos j) - ofRat (P.rho j) * βstar j := by
        apply quad_nonneg_implies_lin_nonneg hcurv_nn hΔ
        intro ε hε0 hεle
        have hε_lj : ε ≤ βstar j - ofRat lj := le_trans hεle (minR_le_left _ _)
        have hε_x : ε ≤ βstar j := le_trans hεle (minR_le_right _ _)
        have hlo_z : loSatR (P.lo j) (βstar j - ε) := by rw [hloEq]; unfold loSatR; grind
        have hhi_z : hiSatR (P.hi j) (βstar j - ε) := by
          have hhiS := (hstar j).2; cases hhi : P.hi j with
          | none => trivial
          | some h' => rw [hhi] at hhiS; unfold hiSatR at hhiS ⊢; grind
        have hex := min_coord_excess_R P hstar hsStar hmin j hbwen hlo_z hhi_z
        rw [(penCoordR_step_down_pos_or_neg P j hε0).1 hpos hε_x] at hex
        have hsqe : sqR (βstar j - ε - βstar j) = sqR ε := by unfold sqR; grind
        rw [hsqe] at hex; grind
      have hltR := ofRat_lt (R := R) hlt; rw [ofRat_add, ofRat_mul] at hltR
      have hlp_nn := ofRat_nonneg (R := R) (P.hlamPos j)
      have hln_nn := ofRat_nonneg (R := R) (P.hlamNeg j)
      split at hltR
      · grind
      · rw [ofRat_neg] at hltR; grind
    · have hle0 : βstar j ≤ 0 := by grind
      have hlj_neg : ¬(0 ≤ lj) := by
        intro h0; have := ofRat_nonneg (R := R) h0; grind
      simp only [hlj_neg, ↓reduceIte] at hlt
      have hslope : 0 ≤ P.corrR βstar j + ofRat (P.lamNeg j) - ofRat (P.rho j) * βstar j := by
        apply quad_nonneg_implies_lin_nonneg hcurv_nn (by grind : 0 < βstar j - ofRat lj)
        intro ε hε0 hεle
        have hlo_z : loSatR (P.lo j) (βstar j - ε) := by rw [hloEq]; unfold loSatR; grind
        have hhi_z : hiSatR (P.hi j) (βstar j - ε) := by
          have hhiS := (hstar j).2; cases hhi : P.hi j with
          | none => trivial
          | some h' => rw [hhi] at hhiS; unfold hiSatR at hhiS ⊢; grind
        have hex := min_coord_excess_R P hstar hsStar hmin j hbwen hlo_z hhi_z
        rw [(penCoordR_step_down_pos_or_neg P j hε0).2 hle0] at hex
        have hsqe : sqR (βstar j - ε - βstar j) = sqR ε := by unfold sqR; grind
        rw [hsqe] at hex; grind
      have hltR := ofRat_lt (R := R) hlt; rw [ofRat_add, ofRat_neg, ofRat_mul] at hltR; grind
  · grind

/-- **Rule 3 (Gap-Safe Upper-Box Saturation over `[ArchimedeanField R]`):** -/
public theorem UnifiedProb.screen_hi_of_corrR_bounds {R : Type u} [ArchimedeanField R]
    (P : UnifiedProb) {βstar : Fin P.p → R} {sStar : Fin P.effNg → R}
    (hstar : P.BoxFeasR βstar) (hsStar : P.NormBoundsR βstar sStar)
    (hmin : ∀ (z : Fin P.p → R) (sz : Fin P.effNg → R),
      P.BoxFeasR z → P.NormBoundsR z sz → P.objR βstar sStar ≤ P.objR z sz)
    (j : Fin P.p)
    (hbwen : ∀ g : Fin P.effNg, P.g0 g ≤ j.val → j.val < P.g1 g →
      P.gKind g = .bwen ∨ P.gWeight g = 0)
    {hj vlo : Rat} (hhiEq : P.hi j = some hj)
    (hcLo : ofRat vlo ≤ P.corrR βstar j)
    (hgt : (if hj ≤ 0 then -P.lamNeg j else P.lamPos j) + P.rho j * hj < vlo) :
    βstar j = ofRat hj := by
  have hhiS := (hstar j).2; rw [hhiEq] at hhiS; unfold hiSatR at hhiS
  have hcurv_nn : (0 : R) ≤ ofRat (1 / 2) * P.colSqR j + ofRat (P.rho j / 2) := by
    have hc : (0 : R) ≤ P.colSqR j := finSumR_nonneg (R := R) fun _ => sq_nonneg _
    have hm := mul_nonneg (le_of_lt (ofRat_half_pos (R := R))) hc
    have hr := ofRat_nonneg (R := R) (rat_div_nonneg (P.hrho j) (by decide : (0 : Rat) < 2))
    grind
  by_cases hlt : βstar j < ofRat hj
  · exfalso
    have hrho_le : ofRat (P.rho j) * βstar j ≤ ofRat (P.rho j) * ofRat hj :=
      mul_le_mul_of_nonneg_left (le_of_lt hlt) (ofRat_nonneg (P.hrho j))
    by_cases hneg : βstar j < 0
    · let Δ : R := minR (ofRat hj - βstar j) (-βstar j)
      have hΔ : 0 < Δ := lt_minR (by grind) (by grind)
      have hslope : 0 ≤ -P.corrR βstar j - ofRat (P.lamNeg j) + ofRat (P.rho j) * βstar j := by
        apply quad_nonneg_implies_lin_nonneg hcurv_nn hΔ
        intro ε hε0 hεle
        have hε_hj : ε ≤ ofRat hj - βstar j := le_trans hεle (minR_le_left _ _)
        have hε_x : ε ≤ -βstar j := le_trans hεle (minR_le_right _ _)
        have hlo_z : loSatR (P.lo j) (βstar j + ε) := by
          have hloS := (hstar j).1; cases hlo : P.lo j with
          | none => trivial
          | some l => rw [hlo] at hloS; unfold loSatR at hloS ⊢; grind
        have hhi_z : hiSatR (P.hi j) (βstar j + ε) := by rw [hhiEq]; unfold hiSatR; grind
        have hex := min_coord_excess_R P hstar hsStar hmin j hbwen hlo_z hhi_z
        rw [(penCoordR_step_up_pos_or_neg P j hε0).2 hneg hε_x] at hex
        have hsqe : sqR (βstar j + ε - βstar j) = sqR ε := by unfold sqR; grind
        rw [hsqe] at hex; grind
      have hgtR := ofRat_lt (R := R) hgt; rw [ofRat_add, ofRat_mul] at hgtR
      have hlp_nn := ofRat_nonneg (R := R) (P.hlamPos j)
      have hln_nn := ofRat_nonneg (R := R) (P.hlamNeg j)
      split at hgtR
      · rw [ofRat_neg] at hgtR; grind
      · grind
    · have hge0 : 0 ≤ βstar j := by grind
      have hhj_pos : ¬(hj ≤ 0) := by
        intro h0; have := ofRat_le (R := R) h0; rw [ofRat_zero] at this; grind
      simp only [hhj_pos, ↓reduceIte] at hgt
      have hslope : 0 ≤ -P.corrR βstar j + ofRat (P.lamPos j) + ofRat (P.rho j) * βstar j := by
        apply quad_nonneg_implies_lin_nonneg hcurv_nn (by grind : 0 < ofRat hj - βstar j)
        intro ε hε0 hεle
        have hlo_z : loSatR (P.lo j) (βstar j + ε) := by
          have hloS := (hstar j).1; cases hlo : P.lo j with
          | none => trivial
          | some l => rw [hlo] at hloS; unfold loSatR at hloS ⊢; grind
        have hhi_z : hiSatR (P.hi j) (βstar j + ε) := by rw [hhiEq]; unfold hiSatR; grind
        have hex := min_coord_excess_R P hstar hsStar hmin j hbwen hlo_z hhi_z
        rw [(penCoordR_step_up_pos_or_neg P j hε0).1 hge0] at hex
        have hsqe : sqR (βstar j + ε - βstar j) = sqR ε := by unfold sqR; grind
        rw [hsqe] at hex; grind
      have hgtR := ofRat_lt (R := R) hgt; rw [ofRat_add, ofRat_mul] at hgtR; grind
  · grind

/-! ## 4. Universe-0 `ScreenFlagCert` & Direct `[ArchimedeanField R]` Soundness -/

/-- Universe-0 Gap-Safe screening certificate for a `screen[0..p)` byte array relative to dual
vector `θ` and dual-sphere radius `rad ≥ 0` (`1#8` = ZERO, `2#8` = LO, `3#8` = HI). -/
@[expose] public def ScreenFlagCert (P : UnifiedProb) (θ : RVec P.n) (rad : Rat)
    (scrBs : List (BitVec 8)) : Prop :=
  ∀ j : Fin P.p,
    (scrBs.getD j.val 0#8 = 1#8 →
      (P.lo j = some 0 ∧ P.hi j = some 0) ∨
      (loSat (P.lo j) 0 ∧ hiSat (P.hi j) 0 ∧
        ∃ tmpLo tmpHi cn delta vlo vhi : Rat,
          0 ≤ cn ∧ finSum (fun i : Fin P.n => ratSq (P.X i j)) ≤ ratSq cn ∧
          tmpLo ≤ P.xtVec θ j ∧ P.xtVec θ j ≤ tmpHi ∧
          cn * rad ≤ delta ∧ vlo ≤ tmpLo - delta ∧ tmpHi + delta ≤ vhi ∧
          (vhi < P.lamPos j ∨ ∃ h, P.hi j = some h ∧ h ≤ 0) ∧
          (-P.lamNeg j < vlo ∨ ∃ l, P.lo j = some l ∧ 0 ≤ l))) ∧
    (scrBs.getD j.val 0#8 = 2#8 →
      ∃ lj : Rat, P.lo j = some lj ∧
        (P.hi j = some lj ∨
          ∃ tmpLo tmpHi cn delta vlo vhi : Rat,
            0 ≤ cn ∧ finSum (fun i : Fin P.n => ratSq (P.X i j)) ≤ ratSq cn ∧
            tmpLo ≤ P.xtVec θ j ∧ P.xtVec θ j ≤ tmpHi ∧
            cn * rad ≤ delta ∧ vlo ≤ tmpLo - delta ∧ tmpHi + delta ≤ vhi ∧
            vhi < (if 0 ≤ lj then P.lamPos j else -P.lamNeg j) + P.rho j * lj)) ∧
    (scrBs.getD j.val 0#8 = 3#8 →
      ∃ hj : Rat, P.hi j = some hj ∧
        (P.lo j = some hj ∨
          ∃ tmpLo tmpHi cn delta vlo vhi : Rat,
            0 ≤ cn ∧ finSum (fun i : Fin P.n => ratSq (P.X i j)) ≤ ratSq cn ∧
            tmpLo ≤ P.xtVec θ j ∧ P.xtVec θ j ≤ tmpHi ∧
            cn * rad ≤ delta ∧ vlo ≤ tmpLo - delta ∧ tmpHi + delta ≤ vhi ∧
            (if hj ≤ 0 then -P.lamNeg j else P.lamPos j) + P.rho j * hj < vlo))

public theorem UnifiedProb.screenFlagCert_replicate_zero (P : UnifiedProb)
    (θ : RVec P.n) (rad : Rat) :
    ScreenFlagCert P θ rad (List.replicate P.p 0#8) := by
  intro j
  have h0 : (List.replicate P.p 0#8).getD j.val 0#8 = 0#8 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    simp [j.isLt]
  refine ⟨fun h => absurd (h0.symm.trans h) (by decide),
    fun h => absurd (h0.symm.trans h) (by decide),
    fun h => absurd (h0.symm.trans h) (by decide)⟩

/-- **Master `[ArchimedeanField R]` Gap-Safe `screen[p]` Soundness (`<= std3`):**
For ANY `[ArchimedeanField R]`, ANY Tier-1 `UnifiedProb` `P` (`∀ g, gKind = .bwen ∨ gWeight = 0`),
ANY `ScreenFlagCert P θ rad scrBs`, and ANY global minimizer `(β*, s*)` over `R^p` inside the
dual sphere `‖P.resR β* - ofRat ∘ θ‖₂² ≤ ofRat (ratSq rad)`:
- `scrBs[j] = 1#8` (`BWEN_SCREEN_ZERO`) → **`β* j = 0`**
- `scrBs[j] = 2#8` (`BWEN_SCREEN_LO`) → **`∃ l, P.lo j = some l ∧ β* j = ofRat l`**
- `scrBs[j] = 3#8` (`BWEN_SCREEN_HI`) → **`∃ h, P.hi j = some h ∧ β* j = ofRat h`**! -/
public theorem UnifiedProb.screenFlagCert_archimedean {R : Type u} [ArchimedeanField R]
    (P : UnifiedProb) {θ : RVec P.n} {rad : Rat} {scrBs : List (BitVec 8)}
    (hbwen : ∀ g : Fin P.effNg, P.gKind g = .bwen ∨ P.gWeight g = 0)
    (hrad0 : 0 ≤ rad) (hcert : ScreenFlagCert P θ rad scrBs)
    {βstar : Fin P.p → R} {sStar : Fin P.effNg → R}
    (hstar : P.BoxFeasR βstar) (hsStar : P.NormBoundsR βstar sStar)
    (hmin : ∀ (z : Fin P.p → R) (sz : Fin P.effNg → R),
      P.BoxFeasR z → P.NormBoundsR z sz → P.objR βstar sStar ≤ P.objR z sz)
    (hsph : normSqR (fun i => P.resR βstar i - ofRat (θ i)) ≤ ofRat (ratSq rad)) :
    ∀ j : Fin P.p,
      (scrBs.getD j.val 0#8 = 1#8 → βstar j = 0) ∧
      (scrBs.getD j.val 0#8 = 2#8 → ∃ l : Rat, P.lo j = some l ∧ βstar j = ofRat l) ∧
      (scrBs.getD j.val 0#8 = 3#8 → ∃ h : Rat, P.hi j = some h ∧ βstar j = ofRat h) := by
  intro j
  have hbj : ∀ g : Fin P.effNg, P.g0 g ≤ j.val → j.val < P.g1 g →
      P.gKind g = .bwen ∨ P.gWeight g = 0 := fun g _ _ => hbwen g
  refine ⟨fun hz => ?_, fun hl => ?_, fun hh => ?_⟩
  · rcases (hcert j).1 hz with ⟨hlo0, hhi0⟩ |
        ⟨hlo0, hhi0, tmpLo, tmpHi, cn, delta, vlo, vhi, hcn0, hcnSq, hdl, hdh, hdel, hvl, hvh,
          hpos, hneg⟩
    · have h1 := (hstar j).1; have h2 := (hstar j).2
      rw [hlo0] at h1; rw [hhi0] at h2
      dsimp only [loSatR] at h1; dsimp only [hiSatR] at h2
      rw [ofRat_zero] at h1 h2; exact le_antisymm h2 h1
    · obtain ⟨hcLo, hcHi⟩ :=
        P.corrR_bracket_of_sphere j hcn0 hcnSq hrad0 hsph hdl hdh hdel hvl hvh
      exact P.screen_zero_of_corrR_bounds hstar hsStar hmin j hbj hlo0 hhi0 hcLo hcHi hpos hneg
  · obtain ⟨lj, hloEq, hcase⟩ := (hcert j).2.1 hl
    refine ⟨lj, hloEq, ?_⟩
    rcases hcase with hhiEq |
        ⟨tmpLo, tmpHi, cn, delta, vlo, vhi, hcn0, hcnSq, hdl, hdh, hdel, hvl, hvh, hlt⟩
    · have h1 := (hstar j).1; have h2 := (hstar j).2
      rw [hloEq] at h1; rw [hhiEq] at h2; unfold loSatR at h1; unfold hiSatR at h2
      exact le_antisymm h2 h1
    · obtain ⟨_, hcHi⟩ :=
        P.corrR_bracket_of_sphere j hcn0 hcnSq hrad0 hsph hdl hdh hdel hvl hvh
      exact P.screen_lo_of_corrR_bounds hstar hsStar hmin j hbj hloEq hcHi hlt
  · obtain ⟨hj, hhiEq, hcase⟩ := (hcert j).2.2 hh
    refine ⟨hj, hhiEq, ?_⟩
    rcases hcase with hloEq |
        ⟨tmpLo, tmpHi, cn, delta, vlo, vhi, hcn0, hcnSq, hdl, hdh, hdel, hvl, hvh, hgt⟩
    · have h1 := (hstar j).1; have h2 := (hstar j).2
      rw [hloEq] at h1; rw [hhiEq] at h2; unfold loSatR at h1; unfold hiSatR at h2
      exact le_antisymm h2 h1
    · obtain ⟨hcLo, _⟩ :=
        P.corrR_bracket_of_sphere j hcn0 hcnSq hrad0 hsph hdl hdh hdel hvl hvh
      exact P.screen_hi_of_corrR_bounds hstar hsStar hmin j hbj hhiEq hcLo hgt

/-- Rational (`R = Rat`) specialization of `UnifiedProb.screenFlagCert_archimedean`. -/
public theorem UnifiedProb.screenFlagCert_rat
    (P : UnifiedProb) {θ : RVec P.n} {rad : Rat} {scrBs : List (BitVec 8)}
    (hbwen : ∀ g : Fin P.effNg, P.gKind g = .bwen ∨ P.gWeight g = 0)
    (hrad0 : 0 ≤ rad) (hcert : ScreenFlagCert P θ rad scrBs)
    {βstar : RVec P.p} {sStar : Fin P.effNg → Rat}
    (hstar : P.BoxFeas βstar) (hsStar : P.NormBounds βstar sStar)
    (hmin : ∀ (z : RVec P.p) (sz : Fin P.effNg → Rat),
      P.BoxFeas z → P.NormBounds z sz → P.unifiedObj βstar sStar ≤ P.unifiedObj z sz)
    (hsph : normSq (vecSub (P.res βstar) θ) ≤ ratSq rad) :
    ∀ j : Fin P.p,
      (scrBs.getD j.val 0#8 = 1#8 → βstar j = 0) ∧
      (scrBs.getD j.val 0#8 = 2#8 → ∃ l : Rat, P.lo j = some l ∧ βstar j = l) ∧
      (scrBs.getD j.val 0#8 = 3#8 → ∃ h : Rat, P.hi j = some h ∧ βstar j = h) := by
  have hR := P.screenFlagCert_archimedean (R := Rat) hbwen hrad0 hcert
    ((P.boxFeasR_ofRat_iff (R := Rat) βstar).mpr hstar)
    ((P.normBoundsR_ofRat_iff (R := Rat) βstar sStar).mpr hsStar)
    (fun z sz hz hsz => by
      have h1 := hmin z sz ((P.boxFeasR_ofRat_iff (R := Rat) z).mp hz)
        ((P.normBoundsR_ofRat_iff (R := Rat) z sz).mp hsz)
      have h2 := P.objR_ofRat (R := Rat) βstar sStar
      have h3 := P.objR_ofRat (R := Rat) z sz
      change P.objR (R := Rat) βstar sStar ≤ P.objR (R := Rat) z sz
      change P.objR (R := Rat) βstar sStar = P.unifiedObj βstar sStar at h2
      change P.objR (R := Rat) z sz = P.unifiedObj z sz at h3
      rw [h2, h3]; exact h1)
    (by
      have hof : ofRat (R := Rat) (normSq (vecSub (P.res βstar) θ)) ≤
          ofRat (R := Rat) (ratSq rad) := ofRat_le hsph
      rw [ofRat_normSq] at hof
      have heq : normSqR (R := Rat) (fun i => ofRat (vecSub (P.res βstar) θ i)) =
          normSqR (R := Rat) (fun i => P.resR βstar i - ofRat (θ i)) := by
        unfold normSqR; exact finSumR_congr fun i => by
          have hr := P.resR_ofRat (R := Rat) βstar i
          change sqR (R := Rat) (P.res βstar i - θ i) = sqR (R := Rat) (P.resR βstar i - θ i)
          change P.resR (R := Rat) βstar i = P.res βstar i at hr
          rw [hr]
      rwa [heq] at hof)
  intro j
  obtain ⟨h1, h2, h3⟩ := hR j
  exact ⟨h1, h2, h3⟩

end LeanQbe.T.Examples.NumOpt.Spec
