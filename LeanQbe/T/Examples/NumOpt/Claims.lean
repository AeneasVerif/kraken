/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proc
public import LeanQbe.T.Examples.NumOpt.Proc.DualShard
public import LeanQbe.T.Examples.NumOpt.Proc.DualShardAvx512
public import LeanQbe.T.Examples.NumOpt.Proc.L0CardChecker
public import LeanQbe.T.Examples.NumOpt.Proc.L0CardCheckerAvx512
public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0CardTreeBound
public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0RscAndCoercive
public import LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanLifts
import LeanQbe.T.Native.Std3Guard
import Init.Grind
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Claims`: Arch-Free Presentation Facade for Verified Numerical Optimization (`<= std3`)

ISA-isolated (ZERO `Amd64` / `Arm64` imports) single-entry presentation module exposing all
arch-free mathematical and verified-procedure headlines for `NumOpt`:

1. **Unconditional `UnifiedProb` Dual Sphere & Prediction/Primal Distance (`BWEN`, `ELITIST_L12`,
   `GROUP_SGL`, ANY box bounds)**:
   - `UnifiedProb.universal_dual_sphere`: `‖res(β*) - θ‖₂² ≤ 2 * gap` over `ℚ` across all 3 block
     kinds (`BWEN`, `ELITIST_L12`, `GROUP_SGL`) and arbitrary box bounds.
   - `UnifiedProb.residual_and_primal_dist_sq_le`: sharp simultaneous prediction + strong-convexity
     primal distance `‖r(β) - r(β*)‖₂² + ρMin * ‖β - β*‖₂² ≤ 2 * tol` over **any**
     `[ArchimedeanField R]` (`ℝ`, constructive `CReal`, or `ℚ`) — valid even at `ρMin = 0`!
2. **Arch-Free Verified Procedures & `hRun`-Free Arena Guarantees**:
   - Dense `BWN1` & Sparse `BWN2` CSC checkers (`bwen_checker_duality_sound`,
     `bwen_checker_unified_dual_sphere`, `bwen_csc_checker_duality_sound`).
   - `hRun`-free safeguarded convex solver (`bwen_vsolv_duality_sound_arena`,
     `bwen_vsolv_code_convergence_arena`, `bwen_vsolv_rho0_convergence_arena`,
     `bwen_vsolv_dual_gap_termination_arena`, `bwen_vsolv_tier2_block_convergence_arena`,
     `bwen_vsolv_coercive_{enet,lasso}_convergence_arena`).
   - Exact `ℓ₀` Branch-and-Bound & `ℓ₀`-Card / Path / Best-`M` Rashomon
     (`l0_vsolv_global_opt_complete_arena`, `l0_card_topm_rashomon_sound_arena`,
     `l0_card_global_opt_sound_arena`, `l0_card_path_sound_arena`).

For the closed x86-64 `byteSem` machine-code presentation facade (including Total Termination via
`Realization.exists_returns`), see `LeanQbe.T.Examples.NumOpt.Amd64.Claims`.
-/

set_option autoImplicit false

universe u

namespace LeanQbe.T.Examples.NumOpt.Claims

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.NumOpt
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Spec.ArchimedeanField

/-! ## 1. Unconditional `UnifiedProb` Universal Dual Sphere & Sharp Residual+Primal Distance -/

/-- **Unconditional `UnifiedProb` Universal Dual Sphere (`BWEN` + `ELITIST_L12` + `GROUP_SGL`,
`<= std3`):**
For ANY `UnifiedProb` `P` (covering all 3 block regularizers and arbitrary finite/half-infinite/`±∞`
box bounds), ANY feasible `(β, s)`, ANY dual `θ` with certified block conjugate upper bounds `C`,
and ANY global minimizer `(β*, s*)`:
`‖res(β*) - θ‖₂² ≤ 2 * (P.unifiedObj β s - (⟨y, θ⟩ - ½‖θ‖₂² - ∑_g C_g))`! -/
public theorem UnifiedProb.universal_dual_sphere (P : UnifiedProb)
    {β βstar : RVec P.p} {s sStar : Fin P.effNg → Rat}
    {θ : RVec P.n} {C : Fin P.effNg → Rat} {gap : Rat}
    (hβ : P.BoxFeas β) (hs : P.NormBounds β s)
    (hstar : P.BoxFeas βstar) (hsStar : P.NormBounds βstar sStar)
    (hmin : ∀ γ sγ, P.BoxFeas γ → P.NormBounds γ sγ →
      P.unifiedObj βstar sStar ≤ P.unifiedObj γ sγ)
    (hC : ∀ g : Fin P.effNg, P.BlockConjBound g (P.xtVec θ) (C g))
    (hgap : P.unifiedObj β s - (dot P.y θ - (1 / 2) * normSq θ - finSum C) ≤ gap) :
    normSq (vecSub (P.res βstar) θ) ≤ 2 * gap := by
  have hsph := P.dual_gap_sphere hstar hsStar hC
  have hopt := hmin β s hβ hs
  grind

private def powRC {R : Type u} [ArchimedeanField R] (a : R) : Nat → R
  | 0 => ofRat 1
  | n + 1 => powRC a n * a

private theorem archOfNatC_eq {R : Type u} [ArchimedeanField R] (n : Nat) :
    @OfNat.ofNat R n
        (match n with | 0 => inferInstance | k + 1 => ⟨ofRat ((k + 1 : Nat) : Rat)⟩) =
      ofRat (n : Rat) := by
  cases n with
  | zero => exact ofRat_zero.symm
  | succ _ => rfl

private instance (priority := low) instGrindCommRingC {R : Type u} [ArchimedeanField R] :
    Lean.Grind.CommRing R where
  ofNat := fun | 0 => inferInstance | n + 1 => ⟨ofRat ((n + 1 : Nat) : Rat)⟩
  natCast := ⟨fun n => ofRat (n : Rat)⟩
  intCast := ⟨fun z => ofRat (z : Rat)⟩
  npow := ⟨powRC⟩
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
    rw [archOfNatC_eq n, Rat.natCast_add, ofRat_add]
  ofNat_eq_natCast n := archOfNatC_eq n
  intCast_neg i := by
    change ofRat ((-i : Int) : Rat) = -ofRat (i : Rat); rw [Rat.intCast_neg, ofRat_neg]
  neg_zsmul i a := by
    change ofRat ((-i : Int) : Rat) * a = -(ofRat (i : Rat) * a)
    rw [Rat.intCast_neg, ofRat_neg, neg_mul]
  intCast_ofNat n := by
    rw [archOfNatC_eq n]; change ofRat ((n : Int) : Rat) = ofRat (n : Rat); rw [Rat.intCast_natCast]

private instance (priority := low) instStdLinearOrderC {R : Type u} [ArchimedeanField R] :
    Std.IsLinearOrder R where
  le_refl := le_refl; le_trans _ _ _ := le_trans; le_antisymm _ _ := le_antisymm
  le_total := le_total

private instance (priority := low) instStdLawfulLTC {R : Type u} [ArchimedeanField R] :
    Std.LawfulOrderLT R where
  lt_iff _ _ := lt_iff_le_not_le

private instance (priority := low) instGrindOrderedAddC {R : Type u} [ArchimedeanField R] :
    Lean.Grind.OrderedAdd R where
  add_le_left_iff c := ⟨fun h => add_le_add_right h c, le_of_add_le_add_right⟩

private instance (priority := low) instGrindOrderedRingC {R : Type u} [ArchimedeanField R] :
    Lean.Grind.OrderedRing R where
  add_le_left_iff c := ⟨fun h => add_le_add_right h c, le_of_add_le_add_right⟩
  zero_lt_one := zero_lt_one
  mul_lt_mul_of_pos_left h hc := mul_lt_mul_of_pos_left h hc
  mul_lt_mul_of_pos_right h hc := mul_lt_mul_of_pos_right h hc

@[local grind =] private theorem ofRat_zero_grC {R : Type u} [ArchimedeanField R] :
    ofRat (R := R) 0 = (0 : R) := ofRat_zero
@[local grind =] private theorem ofRat_one_mul_grC {R : Type u} [ArchimedeanField R] (x : R) :
    ofRat (R := R) 1 * x = x := one_mul x
@[local grind =] private theorem mul_ofRat_one_grC {R : Type u} [ArchimedeanField R] (x : R) :
    x * ofRat (R := R) 1 = x := mul_one x
@[local grind =] private theorem ofRat_two_mul_grC {R : Type u} [ArchimedeanField R] (x : R) :
    ofRat (R := R) 2 * x = x + x := by
  have h2 : ofRat (R := R) 2 = ofRat 1 + ofRat 1 := by
    rw [← ofRat_add]; exact congrArg ofRat (by grind)
  rw [h2, right_distrib, one_mul]
@[local grind =] private theorem mul_ofRat_two_grC {R : Type u} [ArchimedeanField R] (x : R) :
    x * ofRat (R := R) 2 = x + x := by rw [mul_comm, ofRat_two_mul_grC]

private theorem le_conv_comb_c {R : Type u} [ArchimedeanField R] {a b t l : R}
    (ht0 : 0 ≤ t) (ht1 : t ≤ ofRat 1) (ha : l ≤ a) (hb : l ≤ b) :
    l ≤ (ofRat 1 - t) * a + t * b := by
  have := mul_le_mul_of_nonneg_left ha (by grind : (0 : R) ≤ ofRat 1 - t)
  have := mul_le_mul_of_nonneg_left hb ht0; grind

private theorem conv_comb_le_c {R : Type u} [ArchimedeanField R] {a b t u : R}
    (ht0 : 0 ≤ t) (ht1 : t ≤ ofRat 1) (ha : a ≤ u) (hb : b ≤ u) :
    (ofRat 1 - t) * a + t * b ≤ u := by
  have := mul_le_mul_of_nonneg_left ha (by grind : (0 : R) ≤ ofRat 1 - t)
  have := mul_le_mul_of_nonneg_left hb ht0; grind

private theorem normBoundsR_convex_c {R : Type u} [ArchimedeanField R] (P : UnifiedProb)
    {a b : Fin P.p → R} {sa sb : Fin P.effNg → R}
    (ha : P.NormBoundsR a sa) (hb : P.NormBoundsR b sb)
    {t : R} (ht0 : 0 ≤ t) (ht1 : t ≤ ofRat 1) :
    P.NormBoundsR (fun j => (ofRat 1 - t) * a j + t * b j)
      (fun g => (ofRat 1 - t) * sa g + t * sb g) := by
  intro g; have hsa := (ha g).1; have hsb := (hb g).1; have h1mt : 0 ≤ ofRat 1 - t := by grind
  refine ⟨by have := mul_nonneg h1mt hsa; have := mul_nonneg ht0 hsb; grind, ?_⟩
  have hcs := rangeSumR_cauchy_schwarz (R := R) (P.g0 g) (P.g1 g) a b
  have hprod : sqR (rangeSumR (P.g0 g) (P.g1 g) (fun j => a j * b j)) ≤ sqR (sa g * sb g) := by
    have hna := rangeSumR_nonneg (R := R) (p := P.p) (g0 := P.g0 g) (g1 := P.g1 g)
      (f := fun j => sqR (a j)) (fun j _ _ => sq_nonneg (a j))
    have := mul_le_mul_of_nonneg_left (hb g).2 hna
    have := mul_le_mul_of_nonneg_right (ha g).2 (sq_nonneg (sb g))
    have : sqR (sa g) * sqR (sb g) = sqR (sa g * sb g) := by unfold sqR; grind
    grind
  have hdot_le : rangeSumR (P.g0 g) (P.g1 g) (fun j => a j * b j) ≤ sa g * sb g :=
    le_of_sqR_le (mul_nonneg hsa hsb) hprod
  have hexp : rangeSumR (P.g0 g) (P.g1 g) (fun j => sqR ((ofRat 1 - t) * a j + t * b j)) =
      sqR (ofRat 1 - t) * rangeSumR (P.g0 g) (P.g1 g) (fun j => sqR (a j)) +
      ofRat 2 * t * (ofRat 1 - t) * rangeSumR (P.g0 g) (P.g1 g) (fun j => a j * b j) +
      sqR t * rangeSumR (P.g0 g) (P.g1 g) (fun j => sqR (b j)) := by
    rw [← rangeSumR_mul_left, ← rangeSumR_mul_left, ← rangeSumR_mul_left,
      ← rangeSumR_add, ← rangeSumR_add]
    exact rangeSumR_congr fun j _ _ => by unfold sqR; grind
  rw [hexp]
  have hm1 := mul_le_mul_of_nonneg_left (ha g).2 (sq_nonneg (ofRat 1 - t))
  have hm2 := mul_le_mul_of_nonneg_left hdot_le
    (mul_nonneg (mul_nonneg (le_of_lt ofRat_two_pos) ht0) h1mt)
  have hm3 := mul_le_mul_of_nonneg_left (hb g).2 (sq_nonneg t)
  unfold sqR at hm1 hm3 ⊢; grind

private theorem asym_l1_convex_c {R : Type u} [ArchimedeanField R] {lp ln : Rat}
    (hlam : 0 ≤ lp + ln) {t a b : R} (ht0 : 0 ≤ t) (ht1 : t ≤ ofRat 1) :
    let z := (ofRat 1 - t) * a + t * b
    ofRat lp * posPartR z + ofRat ln * negPartR z ≤
      (ofRat 1 - t) * (ofRat lp * posPartR a + ofRat ln * negPartR a) +
      t * (ofRat lp * posPartR b + ofRat ln * negPartR b) := by
  intro z; rw [asym_l1_decomp, asym_l1_decomp, asym_l1_decomp]
  have hcoeff_nn : (0 : R) ≤ (ofRat lp + ofRat ln) / ofRat 2 := by
    rw [← ofRat_add]; exact div_nonneg (ofRat_nonneg hlam) ofRat_two_pos
  have habs : absR z ≤ (ofRat 1 - t) * absR a + t * absR b := by
    dsimp only [z]; have ht := absR_triangle ((ofRat 1 - t) * a) (t * b)
    rwa [absR_mul, absR_mul, absR_of_nonneg (by grind : (0 : R) ≤ ofRat 1 - t),
      absR_of_nonneg ht0] at ht
  have := mul_le_mul_of_nonneg_left habs hcoeff_nn; dsimp only [z]; grind

private theorem one_sub_t_limit_c {R : Type u} [ArchimedeanField R] {A B : R}
    (hB : 0 ≤ B) (h : ∀ t : R, 0 < t → t < ofRat 1 → (ofRat 1 - t) * A ≤ B) : A ≤ B := by
  by_cases hle : A ≤ B
  · exact hle
  · exfalso
    have hApos : 0 < A := by grind
    have hgapAB : 0 < A - B := by grind
    let t : R := minR (ofRat (1 / 2)) ((A - B) / (ofRat 2 * A))
    have ht_pos : 0 < t := lt_minR ofRat_half_pos (div_pos hgapAB (mul_pos ofRat_two_pos hApos))
    have ht_lt1 : t < ofRat 1 := by
      have := minR_le_left (ofRat (R := R) (1 / 2)) ((A - B) / (ofRat 2 * A))
      have := ofRat_lt (R := R) (by grind : (1 / 2 : Rat) < 1); grind
    have hts := h t ht_pos ht_lt1
    have hmul := mul_le_mul_of_nonneg_right (minR_le_right _ _ : t ≤ (A - B) / (ofRat 2 * A))
      (le_of_lt hApos)
    have hcancel : (A - B) / (ofRat 2 * A) * A = (A - B) / ofRat 2 := by
      have h2ne : ofRat (R := R) 2 ≠ 0 := by have := ofRat_two_pos (R := R); grind
      apply mul_right_cancel h2ne
      rw [div_mul_cancel h2ne, show (A - B) / (ofRat 2 * A) * A * ofRat 2 =
        (A - B) / (ofRat 2 * A) * (ofRat 2 * A) by grind, div_mul_cancel (by grind)]
    rw [hcancel] at hmul
    have hhalf : (A - B) / ofRat 2 < A - B := by rw [div_lt_iff ofRat_two_pos]; grind
    grind

/-- **Sharp Simultaneous Prediction + Primal Distance for ALL `UnifiedProb` over ANY
`[ArchimedeanField R]` (`BWEN` + `ELITIST_L12` + `GROUP_SGL`, `ρMin ≥ 0`, `<= std3`):**
For ANY box- and epigraph-feasible `(βOut, sOut)` with optimality gap `≤ tol` relative to a
minimizer `(βStar, sStar)` over `R^p`, and ANY `0 ≤ ρMin` (`∀ j, ρMin ≤ P.rho j`):
`‖P.resR βOut - P.resR βStar‖₂² + ρMin * ‖βOut - βStar‖₂² ≤ 2 * tol`!
Even when `ρMin = 0` (pure LASSO, Group LASSO, Elitist LASSO without ridge!), this yields the
exact prediction-error sphere `‖X(βOut - β*)‖₂² = ‖r(βOut) - r(β*)‖₂² ≤ 2 * tol`! -/
public theorem UnifiedProb.residual_and_primal_dist_sq_le {R : Type u} [ArchimedeanField R]
    (P : UnifiedProb)
    {βOut βStar : Fin P.p → R} {sOut sStar : Fin P.effNg → R} {ρMin tol : Rat}
    (hOut : P.BoxFeasR βOut) (hsOut : P.NormBoundsR βOut sOut)
    (hStar : P.BoxFeasR βStar) (hsStar : P.NormBoundsR βStar sStar)
    (hρ : ∀ j : Fin P.p, ofRat (R := R) ρMin ≤ ofRat (P.rho j))
    (hgap : P.objR βOut sOut - P.objR βStar sStar ≤ ofRat tol)
    (hmin : ∀ (z : Fin P.p → R) (s : Fin P.effNg → R),
      P.BoxFeasR z → P.NormBoundsR z s → P.objR βStar sStar ≤ P.objR z s) :
    normSqR (fun i => P.resR βOut i - P.resR βStar i) +
      ofRat (R := R) ρMin * normSqR (fun j => βOut j - βStar j) ≤ ofRat (2 * tol) := by
  have hle_opt := hmin βOut sOut hOut hsOut
  have htol_nn : (0 : R) ≤ ofRat tol := by grind
  have h2tol_nn : (0 : R) ≤ ofRat (2 * tol) := by
    rw [ofRat_mul]; exact mul_nonneg (le_of_lt ofRat_two_pos) htol_nn
  apply one_sub_t_limit_c h2tol_nn
  intro t ht0 ht1
  have h1mt : 0 ≤ ofRat 1 - t := by grind
  let z : Fin P.p → R := fun j => (ofRat 1 - t) * βStar j + t * βOut j
  let s : Fin P.effNg → R := fun g => (ofRat 1 - t) * sStar g + t * sOut g
  have hz_feas : P.BoxFeasR z := fun j => by
    constructor
    · have hlo1 := (hStar j).1; have hlo2 := (hOut j).1
      cases hlo : P.lo j with
      | none => trivial
      | some l =>
        rw [hlo] at hlo1 hlo2; exact le_conv_comb_c (le_of_lt ht0) (le_of_lt ht1) hlo1 hlo2
    · have hhi1 := (hStar j).2; have hhi2 := (hOut j).2
      cases hhi : P.hi j with
      | none => trivial
      | some h' =>
        rw [hhi] at hhi1 hhi2; exact conv_comb_le_c (le_of_lt ht0) (le_of_lt ht1) hhi1 hhi2
  have hopt := hmin z s hz_feas (normBoundsR_convex_c P hsStar hsOut (le_of_lt ht0) (le_of_lt ht1))
  -- Exact residual strong convexity:
  have hres_z : ∀ i : Fin P.n, P.resR z i = (ofRat 1 - t) * P.resR βStar i + t * P.resR βOut i := by
    intro i; unfold UnifiedProb.resR UnifiedProb.matVecR; dsimp only [z]
    rw [finSumR_congr (g := fun j => (ofRat 1 - t) * (ofRat (P.X i j) * βStar j) +
        t * (ofRat (P.X i j) * βOut j)) (fun j => by grind),
      finSumR_add, finSumR_mul_left, finSumR_mul_left]; grind
  have hfit : ofRat (1 / 2) * normSqR (P.resR z) =
      (ofRat 1 - t) * (ofRat (1 / 2) * normSqR (P.resR βStar)) +
      t * (ofRat (1 / 2) * normSqR (P.resR βOut)) -
      ofRat (1 / 2) * t * (ofRat 1 - t) * normSqR (fun i => P.resR βOut i - P.resR βStar i) := by
    have hsum : normSqR (P.resR z) =
        (ofRat 1 - t) * normSqR (P.resR βStar) + t * normSqR (P.resR βOut) -
        t * (ofRat 1 - t) * normSqR (fun i => P.resR βOut i - P.resR βStar i) := by
      unfold normSqR
      rw [← finSumR_mul_left, ← finSumR_mul_left, ← finSumR_mul_left, ← finSumR_add, ← finSumR_sub]
      exact finSumR_congr fun i => by
        rw [hres_z i, sqR_convex_comb t (P.resR βStar i) (P.resR βOut i)]
    rw [hsum]; grind
  -- Block penalty `ρMin`-strong convexity:
  have hblk : ∀ g : Fin P.effNg,
      P.blockPenR g z (s g) ≤
        (ofRat 1 - t) * P.blockPenR g βStar (sStar g) +
        t * P.blockPenR g βOut (sOut g) -
        ofRat (ρMin / 2) * t * (ofRat 1 - t) *
          rangeSumR (P.g0 g) (P.g1 g) (fun j => sqR (βOut j - βStar j)) := fun g => by
    have hbase : rangeSumR (P.g0 g) (P.g1 g) (fun j => P.penCoordR j (z j)) ≤
        (ofRat 1 - t) * rangeSumR (P.g0 g) (P.g1 g) (fun j => P.penCoordR j (βStar j)) +
        t * rangeSumR (P.g0 g) (P.g1 g) (fun j => P.penCoordR j (βOut j)) -
        ofRat (ρMin / 2) * t * (ofRat 1 - t) *
          rangeSumR (P.g0 g) (P.g1 g) (fun j => sqR (βOut j - βStar j)) := by
      rw [← rangeSumR_mul_left, ← rangeSumR_mul_left, ← rangeSumR_mul_left,
        ← rangeSumR_add, ← rangeSumR_sub]
      refine rangeSumR_le fun j _ _ => ?_
      unfold UnifiedProb.penCoordR
      have hl1 := asym_l1_convex_c (R := R) (Rat.add_nonneg (P.hlamPos j) (P.hlamNeg j))
        (le_of_lt ht0) (le_of_lt ht1) (a := βStar j) (b := βOut j)
      have hρ_le : ofRat (R := R) (ρMin / 2) ≤ ofRat (P.rho j / 2) := by
        rw [ofRat_div ρMin 2 (by decide), ofRat_div (P.rho j) 2 (by decide),
          div_le_iff ofRat_two_pos,
          div_mul_cancel (by have := ofRat_two_pos (R := R); grind)]
        exact hρ j
      have hmul := mul_le_mul_of_nonneg_right hρ_le
        (mul_nonneg (mul_nonneg (le_of_lt ht0) h1mt) (sq_nonneg (βOut j - βStar j)))
      dsimp only [z] at hl1 ⊢; rw [sqR_convex_comb t (βStar j) (βOut j)]; grind
    unfold UnifiedProb.blockPenR
    cases P.gKind g with
    | bwen => exact hbase
    | elitist =>
      let A := rangeSumR (P.g0 g) (P.g1 g) (fun j => absR (βStar j))
      let B := rangeSumR (P.g0 g) (P.g1 g) (fun j => absR (βOut j))
      let C := rangeSumR (P.g0 g) (P.g1 g) (fun j => absR (z j))
      have hC_nn : 0 ≤ C := rangeSumR_nonneg fun j _ _ => absR_nonneg (z j)
      have hA_nn' : 0 ≤ A := rangeSumR_nonneg fun j _ _ => absR_nonneg (βStar j)
      have hB_nn' : 0 ≤ B := rangeSumR_nonneg fun j _ _ => absR_nonneg (βOut j)
      have hC_le : C ≤ (ofRat 1 - t) * A + t * B := by
        dsimp only [C, A, B]; rw [← rangeSumR_mul_left, ← rangeSumR_mul_left, ← rangeSumR_add]
        refine rangeSumR_le fun j _ _ => ?_; dsimp only [z]
        have htri := absR_triangle ((ofRat 1 - t) * βStar j) (t * βOut j)
        rwa [absR_mul, absR_mul, absR_of_nonneg h1mt, absR_of_nonneg (le_of_lt ht0)] at htri
      have hcomb_nn : 0 ≤ (ofRat 1 - t) * A + t * B := by
        have := mul_nonneg h1mt hA_nn'; have := mul_nonneg (le_of_lt ht0) hB_nn'; grind
      have hC_sq : sqR C ≤ (ofRat 1 - t) * sqR A + t * sqR B := by
        have h1sq := sqR_le_sqR_of_absR_le (a := C) (b := (ofRat 1 - t) * A + t * B)
          (by rw [absR_of_nonneg hC_nn, absR_of_nonneg hcomb_nn]; exact hC_le)
        rw [sqR_convex_comb t A B] at h1sq
        have := mul_nonneg (mul_nonneg (le_of_lt ht0) h1mt) (sq_nonneg (B - A)); grind
      have hw : (0 : R) ≤ ofRat (P.gWeight g / 2) :=
        ofRat_nonneg (rat_div_nonneg (P.hgWeight g) (by decide))
      have hm := mul_le_mul_of_nonneg_left hC_sq hw; dsimp only [C, A, B] at hm; grind
    | groupSgl => dsimp only [s]; grind
  have hblk_tot : finSumR (fun g => P.blockPenR g z (s g)) ≤
      (ofRat 1 - t) * finSumR (fun g => P.blockPenR g βStar (sStar g)) +
      t * finSumR (fun g => P.blockPenR g βOut (sOut g)) -
      ofRat (ρMin / 2) * t * (ofRat 1 - t) * normSqR (fun j => βOut j - βStar j) := by
    unfold normSqR
    rw [← finSumR_rangeSumR_partition P.gPtr P.hgPtr0 P.hgPtrLast P.hgPtrMono
      (fun j => sqR (βOut j - βStar j)),
      ← finSumR_mul_left, ← finSumR_mul_left, ← finSumR_mul_left, ← finSumR_add, ← finSumR_sub]
    exact finSumR_le hblk
  have hcomb : t * (ofRat (1 / 2) * (ofRat 1 - t) *
      (normSqR (fun i => P.resR βOut i - P.resR βStar i) +
        ofRat ρMin * normSqR (fun j => βOut j - βStar j))) ≤ t * ofRat tol := by
    have hmul_gap := mul_le_mul_of_nonneg_left hgap (le_of_lt ht0)
    have hρ2 : ofRat (R := R) (ρMin / 2) = ofRat (1 / 2) * ofRat ρMin := by
      rw [← ofRat_mul, show (1 / 2 : Rat) * ρMin = ρMin / 2 by grind]
    unfold UnifiedProb.objR at hopt hmul_gap; rw [hρ2] at hblk_tot; grind
  have hcancel : ofRat (1 / 2) * (ofRat 1 - t) *
      (normSqR (fun i => P.resR βOut i - P.resR βStar i) +
        ofRat ρMin * normSqR (fun j => βOut j - βStar j)) ≤ ofRat tol := by
    by_cases hle : ofRat (1 / 2) * (ofRat 1 - t) *
        (normSqR (fun i => P.resR βOut i - P.resR βStar i) +
          ofRat ρMin * normSqR (fun j => βOut j - βStar j)) ≤ ofRat tol
    · exact hle
    · exfalso
      have := mul_lt_mul_of_pos_left (by grind :
        ofRat tol < ofRat (1 / 2) * (ofRat 1 - t) *
          (normSqR (fun i => P.resR βOut i - P.resR βStar i) +
            ofRat ρMin * normSqR (fun j => βOut j - βStar j))) ht0
      grind
  have hmul2 := mul_le_mul_of_nonneg_left hcancel (le_of_lt (ofRat_two_pos (R := R)))
  have h2half : ofRat (R := R) 2 * ofRat (1 / 2) = ofRat 1 := by
    rw [← ofRat_mul, show (2 : Rat) * (1 / 2) = 1 by grind]
  rw [ofRat_mul]; grind

/-! ## 2. Curated Arch-Free Headline Re-Exports (`<= std3`) -/

/-- Arch-free dense `BWN1` checker optimality & dual-sphere soundness. -/
public abbrev checker_duality_sound := @bwen_checker_duality_sound

/-- Arch-free dense `BWN1` checker unconditional `UnifiedProb` dual sphere. -/
public abbrev checker_unified_dual_sphere := @bwen_checker_unified_dual_sphere

/-- Arch-free dense `BWN1` checker certified Gap-Safe `screen[p]` soundness
(`ℚ` & `[ArchimedeanField R]`). -/
public abbrev checker_screen_sound := @bwen_checker_screen_sound
public abbrev checker_screen_archimedean := @bwen_checker_screen_archimedean

/-- Arch-free sparse `BWN2` CSC checker optimality & dual-sphere soundness. -/
public abbrev csc_checker_duality_sound := @bwen_csc_checker_duality_sound

/-- Arch-free `hRun`-free arena solver duality & unconditional `UnifiedProb` dual sphere. -/
public abbrev solver_duality_sound_arena := @bwen_vsolv_duality_sound_arena

/-- Arch-free `hRun`-free arena solver certified Gap-Safe `screen[0..p)` soundness
(`ℚ` & `[ArchimedeanField R]`). -/
public abbrev solver_screen_sound_arena := @bwen_vsolv_screen_sound_arena
public abbrev solver_screen_archimedean_arena := @bwen_vsolv_screen_archimedean_arena

/-- Arch-free `hRun`-free arena strongly-convex (`ρMin > 0`) convergence. -/
public abbrev solver_code_convergence_arena := @bwen_vsolv_code_convergence_arena

/-- Arch-free `hRun`-free arena convex (`ρ = 0`, finite box) `O(1/K)` convergence. -/
public abbrev solver_rho0_convergence_arena := @bwen_vsolv_rho0_convergence_arena

/-- Arch-free `hRun`-free arena guaranteed dual-gap certification (`obs.rc = 1#64`). -/
public abbrev solver_dual_gap_termination_arena := @bwen_vsolv_dual_gap_termination_arena

/-- Arch-free `hRun`-free arena Tier-2 disjoint-block convergence & guaranteed dual-gap
certification (`obs.rc = 1#64`) for Group / SGL / Elitist. -/
public abbrev solver_tier2_block_convergence_arena :=
  @bwen_vsolv_tier2_block_convergence_arena
public abbrev solver_tier2_dual_gap_termination_arena :=
  @bwen_vsolv_tier2_dual_gap_termination_arena

/-- Arch-free `hRun`-free arena coercive Elastic Net & Pure LASSO convergence. -/
public abbrev solver_coercive_enet_arena := @bwen_vsolv_coercive_enet_convergence_arena
public abbrev solver_coercive_lasso_arena := @bwen_vsolv_coercive_lasso_convergence_arena

/-- Arch-free `hRun`-free exact `ℓ₀` BnB global MIP completeness (`obs.rc = 1#64`). -/
public abbrev l0_global_opt_complete_arena := @l0_vsolv_global_opt_complete_arena

/-- Arch-free `hRun`-free `ℓ₀`-Card / Path / Best-`M` Rashomon soundness & completeness. -/
public abbrev l0_card_topm_rashomon_arena := @l0_card_topm_rashomon_sound_arena
public abbrev l0_card_global_opt_arena := @l0_card_global_opt_sound_arena
public abbrev l0_card_global_opt_complete_arena :=
  @LeanQbe.T.Examples.NumOpt.l0_card_global_opt_complete_arena
public abbrev l0_card_path_arena := @l0_card_path_sound_arena

/-- Arch-free 1-pass fused AVX2 & EVEX-512 (`v8f64`) single-call and `T`-shard `WireShard`
weak-duality & universal dual-sphere soundness (`0` concurrency axioms). -/
public abbrev dual_shard_single_sound := @bwen_dual_shard_single_sound
public abbrev dual_shard_reduce_sound := @bwen_dual_shard_reduce_sound
public abbrev dual_shard_avx512_single_sound := @bwen_dual_shard_avx512_single_sound
public abbrev dual_shard_avx512_reduce_sound := @bwen_dual_shard_avx512_reduce_sound

/-- Arch-free batched `B_tile = 16` `FIXED0`-skipping `L0C1` proof-tree checker soundness
(AVX2 & EVEX-512 `v8f64`: Best-`M` Rashomon, `M = 1` global optimality, and min-effect). -/
public abbrev l0c1_checker_rashomon_sound := @l0_card_checker_rashomon_sound
public abbrev l0c1_checker_global_opt_sound := @l0_card_checker_global_opt_sound
public abbrev l0c1_checker_min_effect_rashomon_sound :=
  @l0_card_checker_min_effect_rashomon_sound
public abbrev l0c1_checker_avx512_rashomon_sound := @l0_card_checker_avx512_rashomon_sound
public abbrev l0c1_checker_avx512_global_opt_sound := @l0_card_checker_avx512_global_opt_sound
public abbrev l0c1_checker_avx512_min_effect_rashomon_sound :=
  @l0_card_checker_avx512_min_effect_rashomon_sound

/-- Arch-free `CR-1` combinatorial polynomial `2·binomSum(p,K)-1` & root-screened `p_surv` BnB
termination, Pure-BSS (`ρ = 0`) RSC leaf dual-gap closure, and coercive leaf box bounds. -/
public abbrev l0_card_bnb_root_terminates := @Spec.card_bnb_root_terminates_within_bound
public abbrev l0_card_root_screen_terminates := @Spec.l0_card_root_screen_bound_and_terminates
public abbrev l0_rsc_leaf_dual_gap_closes := @Spec.l0_rsc_leaf_ccd_dual_gap_closes
public abbrev l0_coercive_l2_leaf_in_box_R := @Spec.l0_leaf_coercive_l2_in_box_R
public abbrev l0_coercive_rsc_leaf_in_box_R := @Spec.l0_leaf_coercive_rsc_in_box_R

/-- Arch-free `CR-2` `hRun`-free exact `ℓ₀` relaxed completeness (`ρ > 0`, `ρ = 0` finite-box,
`ρ = 0` Pure BSS RSC, and coercive unbounded `[-∞, +∞]^p`). -/
public abbrev l0_global_opt_relaxed_complete_arena :=
  @l0_vsolv_global_opt_relaxed_complete_arena
public abbrev l0_global_opt_rho0_box_complete_arena :=
  @l0_vsolv_global_opt_rho0_box_complete_arena
public abbrev l0_global_opt_rsc_complete_arena :=
  @l0_vsolv_global_opt_rsc_complete_arena
public abbrev l0_global_opt_coercive_unbounded_arena :=
  @l0_vsolv_global_opt_coercive_unbounded_arena

/-- Arch-free `CR-3` `hRun`-free exact `ℓ₀`-Card relaxed completeness (`p ≤ 16,384` polynomial
`2·binomSum(p,K)-1` support-`K` budget & `ρ = 0` Pure BSS RSC). -/
public abbrev l0_card_global_opt_relaxed_arena :=
  @LeanQbe.T.Examples.NumOpt.l0_card_global_opt_relaxed_arena
public abbrev l0_card_global_opt_polyK_arena :=
  @LeanQbe.T.Examples.NumOpt.l0_card_global_opt_polyK_arena
public abbrev l0_card_global_opt_rsc_pure_bss_arena :=
  @LeanQbe.T.Examples.NumOpt.l0_card_global_opt_rsc_pure_bss_arena

/-! ## 3. `#assert_std3` Kernel Axiom Guards -/

#assert_std3 UnifiedProb.universal_dual_sphere
#assert_std3 UnifiedProb.residual_and_primal_dist_sq_le
#assert_std3 checker_duality_sound
#assert_std3 checker_unified_dual_sphere
#assert_std3 checker_screen_sound
#assert_std3 checker_screen_archimedean
#assert_std3 csc_checker_duality_sound
#assert_std3 solver_duality_sound_arena
#assert_std3 solver_screen_sound_arena
#assert_std3 solver_screen_archimedean_arena
#assert_std3 solver_code_convergence_arena
#assert_std3 solver_rho0_convergence_arena
#assert_std3 solver_dual_gap_termination_arena
#assert_std3 solver_tier2_block_convergence_arena
#assert_std3 solver_tier2_dual_gap_termination_arena
#assert_std3 solver_coercive_enet_arena
#assert_std3 solver_coercive_lasso_arena
#assert_std3 l0_global_opt_complete_arena
#assert_std3 l0_card_topm_rashomon_arena
#assert_std3 l0_card_global_opt_arena
#assert_std3 l0_card_global_opt_complete_arena
#assert_std3 l0_card_path_arena
#assert_std3 dual_shard_single_sound
#assert_std3 dual_shard_reduce_sound
#assert_std3 dual_shard_avx512_single_sound
#assert_std3 dual_shard_avx512_reduce_sound
#assert_std3 l0c1_checker_rashomon_sound
#assert_std3 l0c1_checker_global_opt_sound
#assert_std3 l0c1_checker_min_effect_rashomon_sound
#assert_std3 l0c1_checker_avx512_rashomon_sound
#assert_std3 l0c1_checker_avx512_global_opt_sound
#assert_std3 l0c1_checker_avx512_min_effect_rashomon_sound
#assert_std3 l0_card_bnb_root_terminates
#assert_std3 l0_card_root_screen_terminates
#assert_std3 l0_rsc_leaf_dual_gap_closes
#assert_std3 l0_coercive_l2_leaf_in_box_R
#assert_std3 l0_coercive_rsc_leaf_in_box_R
#assert_std3 l0_global_opt_relaxed_complete_arena
#assert_std3 l0_global_opt_rho0_box_complete_arena
#assert_std3 l0_global_opt_rsc_complete_arena
#assert_std3 l0_global_opt_coercive_unbounded_arena
#assert_std3 l0_card_global_opt_relaxed_arena
#assert_std3 l0_card_global_opt_polyK_arena
#assert_std3 l0_card_global_opt_rsc_pure_bss_arena

end LeanQbe.T.Examples.NumOpt.Claims
