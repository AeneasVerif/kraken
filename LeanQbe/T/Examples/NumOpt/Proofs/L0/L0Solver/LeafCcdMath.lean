/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0VerifiedSolverSpecs
public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafMath
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafPrimalBound
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.FlatLemmas
import Init.Grind
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0Solver.LeafCcdMath`: Pure RN-Even CCD & Contraction Math (`<= std3`)

Self-contained pure math & IEEE-754 RN-even rounding lemmas for functions 10 & 11 of
`bwen_l0_verified_solver.h`:
- `bwen_l0_vsolv_refresh_res` (exact non-FMA row residual refresh `≤ l0LeafDeltaR0 R`),
- `bwen_l0_vsolv_leaf_ccd` (non-FMA `x2`/`xr` dot loops, `curv`, `g`, scalar soft-threshold +
  clamp, non-FMA residual update `l0LeafDriftBound R j → l0LeafDriftBound R (j + 1)`, full-cycle
  geometric contraction `l0LeafECyc R`, and `K`-sweep suboptimality induction).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafCcdMath

open LeanQbe.T LeanQbe.T.FC FC.Head LeanQbe.T.Frontend.C0 Float.Model
open LeanQbe.T.Examples.GrindCheckers.Common
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.L0VerifiedSolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafPrimalBound

/-! ## 1. Non-FMA RN-Even Dot Product & Residual Refresh (`<= std3`) -/

private theorem ratPow_one_add_u64_ge_one (k : Nat) : 1 ≤ ratPow (1 + u64) k := by
  have h := ratPow_mono_of_ge_one (by have := u64_pos; grind : 1 ≤ 1 + u64) (Nat.zero_le k)
  rwa [ratPow_zero] at h

private theorem ratPow_one_add_u64_sub_one_ge_u64 {k : Nat} (hk : 1 ≤ k) :
    u64 ≤ ratPow (1 + u64) k - 1 := by
  have h := ratPow_mono_of_ge_one (by have := u64_pos; grind : 1 ≤ 1 + u64) hk
  rw [ratPow_succ, ratPow_zero] at h; grind

private theorem rn_fadd_eq_rhs_of_val_zero {s b r : BitVec 64}
    (hsF : f64IsFinite s = true) (hs0 : f64ValRat s = 0)
    (hbF : f64IsFinite b = true) (hbLt : (f64ValRat b).abs < f64ValRat ivMaxFinP)
    (hrRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d s) (unpackFloat .d b)) r) :
    f64IsFinite r = true ∧ f64ValRat r = f64ValRat b := by
  have ⟨hn, hno⟩ := fadd_nearestOrOverflow hsF hbF
  have hrEq : r = f64Add s b := floatResultRel_eq_pack_of_res_not_nan hrRel hn
  rw [hrEq]
  have hfin : f64IsFinite (f64Add s b) = true :=
    f64IsFinite_of_nearestOrOverflow_lt hno
      (by rw [hs0, show (0 : Rat) + f64ValRat b = f64ValRat b by grind]; exact hbLt)
  have hnear := fadd_isNearestF64 hsF hbF hfin
  have h0 := hnear.2 b hbF
  rw [hs0, show (0 : Rat) + f64ValRat b = f64ValRat b by grind,
    show f64ValRat b - f64ValRat b = 0 by grind, show (0 : Rat).abs = 0 by decide,
    rat_abs_eq] at h0
  split at h0 <;> exact ⟨hfin, by grind⟩

public theorem rn_fmul_nonneg {a b p : BitVec 64}
    (haF : f64IsFinite a = true) (hbF : f64IsFinite b = true)
    (hab : 0 ≤ f64ValRat a * f64ValRat b) (hpF : f64IsFinite p = true)
    (hpRel : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d a) (unpackFloat .d b)) p) :
    0 ≤ f64ValRat p := by
  have ⟨hn, _⟩ := fmul_nearestOrOverflow haF hbF
  have hpEq : p = f64Mul a b := floatResultRel_eq_pack_of_res_not_nan hpRel hn
  rw [hpEq] at hpF ⊢
  have hnear := fmul_isNearestF64 haF hbF hpF
  have h0 := hnear.2 0#64 f64IsFinite_zero
  rw [f64ValRat_zero, show (0 : Rat) - f64ValRat a * f64ValRat b =
    -(f64ValRat a * f64ValRat b) by grind, rat_abs_neg, rat_abs_eq (f64ValRat a * f64ValRat b),
    ite_eq_left hab, rat_abs_eq] at h0
  split at h0 <;> grind

public theorem rn_fadd_nonneg {a b s : BitVec 64}
    (haF : f64IsFinite a = true) (hbF : f64IsFinite b = true)
    (ha : 0 ≤ f64ValRat a) (hb : 0 ≤ f64ValRat b) (hsF : f64IsFinite s = true)
    (hsRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d a) (unpackFloat .d b)) s) :
    0 ≤ f64ValRat s := by
  have ⟨hn, _⟩ := fadd_nearestOrOverflow haF hbF
  have hsEq : s = f64Add a b := floatResultRel_eq_pack_of_res_not_nan hsRel hn
  rw [hsEq] at hsF ⊢
  have hnear := fadd_isNearestF64 haF hbF hsF
  have h0 := hnear.2 0#64 f64IsFinite_zero
  have hab : 0 ≤ f64ValRat a + f64ValRat b := by grind
  rw [f64ValRat_zero, show (0 : Rat) - (f64ValRat a + f64ValRat b) =
    -(f64ValRat a + f64ValRat b) by grind, rat_abs_neg,
    rat_abs_eq (f64ValRat a + f64ValRat b), ite_eq_left hab, rat_abs_eq] at h0
  split at h0 <;> grind

private theorem rangeSum_abs_le {n : Nat} (k : Nat) (f : Fin n → Rat) :
    (rangeSum 0 k f).abs ≤ rangeSum 0 k (fun i => (f i).abs) := by
  unfold rangeSum
  have h1 := finSum_abs_le (fun i : Fin n => if 0 ≤ i.val ∧ i.val < k then f i else 0)
  refine Rat.le_trans h1 (finSum_le fun i => ?_)
  by_cases h : 0 ≤ i.val ∧ i.val < k
  · simp only [h.1, h.2, and_self, ↓reduceIte]; exact Rat.le_refl
  · have h0 : (0 : Rat).abs = 0 := by decide
    rw [ite_eq_right h, ite_eq_right h, h0]; exact Rat.le_refl

/-- Single non-FMA RN-even dot-product step `p = a * b; s' = s + p`.
Preserves finiteness, exact `((1+u)^k - 1) * A_k + k (1+u)^k η` rounding error, and
nonnegativity when all terms are nonnegative! -/
public theorem rn_dot_step {n k : Nat} {x y : RVec n} {M : Rat}
    (hk : k < n) (hnM : n ≤ bwenMaxDim) (_hMnn : 0 ≤ M) (hM650 : M ≤ pow2Z 650)
    (hA1Le : rangeSum 0 (k + 1) (fun i => (x i * y i).abs) ≤ M)
    {s aW bW p s' : BitVec 64}
    (hsF : f64IsFinite s = true) (hs0 : k = 0 → f64ValRat s = 0)
    (hsErr : (f64ValRat s - rangeSum 0 k (fun i => x i * y i)).abs ≤
      (ratPow (1 + u64) k - 1) * rangeSum 0 k (fun i => (x i * y i).abs) +
        (k : Rat) * ratPow (1 + u64) k * eta64)
    (haF : f64IsFinite aW = true) (haV : f64ValRat aW = x ⟨k, hk⟩)
    (hbF : f64IsFinite bW = true) (hbV : f64ValRat bW = y ⟨k, hk⟩)
    (hpRel : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d aW) (unpackFloat .d bW)) p)
    (hsRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d s) (unpackFloat .d p)) s') :
    f64IsFinite p = true ∧ f64IsFinite s' = true ∧
    (f64ValRat s' - rangeSum 0 (k + 1) (fun i => x i * y i)).abs ≤
      (ratPow (1 + u64) (k + 1) - 1) * rangeSum 0 (k + 1) (fun i => (x i * y i).abs) +
        ((k + 1 : Nat) : Rat) * ratPow (1 + u64) (k + 1) * eta64 ∧
    (0 ≤ f64ValRat s → 0 ≤ x ⟨k, hk⟩ * y ⟨k, hk⟩ → 0 ≤ f64ValRat s') := by
  let S0 := rangeSum 0 k (fun i => x i * y i)
  let A0 := rangeSum 0 k (fun i => (x i * y i).abs)
  let S1 := rangeSum 0 (k + 1) (fun i => x i * y i)
  let A1 := rangeSum 0 (k + 1) (fun i => (x i * y i).abs)
  have hSstep : S1 = S0 + x ⟨k, hk⟩ * y ⟨k, hk⟩ := rangeSum_step (Nat.zero_le _) hk _
  have hAstep : A1 = A0 + (x ⟨k, hk⟩ * y ⟨k, hk⟩).abs := rangeSum_step (Nat.zero_le _) hk _
  have hA0nn : 0 ≤ A0 := finSum_nonneg fun i => by split; exact rat_abs_nonneg _; exact Rat.le_refl
  have hA1nn : 0 ≤ A1 := by rw [hAstep]; have := rat_abs_nonneg (x ⟨k, hk⟩ * y ⟨k, hk⟩); grind
  have htermLeM : (x ⟨k, hk⟩ * y ⟨k, hk⟩).abs ≤ M := by grind
  have ⟨hpNN, hpNO⟩ := fmul_nearestOrOverflow haF hbF
  have hpEq : p = f64Mul aW bW := floatResultRel_eq_pack_of_res_not_nan hpRel hpNN
  have hpF : f64IsFinite p = true := by
    rw [hpEq]
    refine f64IsFinite_of_nearestOrOverflow_lt hpNO ?_
    rw [haV, hbV]
    exact pow2Z_le_lt_maxFinP (Rat.le_trans htermLeM hM650) (by omega)
  have hpMix : MixedRnErr u64 eta64 (x ⟨k, hk⟩ * y ⟨k, hk⟩) (f64ValRat p) := by
    rw [hpEq, ← haV, ← hbV]; exact fmul_mixedRnErr haF hbF (hpEq ▸ hpF)
  unfold MixedRnErr at hpMix
  have hkLe : k ≤ 2 ^ 21 := by unfold bwenMaxDim at hnM; omega
  have hpowLe2 : ratPow (1 + u64) k ≤ 2 := ratPow_one_add_u64_le_two hkLe
  have hpowGe1 : 1 ≤ ratPow (1 + u64) k := ratPow_one_add_u64_ge_one k
  have hk20 : (k : Rat) ≤ pow2Z 20 := maxDim_le_pow2Z20 (by omega)
  have hkEta : ((k : Rat) * ratPow (1 + u64) k + 1) * eta64 ≤ pow2Z (-1050) := by
    have h1 : (k : Rat) * ratPow (1 + u64) k ≤ 2 * pow2Z 20 := by
      have := rat_mul_le_mul Rat.natCast_nonneg (by grind : 0 ≤ ratPow (1 + u64) k) hk20 hpowLe2
      grind
    have h2 : (k : Rat) * ratPow (1 + u64) k + 1 ≤ pow2Z 22 := by
      have h21 : 2 * pow2Z 20 = pow2Z 21 := by rw [← pow2Z_add_one]; rfl
      have h1le : (1 : Rat) ≤ pow2Z 21 := pow2Z_zero ▸ pow2Z_le_of_le (by omega)
      have h22 : pow2Z 22 = 2 * pow2Z 21 := by rw [← pow2Z_add_one]; rfl
      grind
    have hnn : 0 ≤ (k : Rat) * ratPow (1 + u64) k + 1 := by
      have := Rat.mul_nonneg (Rat.natCast_nonneg (a := k)) (by grind : 0 ≤ ratPow (1 + u64) k)
      grind
    exact pow2Z_mul_le hnn (Rat.le_of_lt eta64_pos) h2 eta64_le_pow2Z (c := -1050) (by omega)
  by_cases hk0 : k = 0
  · subst hk0
    have hsVal0 : f64ValRat s = 0 := hs0 rfl
    have hpAbsLt : (f64ValRat p).abs < f64ValRat ivMaxFinP := by
      have htri := rat_abs_add_le (f64ValRat p - x ⟨0, hk⟩ * y ⟨0, hk⟩) (x ⟨0, hk⟩ * y ⟨0, hk⟩)
      rw [show f64ValRat p - x ⟨0, hk⟩ * y ⟨0, hk⟩ + x ⟨0, hk⟩ * y ⟨0, hk⟩ = f64ValRat p
        by grind] at htri
      have h1 : (1 + u64) * (x ⟨0, hk⟩ * y ⟨0, hk⟩).abs ≤ pow2Z 651 := by
        have h1u : 1 + u64 ≤ 2 := by have := u64_le_half; grind
        have := rat_mul_le_mul (by have := u64_pos; grind : 0 ≤ 1 + u64) (rat_abs_nonneg _)
          h1u (Rat.le_trans htermLeM hM650)
        have h651 : pow2Z 651 = 2 * pow2Z 650 := by rw [← pow2Z_add_one]; rfl
        grind
      have hpAbsB : (f64ValRat p).abs ≤ (1 + u64) * (x ⟨0, hk⟩ * y ⟨0, hk⟩).abs + eta64 := by
        grind
      exact pow2Z_le_lt_maxFinP
        (Rat.le_trans hpAbsB
          (pow2Z_sum_le h1 eta64_le_pow2Z (k := 651) (c := 652) (by omega) (by omega) (by omega)))
        (by omega)
    have ⟨hs'F, hs'V⟩ := rn_fadd_eq_rhs_of_val_zero hsF hsVal0 hpF hpAbsLt hsRel
    have hS0z : S0 = 0 := by
      dsimp only [S0]; unfold rangeSum
      rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by simp), finSum_zero]
    have hA0z : A0 = 0 := by
      dsimp only [A0]; unfold rangeSum
      rw [finSum_congr (g := fun _ => (0 : Rat)) (fun _ => by simp), finSum_zero]
    refine ⟨hpF, hs'F, ?_, fun _ hxy => ?_⟩
    · change (f64ValRat s' - S1).abs ≤ (ratPow (1 + u64) 1 - 1) * A1 +
        ((1 : Nat) : Rat) * ratPow (1 + u64) 1 * eta64
      rw [hs'V, hSstep, hS0z, hAstep, hA0z, ratPow_succ, ratPow_zero]
      have h1 : ((1 : Nat) : Rat) = 1 := rfl
      have hmul := Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.le_of_lt eta64_pos)
      rw [h1]; grind
    · rw [hs'V]; exact rn_fmul_nonneg haF hbF (by rw [haV, hbV]; exact hxy) hpF hpRel
  · have hkGe1 : 1 ≤ k := by omega
    have huLe : u64 ≤ ratPow (1 + u64) k - 1 := ratPow_one_add_u64_sub_one_ge_u64 hkGe1
    have hmidErr : (f64ValRat s + f64ValRat p - S1).abs ≤
        (ratPow (1 + u64) k - 1) * A1 + ((k : Rat) * ratPow (1 + u64) k + 1) * eta64 := by
      have htri := rat_abs_add_le (f64ValRat s - S0) (f64ValRat p - x ⟨k, hk⟩ * y ⟨k, hk⟩)
      rw [show (f64ValRat s - S0) + (f64ValRat p - x ⟨k, hk⟩ * y ⟨k, hk⟩) =
        f64ValRat s + f64ValRat p - S1 by rw [hSstep]; grind] at htri
      have hmul := Rat.mul_le_mul_of_nonneg_right huLe (rat_abs_nonneg (x ⟨k, hk⟩ * y ⟨k, hk⟩))
      rw [hAstep]; grind
    have hmidAbs : (f64ValRat s + f64ValRat p).abs ≤
        ratPow (1 + u64) k * A1 + ((k : Rat) * ratPow (1 + u64) k + 1) * eta64 := by
      have htri := rat_abs_add_le (f64ValRat s + f64ValRat p - S1) S1
      rw [show f64ValRat s + f64ValRat p - S1 + S1 = f64ValRat s + f64ValRat p by grind] at htri
      have hS1abs : S1.abs ≤ A1 := rangeSum_abs_le (k + 1) (fun i => x i * y i)
      grind
    have ⟨hs'NN, hs'NO⟩ := fadd_nearestOrOverflow hsF hpF
    have hs'Eq : s' = f64Add s p := floatResultRel_eq_pack_of_res_not_nan hsRel hs'NN
    have hs'F : f64IsFinite s' = true := by
      rw [hs'Eq]
      refine f64IsFinite_of_nearestOrOverflow_lt hs'NO ?_
      have h1 : ratPow (1 + u64) k * A1 ≤ pow2Z 651 := by
        have := rat_mul_le_mul (by grind) hA1nn hpowLe2 (Rat.le_trans hA1Le hM650)
        have h651 : pow2Z 651 = 2 * pow2Z 650 := by rw [← pow2Z_add_one]; rfl
        grind
      exact pow2Z_le_lt_maxFinP
        (Rat.le_trans hmidAbs (pow2Z_sum_le h1 hkEta (k := 651) (c := 652)
          (by omega) (by omega) (by omega)))
        (by omega)
    have haddRel : (f64ValRat s' - (f64ValRat s + f64ValRat p)).abs ≤
        u64 * (f64ValRat s + f64ValRat p).abs := by
      rw [hs'Eq]; exact fadd_exact_subnormal_relErr hsF hpF (hs'Eq ▸ hs'F)
    refine ⟨hpF, hs'F, ?_, fun hsNN hxy => ?_⟩
    · change (f64ValRat s' - S1).abs ≤ (ratPow (1 + u64) (k + 1) - 1) * A1 +
        ((k + 1 : Nat) : Rat) * ratPow (1 + u64) (k + 1) * eta64
      have htri := rat_abs_add_le (f64ValRat s' - (f64ValRat s + f64ValRat p))
        (f64ValRat s + f64ValRat p - S1)
      rw [show f64ValRat s' - (f64ValRat s + f64ValRat p) + (f64ValRat s + f64ValRat p - S1) =
        f64ValRat s' - S1 by grind] at htri
      have hm := Rat.mul_le_mul_of_nonneg_left hmidAbs (Rat.le_of_lt u64_pos)
      have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by simp [Rat.natCast_add]
      have h1le : (k : Rat) * ratPow (1 + u64) k + 1 ≤
          ((k : Rat) + 1) * ratPow (1 + u64) k := by grind
      have hetaStep := Rat.mul_le_mul_of_nonneg_right
        (Rat.mul_le_mul_of_nonneg_left h1le (by have := u64_pos; grind : 0 ≤ 1 + u64))
        (Rat.le_of_lt eta64_pos)
      rw [ratPow_succ, hcast]
      grind
    · exact rn_fadd_nonneg hsF hpF hsNN
        (rn_fmul_nonneg haF hbF (by rw [haV, hbV]; exact hxy) hpF hpRel) hs'F hsRel

/-- Finalize non-FMA RN-even dot product at `k = n` into `2 n u64 |x|·|y| + 2 n η`. -/
public theorem rn_dot_finish {n : Nat} {x y : RVec n} {s : BitVec 64} (hnM : n ≤ bwenMaxDim)
    (hErr : (f64ValRat s - rangeSum 0 n (fun i => x i * y i)).abs ≤
      (ratPow (1 + u64) n - 1) * rangeSum 0 n (fun i => (x i * y i).abs) +
        (n : Rat) * ratPow (1 + u64) n * eta64) :
    (f64ValRat s - dot x y).abs ≤
      2 * (n : Rat) * u64 * finSum (fun i => (x i * y i).abs) + 2 * (n : Rat) * eta64 := by
  have hfullS : rangeSum 0 n (fun i => x i * y i) = dot x y := by
    unfold rangeSum dot; exact finSum_congr fun i => by simp [i.isLt]
  have hfullA : rangeSum 0 n (fun i => (x i * y i).abs) = finSum (fun i => (x i * y i).abs) := by
    unfold rangeSum; exact finSum_congr fun i => by simp [i.isLt]
  rw [hfullS, hfullA] at hErr
  have hn21 : n ≤ 2 ^ 21 := by unfold bwenMaxDim at hnM; omega
  have h1 := ratPow_one_add_u64_sub_one_le hn21
  have h2 := ratPow_one_add_u64_le_two hn21
  have hAnn : 0 ≤ finSum (fun i => (x i * y i).abs) := finSum_nonneg fun i => rat_abs_nonneg _
  have hm1 := Rat.mul_le_mul_of_nonneg_right h1 hAnn
  have hm2 := Rat.mul_le_mul_of_nonneg_right
    (Rat.mul_le_mul_of_nonneg_left h2 (Rat.natCast_nonneg (a := n))) (Rat.le_of_lt eta64_pos)
  grind

/-- Single non-FMA RN-even residual refresh step `s' = s - X[i,j] * β[j]` (when `β[j] ≠ 0`). -/
public theorem rn_refresh_step {p j : Nat} {yi Mr : Rat} {xRow β : RVec p}
    (hj : j < p) (hpM : p ≤ l0VsolvMaxP) (_hMrNN : 0 ≤ Mr) (hMr421 : Mr ≤ pow2Z 421)
    (hA1Le : yi.abs + rangeSum 0 (j + 1) (fun k => (xRow k * β k).abs) ≤ Mr)
    {s xW bW prod s' : BitVec 64}
    (hsF : f64IsFinite s = true)
    (hsErr : (f64ValRat s - (yi - rangeSum 0 j (fun k => xRow k * β k))).abs ≤
      (ratPow (1 + u64) (j + 1) - 1) * (yi.abs + rangeSum 0 j (fun k => (xRow k * β k).abs)) +
        (j : Rat) * ratPow (1 + u64) j * eta64)
    (hxF : f64IsFinite xW = true) (hxV : f64ValRat xW = xRow ⟨j, hj⟩)
    (hbF : f64IsFinite bW = true) (hbV : f64ValRat bW = β ⟨j, hj⟩)
    (hpRel : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d xW) (unpackFloat .d bW)) prod)
    (hsRel : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d s) (unpackFloat .d prod)) s') :
    f64IsFinite prod = true ∧ f64IsFinite s' = true ∧
    (f64ValRat s' - (yi - rangeSum 0 (j + 1) (fun k => xRow k * β k))).abs ≤
      (ratPow (1 + u64) (j + 2) - 1) *
        (yi.abs + rangeSum 0 (j + 1) (fun k => (xRow k * β k).abs)) +
        ((j + 1 : Nat) : Rat) * ratPow (1 + u64) (j + 1) * eta64 := by
  let S0 := rangeSum 0 j (fun k => xRow k * β k)
  let A0 := yi.abs + rangeSum 0 j (fun k => (xRow k * β k).abs)
  let S1 := rangeSum 0 (j + 1) (fun k => xRow k * β k)
  let A1 := yi.abs + rangeSum 0 (j + 1) (fun k => (xRow k * β k).abs)
  have hSstep : S1 = S0 + xRow ⟨j, hj⟩ * β ⟨j, hj⟩ := rangeSum_step (Nat.zero_le _) hj _
  have hAstep : A1 = A0 + (xRow ⟨j, hj⟩ * β ⟨j, hj⟩).abs := by
    dsimp only [A1, A0]; rw [rangeSum_step (Nat.zero_le _) hj]; grind
  have hA0nn : 0 ≤ A0 := by
    dsimp only [A0]; unfold rangeSum
    have := rat_abs_nonneg yi
    have := finSum_nonneg (fun k : Fin p => show 0 ≤ (if 0 ≤ k.val ∧ k.val < j then
      (xRow k * β k).abs else 0) by split; exact rat_abs_nonneg _; exact Rat.le_refl)
    grind
  have hA1nn : 0 ≤ A1 := by rw [hAstep]; have := rat_abs_nonneg (xRow ⟨j, hj⟩ * β ⟨j, hj⟩); grind
  have htermLe : (xRow ⟨j, hj⟩ * β ⟨j, hj⟩).abs ≤ Mr := by grind
  have ⟨hpNN, hpNO⟩ := fmul_nearestOrOverflow hxF hbF
  have hpEq : prod = f64Mul xW bW := floatResultRel_eq_pack_of_res_not_nan hpRel hpNN
  have hpF : f64IsFinite prod = true := by
    rw [hpEq]
    refine f64IsFinite_of_nearestOrOverflow_lt hpNO ?_
    rw [hxV, hbV]; exact pow2Z_le_lt_maxFinP (Rat.le_trans htermLe hMr421) (by omega)
  have hpMix : MixedRnErr u64 eta64 (xRow ⟨j, hj⟩ * β ⟨j, hj⟩) (f64ValRat prod) := by
    rw [hpEq, ← hxV, ← hbV]; exact fmul_mixedRnErr hxF hbF (hpEq ▸ hpF)
  unfold MixedRnErr at hpMix
  have hj1Le : j + 1 ≤ 2 ^ 21 := by unfold l0VsolvMaxP at hpM; omega
  have hpow1Le2 : ratPow (1 + u64) (j + 1) ≤ 2 := ratPow_one_add_u64_le_two hj1Le
  have hpowLe2 : ratPow (1 + u64) j ≤ 2 := ratPow_one_add_u64_le_two (by omega)
  have hpowGe1 : 1 ≤ ratPow (1 + u64) j := ratPow_one_add_u64_ge_one j
  have huLe : u64 ≤ ratPow (1 + u64) (j + 1) - 1 :=
    ratPow_one_add_u64_sub_one_ge_u64 (by omega)
  have hmidErr : (f64ValRat s - f64ValRat prod - (yi - S1)).abs ≤
      (ratPow (1 + u64) (j + 1) - 1) * A1 + ((j : Rat) * ratPow (1 + u64) j + 1) * eta64 := by
    have htri := rat_abs_add_le (f64ValRat s - (yi - S0))
      (-(f64ValRat prod - xRow ⟨j, hj⟩ * β ⟨j, hj⟩))
    rw [rat_abs_neg, show f64ValRat s - (yi - S0) + -(f64ValRat prod - xRow ⟨j, hj⟩ * β ⟨j, hj⟩) =
      f64ValRat s - f64ValRat prod - (yi - S1) by rw [hSstep]; grind] at htri
    have hmul := Rat.mul_le_mul_of_nonneg_right huLe (rat_abs_nonneg (xRow ⟨j, hj⟩ * β ⟨j, hj⟩))
    rw [hAstep]; grind
  have hmidAbs : (f64ValRat s - f64ValRat prod).abs ≤
      ratPow (1 + u64) (j + 1) * A1 + ((j : Rat) * ratPow (1 + u64) j + 1) * eta64 := by
    have htri := rat_abs_add_le (f64ValRat s - f64ValRat prod - (yi - S1)) (yi - S1)
    rw [show f64ValRat s - f64ValRat prod - (yi - S1) + (yi - S1) =
      f64ValRat s - f64ValRat prod by grind] at htri
    have hExAbs : (yi - S1).abs ≤ A1 := by
      have ht2 := rat_abs_add_le yi (-S1)
      rw [rat_abs_neg, show yi + -S1 = yi - S1 by grind] at ht2
      have hS1a := rangeSum_abs_le (j + 1) (fun k => xRow k * β k)
      dsimp only [S1, A1] at ht2 hS1a ⊢; grind
    grind
  have hj12 : (j : Rat) ≤ pow2Z 12 := maxP_le_pow2Z12 (by omega)
  have hjEta : ((j : Rat) * ratPow (1 + u64) j + 1) * eta64 ≤ pow2Z (-1060) := by
    have h1 : (j : Rat) * ratPow (1 + u64) j ≤ 2 * pow2Z 12 := by
      have := rat_mul_le_mul Rat.natCast_nonneg (by grind) hj12 hpowLe2; grind
    have h2 : (j : Rat) * ratPow (1 + u64) j + 1 ≤ pow2Z 14 := by
      have h13 : 2 * pow2Z 12 = pow2Z 13 := by rw [← pow2Z_add_one]; rfl
      have h1le : (1 : Rat) ≤ pow2Z 13 := pow2Z_zero ▸ pow2Z_le_of_le (by omega)
      have h14 : pow2Z 14 = 2 * pow2Z 13 := by rw [← pow2Z_add_one]; rfl
      grind
    have hnn : 0 ≤ (j : Rat) * ratPow (1 + u64) j + 1 := by
      have := Rat.mul_nonneg (Rat.natCast_nonneg (a := j)) (by grind : 0 ≤ ratPow (1 + u64) j)
      grind
    exact pow2Z_mul_le hnn (Rat.le_of_lt eta64_pos) h2 eta64_le_pow2Z (c := -1060) (by omega)
  have ⟨hs'NN, hs'NO⟩ := fsub_nearestOrOverflow hsF hpF
  have hs'Eq : s' = f64Sub s prod := floatResultRel_eq_pack_of_res_not_nan hsRel hs'NN
  have hs'F : f64IsFinite s' = true := by
    rw [hs'Eq]
    refine f64IsFinite_of_nearestOrOverflow_lt hs'NO ?_
    have h1 : ratPow (1 + u64) (j + 1) * A1 ≤ pow2Z 422 := by
      have := rat_mul_le_mul (by have := ratPow_one_add_u64_ge_one (j + 1); grind) hA1nn
        hpow1Le2 (Rat.le_trans hA1Le hMr421)
      have h422 : pow2Z 422 = 2 * pow2Z 421 := by rw [← pow2Z_add_one]; rfl
      grind
    exact pow2Z_le_lt_maxFinP
      (Rat.le_trans hmidAbs (pow2Z_sum_le h1 hjEta (k := 422) (c := 423)
        (by omega) (by omega) (by omega)))
      (by omega)
  have hsubRel : (f64ValRat s' - (f64ValRat s - f64ValRat prod)).abs ≤
      u64 * (f64ValRat s - f64ValRat prod).abs := by
    rw [hs'Eq]; exact fsub_exact_subnormal_relErr hsF hpF (hs'Eq ▸ hs'F)
  refine ⟨hpF, hs'F, ?_⟩
  change (f64ValRat s' - (yi - S1)).abs ≤ (ratPow (1 + u64) (j + 2) - 1) * A1 +
    ((j + 1 : Nat) : Rat) * ratPow (1 + u64) (j + 1) * eta64
  have htri := rat_abs_add_le (f64ValRat s' - (f64ValRat s - f64ValRat prod))
    (f64ValRat s - f64ValRat prod - (yi - S1))
  rw [show f64ValRat s' - (f64ValRat s - f64ValRat prod) +
    (f64ValRat s - f64ValRat prod - (yi - S1)) = f64ValRat s' - (yi - S1) by grind] at htri
  have hm := Rat.mul_le_mul_of_nonneg_left hmidAbs (Rat.le_of_lt u64_pos)
  have hcast : ((j + 1 : Nat) : Rat) = (j : Rat) + 1 := by simp [Rat.natCast_add]
  have h1le : (j : Rat) * ratPow (1 + u64) j + 1 ≤ ((j : Rat) + 1) * ratPow (1 + u64) j := by
    grind
  have hetaStep := Rat.mul_le_mul_of_nonneg_right
    (Rat.mul_le_mul_of_nonneg_left h1le (by have := u64_pos; grind : 0 ≤ 1 + u64))
    (Rat.le_of_lt eta64_pos)
  have hrp1 : ratPow (1 + u64) (j + 2) = (1 + u64) * ratPow (1 + u64) (j + 1) := by
    rw [show j + 2 = (j + 1) + 1 by omega, ratPow_succ]
  have hrp2 : ratPow (1 + u64) (j + 1) = (1 + u64) * ratPow (1 + u64) j := ratPow_succ _ _
  have hmulA : (ratPow (1 + u64) (j + 1) - 1) * A1 + u64 * (ratPow (1 + u64) (j + 1) * A1) =
      (ratPow (1 + u64) (j + 2) - 1) * A1 := by rw [hrp1]; grind
  have hmulE : ((j : Rat) * ratPow (1 + u64) j + 1) * eta64 +
      u64 * (((j : Rat) * ratPow (1 + u64) j + 1) * eta64) ≤
      ((j + 1 : Nat) : Rat) * ratPow (1 + u64) (j + 1) * eta64 := by
    rw [hrp2, hcast]; grind
  grind

/-- Skip step of residual refresh when `β[j] = 0`. -/
public theorem rn_refresh_skip {p j : Nat} {yi : Rat} {xRow β : RVec p}
    (hj : j < p) (hβ0 : β ⟨j, hj⟩ = 0) {s : BitVec 64}
    (hsErr : (f64ValRat s - (yi - rangeSum 0 j (fun k => xRow k * β k))).abs ≤
      (ratPow (1 + u64) (j + 1) - 1) * (yi.abs + rangeSum 0 j (fun k => (xRow k * β k).abs)) +
        (j : Rat) * ratPow (1 + u64) j * eta64) :
    (f64ValRat s - (yi - rangeSum 0 (j + 1) (fun k => xRow k * β k))).abs ≤
      (ratPow (1 + u64) (j + 2) - 1) *
        (yi.abs + rangeSum 0 (j + 1) (fun k => (xRow k * β k).abs)) +
        ((j + 1 : Nat) : Rat) * ratPow (1 + u64) (j + 1) * eta64 := by
  have hSstep : rangeSum 0 (j + 1) (fun k => xRow k * β k) =
      rangeSum 0 j (fun k => xRow k * β k) := by
    rw [rangeSum_step (Nat.zero_le _) hj, hβ0]; grind
  have hAstep : rangeSum 0 (j + 1) (fun k => (xRow k * β k).abs) =
      rangeSum 0 j (fun k => (xRow k * β k).abs) := by
    rw [rangeSum_step (Nat.zero_le _) hj, hβ0]
    have : (xRow ⟨j, hj⟩ * 0).abs = 0 := by
      rw [show xRow ⟨j, hj⟩ * 0 = 0 by grind]; decide
    grind
  rw [hSstep, hAstep]
  have hAnn : 0 ≤ yi.abs + rangeSum 0 j (fun k => (xRow k * β k).abs) := by
    unfold rangeSum
    have := rat_abs_nonneg yi
    have := finSum_nonneg (fun k : Fin p => show 0 ≤ (if 0 ≤ k.val ∧ k.val < j then
      (xRow k * β k).abs else 0) by split; exact rat_abs_nonneg _; exact Rat.le_refl)
    grind
  have hp1 := ratPow_mono_of_ge_one (by have := u64_pos; grind : 1 ≤ 1 + u64)
    (show j + 1 ≤ j + 2 by omega)
  have hp2 := ratPow_mono_of_ge_one (by have := u64_pos; grind : 1 ≤ 1 + u64)
    (show j ≤ j + 1 by omega)
  have hm1 := Rat.mul_le_mul_of_nonneg_right (by grind : ratPow (1 + u64) (j + 1) - 1 ≤
    ratPow (1 + u64) (j + 2) - 1) hAnn
  have hm2 := Rat.mul_le_mul_of_nonneg_right
    (rat_mul_le_mul Rat.natCast_nonneg (by have := ratPow_one_add_u64_ge_one j; grind)
      (Rat.natCast_le_natCast.mpr (Nat.le_succ j)) hp2)
    (Rat.le_of_lt eta64_pos)
  grind

/-- Finalize row residual refresh at `j = p` into `l0LeafDeltaR0 R`. -/
public theorem rn_refresh_finish {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (hpM : p ≤ l0VsolvMaxP) {β : RVec p} (hβBox : B.BoxFeas β) (i : Fin n) {s : BitVec 64}
    (hsErr : (f64ValRat s - (B.y i - rangeSum 0 p (fun k => B.X i k * β k))).abs ≤
      (ratPow (1 + u64) (p + 1) - 1) *
        ((B.y i).abs + rangeSum 0 p (fun k => (B.X i k * β k).abs)) +
        (p : Rat) * ratPow (1 + u64) p * eta64) :
    (f64ValRat s - B.res β i).abs ≤ l0LeafDeltaR0 R := by
  have hfullS : rangeSum 0 p (fun k => B.X i k * β k) = B.matVec β i := by
    unfold rangeSum BwenProblem.matVec; exact finSum_congr fun k => by simp [k.isLt]
  have hfullA : rangeSum 0 p (fun k => (B.X i k * β k).abs) =
      finSum (fun k => (B.X i k * β k).abs) := by
    unfold rangeSum; exact finSum_congr fun k => by simp [k.isLt]
  rw [hfullS, hfullA] at hsErr
  have hALeMr : (B.y i).abs + finSum (fun k => (B.X i k * β k).abs) ≤ R.M_r := by
    have hsum : finSum (fun k : Fin p => (B.X i k * β k).abs) ≤ (p : Rat) * R.M_X * R.M_β := by
      have hc : (p : Rat) * R.M_X * R.M_β = (p : Rat) * (R.M_X * R.M_β) := by grind
      rw [hc, ← finSum_const (n := p)]
      refine finSum_le fun k => ?_
      rw [rat_abs_mul]
      exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i k)
        (R.boxFeas_abs_le hβBox k)
    unfold BwenBoxRegime.M_r; have := R.hy i; grind
  have hp1 := R.hDims.2.2.1
  have hp21 : p + 1 ≤ 2 ^ 21 := by unfold l0VsolvMaxP at hpM; omega
  have hpowSub := ratPow_one_add_u64_sub_one_le hp21
  have hpowLe2 := ratPow_one_add_u64_le_two (show p ≤ 2 ^ 21 by omega)
  have h2p1 : 2 * ((p + 1 : Nat) : Rat) * u64 ≤ 4 * (p : Rat) * u64 := by
    have h1 : ((p + 1 : Nat) : Rat) ≤ 2 * (p : Rat) := by
      have : p + 1 ≤ 2 * p := by omega
      have hcast := Rat.natCast_le_natCast.mpr this
      rw [Rat.natCast_mul] at hcast; exact hcast
    have := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt u64_pos); grind
  have hpowGe1 := ratPow_one_add_u64_ge_one (p + 1)
  have hAnn : 0 ≤ (B.y i).abs + finSum (fun k => (B.X i k * β k).abs) := by
    have := rat_abs_nonneg (B.y i)
    have := finSum_nonneg (fun k : Fin p => rat_abs_nonneg (B.X i k * β k)); grind
  have hm1 := rat_mul_le_mul (by grind : 0 ≤ ratPow (1 + u64) (p + 1) - 1) hAnn
    (Rat.le_trans hpowSub h2p1) hALeMr
  have hm2 := Rat.mul_le_mul_of_nonneg_right
    (Rat.mul_le_mul_of_nonneg_left hpowLe2 (Rat.natCast_nonneg (a := p))) (Rat.le_of_lt eta64_pos)
  have hpEtaNN := Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) (Rat.le_of_lt eta64_pos)
  unfold l0LeafDeltaR0 BwenProblem.res vecSub
  grind

/-! ## 2. `l0LeafDriftBound` Monotonicity & Uniform Upper Bound (`<= std3`) -/

public theorem l0LeafDriftBound_zero {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B) :
    l0LeafDriftBound R 0 = l0LeafDeltaR0 R := by
  unfold l0LeafDriftBound; rw [ratPow_zero]; simp; grind

public theorem l0LeafDriftBound_mono {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {j1 j2 : Nat} (hle : j1 ≤ j2) :
    l0LeafDriftBound R j1 ≤ l0LeafDriftBound R j2 := by
  unfold l0LeafDriftBound
  have hδ0NN : 0 ≤ l0LeafDeltaR0 R := by
    unfold l0LeafDeltaR0
    have h1 := Rat.mul_nonneg (Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := p); grind :
      0 ≤ 4 * (p : Rat)) (Rat.le_of_lt u64_pos)) R.M_r_nonneg
    have h2 := Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := p); grind : 0 ≤ 4 * (p : Rat))
      (Rat.le_of_lt eta64_pos)
    grind
  have hstepNN : 0 ≤ 8 * u64 * R.M_r + 2 * eta64 := by
    have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 8 * u64) R.M_r_nonneg
    have := eta64_pos; grind
  have hpow := ratPow_mono_of_ge_one (by have := u64_pos; grind : 1 ≤ 1 + u64) hle
  have hge1 := ratPow_one_add_u64_ge_one j1
  have hlin := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hle) hstepNN
  have htermNN : 0 ≤ l0LeafDeltaR0 R + (j1 : Rat) * (8 * u64 * R.M_r + 2 * eta64) := by
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := j1)) hstepNN; grind
  exact rat_mul_le_mul (by grind) htermNN hpow (by grind)

public theorem l0LeafDriftBound_le_max {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (hpM : p ≤ l0VsolvMaxP) {j : Nat} (hj : j ≤ p) :
    l0LeafDriftBound R j ≤ l0LeafDeltaRMax R := by
  have hmono := l0LeafDriftBound_mono R hj
  refine Rat.le_trans hmono ?_
  unfold l0LeafDriftBound l0LeafDeltaR0 l0LeafDeltaRMax
  have hpow2 : ratPow (1 + u64) p ≤ 2 :=
    ratPow_one_add_u64_le_two (by unfold l0VsolvMaxP at hpM; omega)
  have htermNN : 0 ≤ 4 * (p : Rat) * u64 * R.M_r + 4 * (p : Rat) * eta64 +
      (p : Rat) * (8 * u64 * R.M_r + 2 * eta64) := by
    have h1 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) (Rat.le_of_lt u64_pos))
      R.M_r_nonneg
    have h2 := Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) (Rat.le_of_lt eta64_pos)
    grind
  have hm := Rat.mul_le_mul_of_nonneg_right hpow2 htermNN
  grind

public theorem regime_res_abs_le_Mr {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    {β : RVec p} (hβ : B.BoxFeas β) (i : Fin n) :
    (B.y i).abs + finSum (fun j : Fin p => (B.X i j * β j).abs) ≤ R.M_r ∧
    (B.res β i).abs ≤ R.M_r := by
  have hsum : finSum (fun j : Fin p => (B.X i j * β j).abs) ≤ (p : Rat) * R.M_X * R.M_β := by
    have hc : (p : Rat) * R.M_X * R.M_β = (p : Rat) * (R.M_X * R.M_β) := by grind
    rw [hc, ← finSum_const (n := p)]
    refine finSum_le fun j => ?_
    rw [rat_abs_mul]
    exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i j) (R.boxFeas_abs_le hβ j)
  have h1 : (B.y i).abs + finSum (fun j : Fin p => (B.X i j * β j).abs) ≤ R.M_r := by
    unfold BwenBoxRegime.M_r; have := R.hy i; grind
  refine ⟨h1, ?_⟩
  unfold BwenProblem.res vecSub BwenProblem.matVec
  have htri := rat_abs_add_le (B.y i) (-(finSum fun j => B.X i j * β j))
  rw [rat_abs_neg, show B.y i + -(finSum fun j => B.X i j * β j) =
    B.y i - finSum (fun j => B.X i j * β j) by grind] at htri
  have hl1 := finSum_abs_le (fun j : Fin p => B.X i j * β j)
  grind

/-! ## 3. Single-Coordinate Leaf CCD Step Discharge (`<= std3`) -/

private theorem ratSoftAsym_lipschitz {lp ln x y : Rat} (hlam : 0 ≤ lp + ln) :
    (ratSoftAsym lp ln x - ratSoftAsym lp ln y).abs ≤ (x - y).abs := by
  unfold ratSoftAsym
  by_cases hx1 : lp < x <;> by_cases hx2 : x < -ln <;>
    by_cases hy1 : lp < y <;> by_cases hy2 : y < -ln <;>
    simp only [hx1, hx2, hy1, hy2, ↓reduceIte, rat_abs_eq] <;>
    (split <;> try split) <;> grind

private theorem ratSoftAsym_abs_le {lp ln x : Rat} (hlp : 0 ≤ lp) (hln : 0 ≤ ln) :
    (ratSoftAsym lp ln x).abs ≤ x.abs := by
  unfold ratSoftAsym
  by_cases h1 : lp < x
  · simp only [h1, ↓reduceIte, rat_abs_eq]; split <;> split <;> grind
  · by_cases h2 : x < -ln
    · simp only [h1, h2, ↓reduceIte, rat_abs_eq]; split <;> split <;> grind
    · simp only [h1, h2, ↓reduceIte, rat_abs_eq]; split <;> split <;> grind

/-- Scalar proximal rounding error bound for leaf CCD (`xunc` from soft-threshold + div, then
clamped to `[lo, hi]`). -/
public theorem leaf_scalar_prox_err
    {gW curvW lpW lnW loW hiW xuncW bnewW : BitVec 64} {gEx dEx δc δa : Rat}
    (hgF : f64IsFinite gW = true) (hcurvF : f64IsFinite curvW = true)
    (hlpF : f64IsFinite lpW = true) (hlnF : f64IsFinite lnW = true)
    (_hloF : f64IsFinite loW = true) (_hhiF : f64IsFinite hiW = true)
    (hlpNN : 0 ≤ f64ValRat lpW) (hlnNN : 0 ≤ f64ValRat lnW)
    (hbox : f64ValRat loW ≤ f64ValRat hiW)
    (hcurvPos : 0 < f64ValRat curvW) (hdPos : 0 < dEx)
    (hδc : (f64ValRat gW - gEx).abs ≤ δc) (hδa : (f64ValRat curvW - dEx).abs ≤ δa)
    (hxuncF : f64IsFinite xuncW = true)
    (hxuncSpec :
      (f64ValRat lpW < f64ValRat gW →
        f64IsFinite (f64Sub gW lpW) = true ∧ xuncW = f64Div (f64Sub gW lpW) curvW) ∧
      (¬(f64ValRat lpW < f64ValRat gW) → f64ValRat gW < -f64ValRat lnW →
        f64IsFinite (f64Add gW lnW) = true ∧ xuncW = f64Div (f64Add gW lnW) curvW) ∧
      (¬(f64ValRat lpW < f64ValRat gW) → ¬(f64ValRat gW < -f64ValRat lnW) →
        f64ValRat xuncW = 0))
    (hbnewEq : f64ValRat bnewW = ratClamp (f64ValRat loW) (f64ValRat hiW) (f64ValRat xuncW)) :
    let sC := ratSoftAsym (f64ValRat lpW) (f64ValRat lnW) (f64ValRat gW)
    let sEx := ratSoftAsym (f64ValRat lpW) (f64ValRat lnW) gEx
    (f64ValRat loW ≤ f64ValRat bnewW ∧ f64ValRat bnewW ≤ f64ValRat hiW) ∧
    (f64ValRat bnewW - ratClamp (f64ValRat loW) (f64ValRat hiW) (sEx / dEx)).abs ≤
      ((2 + u64) * u64 * sC.abs + δc) / f64ValRat curvW +
        sEx.abs * δa / (f64ValRat curvW * dEx) + eta64 := by
  intro sC sEx
  refine ⟨hbnewEq ▸ ratClamp_mem hbox, ?_⟩
  rw [hbnewEq]
  have hcl := ratClamp_nonexpansive (x := f64ValRat xuncW) (y := sEx / dEx) hbox
  have haAbs : (f64ValRat curvW).abs = f64ValRat curvW := by
    rw [rat_abs_eq]; simp [Rat.le_of_lt hcurvPos]
  have hxDiv : (f64ValRat xuncW - sC / f64ValRat curvW).abs ≤
      (2 + u64) * u64 * sC.abs / f64ValRat curvW + eta64 := by
    by_cases h1 : f64ValRat lpW < f64ValRat gW
    · have ⟨hnumF, hqEq⟩ := hxuncSpec.1 h1
      have hsCEq : sC = f64ValRat gW - f64ValRat lpW := by unfold sC ratSoftAsym; simp [h1]
      have hnumErr := fsub_exact_subnormal_relErr hgF hlpF hnumF
      rw [← hsCEq] at hnumErr
      have hdivMix := fdiv_mixedRnErr hnumF hcurvF (by grind) (hqEq ▸ hxuncF)
      unfold MixedRnErr at hdivMix
      rw [← hqEq] at hdivMix
      have hnumAbs : (f64ValRat (f64Sub gW lpW)).abs ≤ (1 + u64) * sC.abs := by
        have ht := rat_abs_add_le (f64ValRat (f64Sub gW lpW) - sC) sC
        rw [show f64ValRat (f64Sub gW lpW) - sC + sC = f64ValRat (f64Sub gW lpW) by grind] at ht
        grind
      have hdivAbs : (f64ValRat (f64Sub gW lpW) / f64ValRat curvW).abs =
          (f64ValRat (f64Sub gW lpW)).abs / f64ValRat curvW := by
        have hm := rat_abs_mul (f64ValRat (f64Sub gW lpW) / f64ValRat curvW) (f64ValRat curvW)
        rw [haAbs, show f64ValRat (f64Sub gW lpW) / f64ValRat curvW * f64ValRat curvW =
          f64ValRat (f64Sub gW lpW) by grind] at hm
        have : f64ValRat curvW ≠ 0 := by grind
        grind
      have hdiffAbs : (f64ValRat (f64Sub gW lpW) / f64ValRat curvW - sC / f64ValRat curvW).abs =
          (f64ValRat (f64Sub gW lpW) - sC).abs / f64ValRat curvW := by
        rw [show f64ValRat (f64Sub gW lpW) / f64ValRat curvW - sC / f64ValRat curvW =
          (f64ValRat (f64Sub gW lpW) - sC) / f64ValRat curvW by grind]
        have hm := rat_abs_mul ((f64ValRat (f64Sub gW lpW) - sC) / f64ValRat curvW)
          (f64ValRat curvW)
        rw [haAbs, show (f64ValRat (f64Sub gW lpW) - sC) / f64ValRat curvW * f64ValRat curvW =
          f64ValRat (f64Sub gW lpW) - sC by grind] at hm
        have : f64ValRat curvW ≠ 0 := by grind
        grind
      have hd1 := Rat.mul_le_mul_of_nonneg_left
        (rat_div_le_div_of_nonneg_right hnumAbs hcurvPos) (Rat.le_of_lt u64_pos)
      have hd2 := rat_div_le_div_of_nonneg_right hnumErr hcurvPos
      have htri := rat_abs_add_le (f64ValRat xuncW - f64ValRat (f64Sub gW lpW) / f64ValRat curvW)
        (f64ValRat (f64Sub gW lpW) / f64ValRat curvW - sC / f64ValRat curvW)
      rw [show f64ValRat xuncW - f64ValRat (f64Sub gW lpW) / f64ValRat curvW +
        (f64ValRat (f64Sub gW lpW) / f64ValRat curvW - sC / f64ValRat curvW) =
        f64ValRat xuncW - sC / f64ValRat curvW by grind] at htri
      rw [hdivAbs] at hdivMix; rw [hdiffAbs] at htri
      have : f64ValRat curvW ≠ 0 := by grind
      grind
    · by_cases h2 : f64ValRat gW < -f64ValRat lnW
      · have ⟨hnumF, hqEq⟩ := hxuncSpec.2.1 h1 h2
        have hsCEq : sC = f64ValRat gW + f64ValRat lnW := by unfold sC ratSoftAsym; simp [h1, h2]
        have hnumErr := fadd_exact_subnormal_relErr hgF hlnF hnumF
        rw [← hsCEq] at hnumErr
        have hdivMix := fdiv_mixedRnErr hnumF hcurvF (by grind) (hqEq ▸ hxuncF)
        unfold MixedRnErr at hdivMix
        rw [← hqEq] at hdivMix
        have hnumAbs : (f64ValRat (f64Add gW lnW)).abs ≤ (1 + u64) * sC.abs := by
          have ht := rat_abs_add_le (f64ValRat (f64Add gW lnW) - sC) sC
          rw [show f64ValRat (f64Add gW lnW) - sC + sC = f64ValRat (f64Add gW lnW) by grind] at ht
          grind
        have hdivAbs : (f64ValRat (f64Add gW lnW) / f64ValRat curvW).abs =
            (f64ValRat (f64Add gW lnW)).abs / f64ValRat curvW := by
          have hm := rat_abs_mul (f64ValRat (f64Add gW lnW) / f64ValRat curvW) (f64ValRat curvW)
          rw [haAbs, show f64ValRat (f64Add gW lnW) / f64ValRat curvW * f64ValRat curvW =
            f64ValRat (f64Add gW lnW) by grind] at hm
          have : f64ValRat curvW ≠ 0 := by grind
          grind
        have hdiffAbs : (f64ValRat (f64Add gW lnW) / f64ValRat curvW - sC / f64ValRat curvW).abs =
            (f64ValRat (f64Add gW lnW) - sC).abs / f64ValRat curvW := by
          rw [show f64ValRat (f64Add gW lnW) / f64ValRat curvW - sC / f64ValRat curvW =
            (f64ValRat (f64Add gW lnW) - sC) / f64ValRat curvW by grind]
          have hm := rat_abs_mul ((f64ValRat (f64Add gW lnW) - sC) / f64ValRat curvW)
            (f64ValRat curvW)
          rw [haAbs, show (f64ValRat (f64Add gW lnW) - sC) / f64ValRat curvW * f64ValRat curvW =
            f64ValRat (f64Add gW lnW) - sC by grind] at hm
          have : f64ValRat curvW ≠ 0 := by grind
          grind
        have hd1 := Rat.mul_le_mul_of_nonneg_left
          (rat_div_le_div_of_nonneg_right hnumAbs hcurvPos) (Rat.le_of_lt u64_pos)
        have hd2 := rat_div_le_div_of_nonneg_right hnumErr hcurvPos
        have htri := rat_abs_add_le (f64ValRat xuncW - f64ValRat (f64Add gW lnW) / f64ValRat curvW)
          (f64ValRat (f64Add gW lnW) / f64ValRat curvW - sC / f64ValRat curvW)
        rw [show f64ValRat xuncW - f64ValRat (f64Add gW lnW) / f64ValRat curvW +
          (f64ValRat (f64Add gW lnW) / f64ValRat curvW - sC / f64ValRat curvW) =
          f64ValRat xuncW - sC / f64ValRat curvW by grind] at htri
        rw [hdivAbs] at hdivMix; rw [hdiffAbs] at htri
        have : f64ValRat curvW ≠ 0 := by grind
        grind
      · have hx0 := hxuncSpec.2.2 h1 h2
        have hs0 : sC = 0 := by unfold sC ratSoftAsym; simp [h1, h2]
        rw [hx0, hs0, show (0 : Rat) / f64ValRat curvW = 0 by grind,
          show (0 : Rat) - 0 = 0 by grind, show (0 : Rat).abs = 0 by decide]
        have hne : f64ValRat curvW ≠ 0 := by grind
        have h0 : (2 + u64) * u64 * (0 : Rat) / f64ValRat curvW = 0 := by grind
        rw [h0]; have := eta64_pos; grind
  have hlip := ratSoftAsym_lipschitz (lp := f64ValRat lpW) (ln := f64ValRat lnW)
    (x := f64ValRat gW) (y := gEx) (by grind)
  have hdiv3 : (sC / f64ValRat curvW - sEx / f64ValRat curvW).abs ≤ δc / f64ValRat curvW := by
    rw [show sC / f64ValRat curvW - sEx / f64ValRat curvW = (sC - sEx) / f64ValRat curvW by grind]
    have h1 : ((sC - sEx) / f64ValRat curvW).abs = (sC - sEx).abs / f64ValRat curvW := by
      have hm := rat_abs_mul ((sC - sEx) / f64ValRat curvW) (f64ValRat curvW)
      rw [haAbs, show (sC - sEx) / f64ValRat curvW * f64ValRat curvW = sC - sEx by grind] at hm
      have : f64ValRat curvW ≠ 0 := by grind
      grind
    rw [h1]; exact rat_div_le_div_of_nonneg_right (Rat.le_trans hlip hδc) hcurvPos
  have hdiv4 : (sEx / f64ValRat curvW - sEx / dEx).abs ≤
      sEx.abs * δa / (f64ValRat curvW * dEx) := by
    have hpp := rat_mul_pos hcurvPos hdPos
    have heq : sEx / f64ValRat curvW - sEx / dEx =
        (sEx * (dEx - f64ValRat curvW)) / (f64ValRat curvW * dEx) := by
      have : f64ValRat curvW ≠ 0 := by grind
      have : dEx ≠ 0 := by grind
      grind
    rw [heq]
    have h1 : ((sEx * (dEx - f64ValRat curvW)) / (f64ValRat curvW * dEx)).abs =
        (sEx.abs * (f64ValRat curvW - dEx).abs) / (f64ValRat curvW * dEx) := by
      have hpa : (f64ValRat curvW * dEx).abs = f64ValRat curvW * dEx := by
        rw [rat_abs_eq]; simp [Rat.le_of_lt hpp]
      have hm := rat_abs_mul ((sEx * (dEx - f64ValRat curvW)) / (f64ValRat curvW * dEx))
        (f64ValRat curvW * dEx)
      rw [hpa, show (sEx * (dEx - f64ValRat curvW)) / (f64ValRat curvW * dEx) *
          (f64ValRat curvW * dEx) = sEx * (dEx - f64ValRat curvW) by grind, rat_abs_mul,
        show (dEx - f64ValRat curvW).abs = (f64ValRat curvW - dEx).abs by
          rw [show dEx - f64ValRat curvW = -(f64ValRat curvW - dEx) by grind, rat_abs_neg]] at hm
      have : f64ValRat curvW * dEx ≠ 0 := by grind
      grind
    rw [h1]
    exact rat_div_le_div_of_nonneg_right
      (Rat.mul_le_mul_of_nonneg_left hδa (rat_abs_nonneg _)) hpp
  have htri1 := rat_abs_add_le (f64ValRat xuncW - sC / f64ValRat curvW)
    (sC / f64ValRat curvW - sEx / dEx)
  have htri2 := rat_abs_add_le (sC / f64ValRat curvW - sEx / f64ValRat curvW)
    (sEx / f64ValRat curvW - sEx / dEx)
  have : f64ValRat curvW ≠ 0 := by grind
  grind

private theorem leaf_ccd_prox_err_of_curv_lo {n p : Nat} {B : BwenProblem n p}
    (R : BwenBoxRegime B) {β : RVec p} (j : Fin p) {gW curvW bnewW : BitVec 64}
    {cLo cHi : Rat} (hcLoPos : 0 < cLo) (hcHiPos : 0 < cHi)
    (hcurvPos : 0 < f64ValRat curvW) (hcurvLo : cLo ≤ f64ValRat curvW)
    (hcurvExLo : cHi ≤ B.curv j)
    (hgAbsLe : (f64ValRat gW).abs ≤ R.M_g + l0LeafDeltaC R)
    (hgExAbs : (B.colSq j * β j + B.corr β j).abs ≤ R.M_g)
    (hδcNN : 0 ≤ l0LeafDeltaC R)
    (h2 : (f64ValRat bnewW - B.coordTarget β j).abs ≤
      ((2 + u64) * u64 * (ratSoftAsym (B.lamPos j) (B.lamNeg j) (f64ValRat gW)).abs +
        l0LeafDeltaC R) / f64ValRat curvW +
      (ratSoftAsym (B.lamPos j) (B.lamNeg j) (B.colSq j * β j + B.corr β j)).abs * R.δ_a /
        (f64ValRat curvW * B.curv j) + eta64) :
    (f64ValRat bnewW - B.coordTarget β j).abs ≤
      ((2 + u64) * u64 * (R.M_g + l0LeafDeltaC R) + l0LeafDeltaC R) / cLo +
      (R.M_g * R.δ_a) / (cLo * cHi) + eta64 := by
  have hsCLe : (ratSoftAsym (B.lamPos j) (B.lamNeg j) (f64ValRat gW)).abs ≤
      R.M_g + l0LeafDeltaC R :=
    Rat.le_trans (ratSoftAsym_abs_le (R.hlamNN j).1 (R.hlamNN j).2) hgAbsLe
  have hsExLe : (ratSoftAsym (B.lamPos j) (B.lamNeg j) (B.colSq j * β j + B.corr β j)).abs ≤
      R.M_g :=
    Rat.le_trans (ratSoftAsym_abs_le (R.hlamNN j).1 (R.hlamNN j).2) hgExAbs
  have h2uNN : 0 ≤ (2 + u64) * u64 :=
    Rat.mul_nonneg (by have := u64_pos; grind) (Rat.le_of_lt u64_pos)
  have hinvC := rat_one_div_le_one_div hcLoPos hcurvLo
  have hnum1 : (2 + u64) * u64 * (ratSoftAsym (B.lamPos j) (B.lamNeg j) (f64ValRat gW)).abs +
      l0LeafDeltaC R ≤ (2 + u64) * u64 * (R.M_g + l0LeafDeltaC R) + l0LeafDeltaC R := by
    have := Rat.mul_le_mul_of_nonneg_left hsCLe h2uNN; grind
  have ht1 : ((2 + u64) * u64 * (ratSoftAsym (B.lamPos j) (B.lamNeg j) (f64ValRat gW)).abs +
      l0LeafDeltaC R) / f64ValRat curvW ≤
      ((2 + u64) * u64 * (R.M_g + l0LeafDeltaC R) + l0LeafDeltaC R) / cLo := by
    have hnn := Rat.mul_nonneg h2uNN
      (rat_abs_nonneg (ratSoftAsym (B.lamPos j) (B.lamNeg j) (f64ValRat gW)))
    have hm := rat_mul_le_mul (by grind) (rat_div_nonneg (by decide) hcurvPos) hnum1 hinvC
    have he1 : ∀ a b : Rat, a * (1 / b) = a / b := fun _ _ => by grind
    rwa [he1, he1] at hm
  have hdenProd : cLo * cHi ≤ f64ValRat curvW * B.curv j :=
    rat_mul_le_mul (Rat.le_of_lt hcLoPos) (Rat.le_of_lt hcHiPos) hcurvLo hcurvExLo
  have hinvCD := rat_one_div_le_one_div (rat_mul_pos hcLoPos hcHiPos) hdenProd
  have hnum2 := Rat.mul_le_mul_of_nonneg_right hsExLe R.δ_a_nonneg
  have ht2 : (ratSoftAsym (B.lamPos j) (B.lamNeg j) (B.colSq j * β j + B.corr β j)).abs * R.δ_a /
      (f64ValRat curvW * B.curv j) ≤ R.M_g * R.δ_a / (cLo * cHi) := by
    have hm := rat_mul_le_mul (Rat.mul_nonneg (rat_abs_nonneg _) R.δ_a_nonneg)
      (rat_div_nonneg (by decide) (rat_mul_pos hcurvPos (B.curv_pos j))) hnum2 hinvCD
    have he1 : ∀ a b : Rat, a * (1 / b) = a / b := fun _ _ => by grind
    rwa [he1, he1] at hm
  grind

/-- Discharge `curv`, `g`, `xunc`, `bnew`, and `diff` for a `fixed1` coordinate in
`bwen_l0_vsolv_leaf_ccd`. -/
public theorem leaf_ccd_coord_curv_g_prox {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (hpM : p ≤ l0VsolvMaxP)
    {β : RVec p} {rVec : RVec n} (j : Fin p)
    (hβBox : B.BoxFeas β)
    (hrDrift : ∀ i : Fin n, (rVec i - B.res β i).abs ≤ l0LeafDriftBound R j.val)
    {x2W xrW rhoW boldW lpW lnW loW hiW curvW x2bW gW : BitVec 64}
    (hx2F : f64IsFinite x2W = true) (hx2NN : 0 ≤ f64ValRat x2W)
    (hx2Err : (f64ValRat x2W - B.colSq j).abs ≤
      2 * (n : Rat) * u64 * finSum (fun i => (B.X i j * B.X i j).abs) + 2 * (n : Rat) * eta64)
    (hxrF : f64IsFinite xrW = true)
    (hxrErr : (f64ValRat xrW - dot (B.col j) rVec).abs ≤
      2 * (n : Rat) * u64 * finSum (fun i => (B.X i j * rVec i).abs) + 2 * (n : Rat) * eta64)
    (hrhoF : f64IsFinite rhoW = true) (hrhoV : f64ValRat rhoW = B.rho j)
    (hboldF : f64IsFinite boldW = true) (hboldV : f64ValRat boldW = β j)
    (hlpF : f64IsFinite lpW = true) (hlpV : f64ValRat lpW = B.lamPos j)
    (hlnF : f64IsFinite lnW = true) (hlnV : f64ValRat lnW = B.lamNeg j)
    (hloF : f64IsFinite loW = true) (hloV : f64ValRat loW = B.lo j)
    (hhiF : f64IsFinite hiW = true) (hhiV : f64ValRat hiW = B.hi j)
    (hcurvRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d x2W) (unpackFloat .d rhoW)) curvW)
    (hx2bRel : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d x2W) (unpackFloat .d boldW)) x2bW)
    (hgRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d xrW) (unpackFloat .d x2bW)) gW) :
    (f64IsFinite curvW = true ∧ R.cMin / 4 ≤ f64ValRat curvW ∧ 0 < f64ValRat curvW ∧
      (f64ValRat curvW - B.curv j).abs ≤ R.δ_a) ∧
    (f64IsFinite x2bW = true ∧ f64IsFinite gW = true ∧
      (f64ValRat gW - (B.colSq j * β j + B.corr β j)).abs ≤ l0LeafDeltaC R) ∧
    (∀ (xuncW bnewW diffW : BitVec 64),
      (f64ValRat lpW < f64ValRat gW →
        ∃ numW, floatResultRel .d (UnpackedFloat.sub .binary64
            (unpackFloat .d gW) (unpackFloat .d lpW)) numW ∧
          floatResultRel .d (UnpackedFloat.div .binary64
            (unpackFloat .d numW) (unpackFloat .d curvW)) xuncW) →
      (¬(f64ValRat lpW < f64ValRat gW) → f64ValRat gW < -f64ValRat lnW →
        ∃ numW, floatResultRel .d (UnpackedFloat.add .binary64
            (unpackFloat .d gW) (unpackFloat .d lnW)) numW ∧
          floatResultRel .d (UnpackedFloat.div .binary64
            (unpackFloat .d numW) (unpackFloat .d curvW)) xuncW) →
      (¬(f64ValRat lpW < f64ValRat gW) → ¬(f64ValRat gW < -f64ValRat lnW) →
        xuncW = 0#64) →
      (let b1 := if fcmpLeaf .lt .d xuncW loW then loW else xuncW
       bnewW = if fcmpLeaf .gt .d b1 hiW then hiW else b1) →
      floatResultRel .d (UnpackedFloat.sub .binary64
        (unpackFloat .d bnewW) (unpackFloat .d boldW)) diffW →
      f64IsFinite xuncW = true ∧ f64IsFinite bnewW = true ∧
      B.lo j ≤ f64ValRat bnewW ∧ f64ValRat bnewW ≤ B.hi j ∧
      (f64ValRat bnewW - B.coordTarget β j).abs ≤ l0LeafEpsCoordCMin R ∧
      (0 < R.ρMin → R.cMin = R.ρMin →
        (f64ValRat bnewW - B.coordTarget β j).abs ≤ l0LeafEpsCoord R) ∧
      f64IsFinite diffW = true ∧
      (f64ValRat diffW = 0 ↔ f64ValRat bnewW = β j)) := by
  have hBds := l0_regime_pow2_bounds R hpM
  have ⟨hMr413, _, hδrm385, hMrHat414, hnMX2_420, hcmax421, hδcol389, hMg634, _, hδc609,
    hMgdc635⟩ := hBds
  have hn20 : (n : Rat) ≤ pow2Z 20 := maxDim_le_pow2Z20 R.hDims.2.1
  have hcMin200 : pow2Z (-200) ≤ R.cMin := R.hNoOverflow.2.2.2.2.2.1
  -- 1. Column norm & `curvW`
  have hcolLe : B.colSq j ≤ (n : Rat) * ratSq R.M_X := by
    unfold BwenProblem.colSq normSq BwenProblem.col
    rw [← finSum_const (n := n)]
    refine finSum_le fun i => rat_sq_le_sq_of_abs_le ?_
    rw [rat_abs_eq R.M_X]; simp [R.hMX, R.hX i j]
  have hcolAbsEq : finSum (fun i : Fin n => (B.X i j * B.X i j).abs) = B.colSq j := by
    unfold BwenProblem.colSq normSq BwenProblem.col
    refine finSum_congr fun i => ?_
    have hnn : 0 ≤ B.X i j * B.X i j := ratSq_nonneg (B.X i j)
    rw [rat_abs_eq, ite_eq_left hnn]; rfl
  have hx2δcol : (f64ValRat x2W - B.colSq j).abs ≤ R.δ_col := by
    rw [hcolAbsEq] at hx2Err
    unfold BwenBoxRegime.δ_col
    have hm := Rat.mul_le_mul_of_nonneg_left hcolLe
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) (Rat.natCast_nonneg (a := n)))
        (Rat.le_of_lt u64_pos))
    grind
  have hcurvLe : B.curv j ≤ R.c_max := by
    unfold BwenProblem.curv BwenBoxRegime.c_max; have := R.hrhoHi j; grind
  have hcurvSumNN : 0 ≤ f64ValRat x2W + f64ValRat rhoW := by
    rw [hrhoV]; have := B.hrho j; grind
  have hcurvSumLe : f64ValRat x2W + f64ValRat rhoW ≤ R.c_max + R.δ_col := by
    rw [hrhoV]; unfold BwenProblem.curv at hcurvLe; rw [rat_abs_le_iff] at hx2δcol; grind
  have ⟨hcurvNN, hcurvNO⟩ := fadd_nearestOrOverflow hx2F hrhoF
  have hcurvEq : curvW = f64Add x2W rhoW := floatResultRel_eq_pack_of_res_not_nan hcurvRel hcurvNN
  have hcurvF : f64IsFinite curvW = true := by
    rw [hcurvEq]
    refine f64IsFinite_of_nearestOrOverflow_lt hcurvNO ?_
    rw [rat_abs_eq, ite_eq_left hcurvSumNN]
    exact pow2Z_le_lt_maxFinP
      (Rat.le_trans hcurvSumLe (pow2Z_sum_le hcmax421 hδcol389 (k := 421) (c := 422)
        (by omega) (by omega) (by omega)))
      (by omega)
  have hcurvRelErr := fadd_exact_subnormal_relErr hx2F hrhoF (hcurvEq ▸ hcurvF)
  rw [← hcurvEq, rat_abs_eq (f64ValRat x2W + f64ValRat rhoW), ite_eq_left hcurvSumNN] at hcurvRelErr
  have hcurvLo : R.cMin / 4 ≤ f64ValRat curvW := by
    have hsumGe : R.cMin / 2 ≤ f64ValRat x2W + f64ValRat rhoW := by
      have hcurvJ := R.hcurvLo j; have hδHalf := R.hNoOverflow.2.2.2.2.2.2
      unfold BwenProblem.curv at hcurvJ; unfold BwenBoxRegime.δ_col at hx2δcol
      rw [rat_abs_le_iff] at hx2δcol; rw [hrhoV]; grind
    have h1u : (1 / 2 : Rat) ≤ 1 - u64 := by have := u64_le_half; grind
    have hm := rat_mul_le_mul (by grind : (0 : Rat) ≤ 1 / 2)
      (rat_div_nonneg (Rat.le_of_lt R.hcMinPos) (by decide : (0 : Rat) < 2)) h1u hsumGe
    rw [rat_abs_le_iff] at hcurvRelErr; grind
  have hcurvLoRho : 0 < R.ρMin → R.cMin = R.ρMin → R.ρMin / 2 ≤ f64ValRat curvW := by
    intro hρPos _
    have hsumGe : R.ρMin ≤ f64ValRat x2W + f64ValRat rhoW := by
      rw [hrhoV]; have := R.hrhoLo j; grind
    have h1u : (1 / 2 : Rat) ≤ 1 - u64 := by have := u64_le_half; grind
    have hm := rat_mul_le_mul (by grind : (0 : Rat) ≤ 1 / 2) (Rat.le_of_lt hρPos) h1u hsumGe
    rw [rat_abs_le_iff] at hcurvRelErr; grind
  have hcurvPos : 0 < f64ValRat curvW := by have := R.hcMinPos; grind
  have hcurvErr : (f64ValRat curvW - B.curv j).abs ≤ R.δ_a := by
    have htri := rat_abs_add_le (f64ValRat curvW - (f64ValRat x2W + f64ValRat rhoW))
      ((f64ValRat x2W + f64ValRat rhoW) - B.curv j)
    rw [show f64ValRat curvW - (f64ValRat x2W + f64ValRat rhoW) +
      ((f64ValRat x2W + f64ValRat rhoW) - B.curv j) = f64ValRat curvW - B.curv j by grind,
      show (f64ValRat x2W + f64ValRat rhoW) - B.curv j = f64ValRat x2W - B.colSq j by
        rw [hrhoV]; unfold BwenProblem.curv; grind] at htri
    have hm := Rat.mul_le_mul_of_nonneg_left hcurvSumLe (Rat.le_of_lt u64_pos)
    unfold BwenBoxRegime.δ_a; grind
  -- 2. `x2bW = x2W * boldW` and `gW = xrW + x2bW`
  have hδjLe : l0LeafDriftBound R j.val ≤ l0LeafDeltaRMax R :=
    l0LeafDriftBound_le_max R hpM (Nat.le_of_lt j.isLt)
  have hrHat : ∀ i : Fin n, (rVec i).abs ≤ l0LeafMrHat R := fun i => by
    have htri := rat_abs_add_le (rVec i - B.res β i) (B.res β i)
    rw [show rVec i - B.res β i + B.res β i = rVec i by grind] at htri
    have hres := (regime_res_abs_le_Mr R hβBox i).2
    have hd := hrDrift i
    unfold l0LeafMrHat; grind
  have hxrAbsSum : finSum (fun i : Fin n => (B.X i j * rVec i).abs) ≤
      (n : Rat) * R.M_X * l0LeafMrHat R := by
    have hc : (n : Rat) * R.M_X * l0LeafMrHat R = (n : Rat) * (R.M_X * l0LeafMrHat R) := by grind
    rw [hc, ← finSum_const (n := n)]
    refine finSum_le fun i => ?_
    rw [rat_abs_mul]
    exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i j) (hrHat i)
  have hxrDotErr : (f64ValRat xrW - dot (B.col j) rVec).abs ≤ l0LeafDeltaDot R := by
    unfold l0LeafDeltaDot
    have hm := Rat.mul_le_mul_of_nonneg_left hxrAbsSum
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 2) (Rat.natCast_nonneg (a := n)))
        (Rat.le_of_lt u64_pos))
    grind
  have hxrDriftErr : (dot (B.col j) rVec - B.corr β j).abs ≤ l0LeafDeltaDrift R := by
    unfold BwenProblem.corr dot BwenProblem.col l0LeafDeltaDrift
    have heq : finSum (fun i => B.X i j * rVec i) - finSum (fun i => B.X i j * B.res β i) =
        finSum (fun i => B.X i j * (rVec i - B.res β i)) := by
      have h1 := finSum_sub (fun i => B.X i j * rVec i) (fun i => B.X i j * B.res β i)
      rw [← h1]; exact finSum_congr fun i => by grind
    rw [heq]
    refine Rat.le_trans (finSum_abs_le _) ?_
    have hc : (n : Rat) * R.M_X * l0LeafDeltaRMax R = (n : Rat) * (R.M_X * l0LeafDeltaRMax R) := by
      grind
    rw [hc, ← finSum_const (n := n)]
    refine finSum_le fun i => ?_
    rw [rat_abs_mul]
    exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i j)
      (Rat.le_trans (hrDrift i) hδjLe)
  have hβjAbs : (β j).abs ≤ R.M_β := R.boxFeas_abs_le hβBox j
  have hx2Le : f64ValRat x2W ≤ (n : Rat) * ratSq R.M_X + R.δ_col := by
    rw [rat_abs_le_iff] at hx2δcol; grind
  have hx2bProdAbs : (f64ValRat x2W * f64ValRat boldW).abs ≤
      ((n : Rat) * ratSq R.M_X + R.δ_col) * R.M_β := by
    rw [rat_abs_mul, hboldV, rat_abs_eq (f64ValRat x2W), ite_eq_left hx2NN]
    exact rat_mul_le_mul hx2NN (rat_abs_nonneg _) hx2Le hβjAbs
  have ⟨hx2bNN, hx2bNO⟩ := fmul_nearestOrOverflow hx2F hboldF
  have hx2bEq : x2bW = f64Mul x2W boldW := floatResultRel_eq_pack_of_res_not_nan hx2bRel hx2bNN
  have hx2bF : f64IsFinite x2bW = true := by
    rw [hx2bEq]
    refine f64IsFinite_of_nearestOrOverflow_lt hx2bNO ?_
    have h1 := pow2Z_sum_le hnMX2_420 hδcol389 (k := 420) (c := 421)
      (by omega) (by omega) (by omega)
    have hnn : 0 ≤ (n : Rat) * ratSq R.M_X + R.δ_col := by
      have := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (ratSq_nonneg R.M_X)
      have := R.δ_col_nonneg; grind
    have h2 := pow2Z_mul_le hnn R.hMβ h1 R.hNoOverflow.2.2.1 (c := 621) (by omega)
    exact pow2Z_le_lt_maxFinP (Rat.le_trans hx2bProdAbs h2) (by omega)
  have hx2bMix := fmul_mixedRnErr hx2F hboldF (hx2bEq ▸ hx2bF)
  unfold MixedRnErr at hx2bMix; rw [← hx2bEq] at hx2bMix
  have hx2bDiagErr : (f64ValRat x2bW - B.colSq j * β j).abs ≤ R.δ_diag := by
    have htri := rat_abs_add_le (f64ValRat x2bW - f64ValRat x2W * f64ValRat boldW)
      (f64ValRat x2W * f64ValRat boldW - B.colSq j * β j)
    rw [show f64ValRat x2bW - f64ValRat x2W * f64ValRat boldW +
      (f64ValRat x2W * f64ValRat boldW - B.colSq j * β j) =
      f64ValRat x2bW - B.colSq j * β j by grind] at htri
    have hdiff : (f64ValRat x2W * f64ValRat boldW - B.colSq j * β j).abs ≤ R.δ_col * R.M_β := by
      rw [hboldV, show f64ValRat x2W * β j - B.colSq j * β j =
        (f64ValRat x2W - B.colSq j) * β j by grind, rat_abs_mul]
      exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) hx2δcol hβjAbs
    have hm := Rat.mul_le_mul_of_nonneg_left hx2bProdAbs (Rat.le_of_lt u64_pos)
    unfold BwenBoxRegime.δ_diag; grind
  have hgExAbs : (B.colSq j * β j + B.corr β j).abs ≤ R.M_g := by
    have htri := rat_abs_add_le (B.colSq j * β j) (B.corr β j)
    have h1 : (B.colSq j * β j).abs ≤ (n : Rat) * ratSq R.M_X * R.M_β := by
      have hcsNN : 0 ≤ B.colSq j := normSq_nonneg _
      rw [rat_abs_mul, rat_abs_eq (B.colSq j), ite_eq_left hcsNN]
      exact rat_mul_le_mul hcsNN (rat_abs_nonneg _) hcolLe hβjAbs
    have h2 : (B.corr β j).abs ≤ (n : Rat) * R.M_X * R.M_r := by
      unfold BwenProblem.corr dot BwenProblem.col
      refine Rat.le_trans (finSum_abs_le _) ?_
      have hc : (n : Rat) * R.M_X * R.M_r = (n : Rat) * (R.M_X * R.M_r) := by grind
      rw [hc, ← finSum_const (n := n)]
      refine finSum_le fun i => ?_
      rw [rat_abs_mul]
      exact rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) (R.hX i j)
        (regime_res_abs_le_Mr R hβBox i).2
    unfold BwenBoxRegime.M_g; grind
  have hgSumErr : (f64ValRat xrW + f64ValRat x2bW - (B.colSq j * β j + B.corr β j)).abs ≤
      l0LeafDeltaDot R + l0LeafDeltaDrift R + R.δ_diag := by
    have h1 := rat_abs_add_le (f64ValRat xrW - dot (B.col j) rVec) (dot (B.col j) rVec - B.corr β j)
    have h2 := rat_abs_add_le (f64ValRat xrW - B.corr β j) (f64ValRat x2bW - B.colSq j * β j)
    rw [show f64ValRat xrW - dot (B.col j) rVec + (dot (B.col j) rVec - B.corr β j) =
      f64ValRat xrW - B.corr β j by grind] at h1
    rw [show f64ValRat xrW - B.corr β j + (f64ValRat x2bW - B.colSq j * β j) =
      f64ValRat xrW + f64ValRat x2bW - (B.colSq j * β j + B.corr β j) by grind] at h2
    grind
  have hgSumAbs : (f64ValRat xrW + f64ValRat x2bW).abs ≤
      R.M_g + (l0LeafDeltaDot R + l0LeafDeltaDrift R + R.δ_diag) := by
    have ht := rat_abs_add_le (f64ValRat xrW + f64ValRat x2bW - (B.colSq j * β j + B.corr β j))
      (B.colSq j * β j + B.corr β j)
    rw [show f64ValRat xrW + f64ValRat x2bW - (B.colSq j * β j + B.corr β j) +
      (B.colSq j * β j + B.corr β j) = f64ValRat xrW + f64ValRat x2bW by grind] at ht
    grind
  have ⟨hgNN, hgNO⟩ := fadd_nearestOrOverflow hxrF hx2bF
  have hgEq : gW = f64Add xrW x2bW := floatResultRel_eq_pack_of_res_not_nan hgRel hgNN
  have hgF : f64IsFinite gW = true := by
    rw [hgEq]
    refine f64IsFinite_of_nearestOrOverflow_lt hgNO ?_
    exact pow2Z_le_lt_maxFinP
      (Rat.le_trans hgSumAbs (pow2Z_sum_le hMg634 hBds.2.2.2.2.2.2.2.2.1 (k := 634) (c := 635)
        (by omega) (by omega) (by omega)))
      (by omega)
  have hgRelErr := fadd_exact_subnormal_relErr hxrF hx2bF (hgEq ▸ hgF)
  rw [← hgEq] at hgRelErr
  have hgErr : (f64ValRat gW - (B.colSq j * β j + B.corr β j)).abs ≤ l0LeafDeltaC R := by
    have ht := rat_abs_add_le (f64ValRat gW - (f64ValRat xrW + f64ValRat x2bW))
      (f64ValRat xrW + f64ValRat x2bW - (B.colSq j * β j + B.corr β j))
    rw [show f64ValRat gW - (f64ValRat xrW + f64ValRat x2bW) +
      (f64ValRat xrW + f64ValRat x2bW - (B.colSq j * β j + B.corr β j)) =
      f64ValRat gW - (B.colSq j * β j + B.corr β j) by grind] at ht
    have hm := Rat.mul_le_mul_of_nonneg_left hgSumAbs (Rat.le_of_lt u64_pos)
    unfold l0LeafDeltaC; grind
  have hgAbsLe : (f64ValRat gW).abs ≤ R.M_g + l0LeafDeltaC R := by
    have ht := rat_abs_add_le (f64ValRat gW - (B.colSq j * β j + B.corr β j))
      (B.colSq j * β j + B.corr β j)
    rw [show f64ValRat gW - (B.colSq j * β j + B.corr β j) + (B.colSq j * β j + B.corr β j) =
      f64ValRat gW by grind] at ht
    grind
  -- 3. Prox step + clamp + diff
  refine ⟨⟨hcurvF, hcurvLo, hcurvPos, hcurvErr⟩, ⟨hx2bF, hgF, hgErr⟩,
    fun xuncW bnewW diffW hBrPos hBrNeg hBrZero hbnewDef hdiffRel => ?_⟩
  have hcurv202 : pow2Z (-202) ≤ f64ValRat curvW := by
    have h2 : pow2Z (-200) = 4 * pow2Z (-202) := by
      rw [show (-200 : Int) = (-201) + 1 by omega, pow2Z_add_one,
          show (-201 : Int) = (-202) + 1 by omega, pow2Z_add_one]; grind
    grind
  have hdivFinOf : ∀ (numW : BitVec 64), f64IsFinite numW = true →
      (f64ValRat numW).abs ≤ pow2Z 636 →
      f64IsFinite (f64Div numW curvW) = true := fun numW hnumF hnumAbs => by
    have ⟨_, hdNO⟩ := fdiv_nearestOrOverflow hnumF hcurvF (by grind)
    refine f64IsFinite_of_nearestOrOverflow_lt hdNO ?_
    have hqAbs : (f64ValRat numW / f64ValRat curvW).abs =
        (f64ValRat numW).abs / f64ValRat curvW := by
      have haA : (f64ValRat curvW).abs = f64ValRat curvW := by
        rw [rat_abs_eq]; simp [Rat.le_of_lt hcurvPos]
      have hm := rat_abs_mul (f64ValRat numW / f64ValRat curvW) (f64ValRat curvW)
      rw [haA, show f64ValRat numW / f64ValRat curvW * f64ValRat curvW = f64ValRat numW
        by grind] at hm
      have : f64ValRat curvW ≠ 0 := by grind
      grind
    rw [hqAbs]
    have hinv := rat_one_div_le_one_div (pow2Z_pos (-202)) hcurv202
    have hmul := rat_mul_le_mul (rat_abs_nonneg _)
      (rat_div_nonneg (by decide) hcurvPos) hnumAbs hinv
    have hdivEq : (f64ValRat numW).abs * (1 / f64ValRat curvW) =
        (f64ValRat numW).abs / f64ValRat curvW := by grind
    have hpowEq : pow2Z 636 * (1 / pow2Z (-202)) = pow2Z 838 := by
      have hp := pow2Z_add 838 (-202)
      have hne : pow2Z (-202) ≠ 0 := by have := pow2Z_pos (-202); grind
      grind
    rw [hdivEq, hpowEq] at hmul
    exact pow2Z_le_lt_maxFinP hmul (by omega)
  have hxuncRes : f64IsFinite xuncW = true ∧
      (f64ValRat lpW < f64ValRat gW →
        f64IsFinite (f64Sub gW lpW) = true ∧ xuncW = f64Div (f64Sub gW lpW) curvW) ∧
      (¬(f64ValRat lpW < f64ValRat gW) → f64ValRat gW < -f64ValRat lnW →
        f64IsFinite (f64Add gW lnW) = true ∧ xuncW = f64Div (f64Add gW lnW) curvW) ∧
      (¬(f64ValRat lpW < f64ValRat gW) → ¬(f64ValRat gW < -f64ValRat lnW) →
        f64ValRat xuncW = 0) := by
    by_cases h1 : f64ValRat lpW < f64ValRat gW
    · obtain ⟨numW, hnumRel, hdivRel⟩ := hBrPos h1
      have ⟨hnumNN, hnumNO⟩ := fsub_nearestOrOverflow hgF hlpF
      have hnumEq : numW = f64Sub gW lpW := floatResultRel_eq_pack_of_res_not_nan hnumRel hnumNN
      have hlpNN : 0 ≤ f64ValRat lpW := hlpV ▸ (R.hlamNN j).1
      have hnumExAbs : (f64ValRat gW - f64ValRat lpW).abs ≤ R.M_g + l0LeafDeltaC R := by
        rw [rat_abs_eq (f64ValRat gW - f64ValRat lpW), ite_eq_left (by grind)]
        rw [rat_abs_le_iff] at hgAbsLe; grind
      have hnumF : f64IsFinite (f64Sub gW lpW) = true :=
        f64IsFinite_of_nearestOrOverflow_lt hnumNO
          (pow2Z_le_lt_maxFinP (Rat.le_trans hnumExAbs hMgdc635) (by omega))
      have hnumRelErr := fsub_exact_subnormal_relErr hgF hlpF hnumF
      have hnumAbs636 : (f64ValRat (f64Sub gW lpW)).abs ≤ pow2Z 636 := by
        have ht := rat_abs_add_le (f64ValRat (f64Sub gW lpW) - (f64ValRat gW - f64ValRat lpW))
          (f64ValRat gW - f64ValRat lpW)
        rw [show f64ValRat (f64Sub gW lpW) - (f64ValRat gW - f64ValRat lpW) +
          (f64ValRat gW - f64ValRat lpW) = f64ValRat (f64Sub gW lpW) by grind] at ht
        have h1u : 1 + u64 ≤ 2 := by have := u64_le_half; grind
        have := rat_mul_le_mul (by have := u64_pos; grind : 0 ≤ 1 + u64) (rat_abs_nonneg _)
          h1u (Rat.le_trans hnumExAbs hMgdc635)
        have h636 : pow2Z 636 = 2 * pow2Z 635 := by rw [← pow2Z_add_one]; rfl
        grind
      have ⟨hdNN, _⟩ := fdiv_nearestOrOverflow hnumF hcurvF (by grind)
      rw [hnumEq] at hdivRel
      have hxEq : xuncW = f64Div (f64Sub gW lpW) curvW :=
        floatResultRel_eq_pack_of_res_not_nan hdivRel hdNN
      have hxF : f64IsFinite xuncW = true := hxEq ▸ hdivFinOf _ hnumF hnumAbs636
      exact ⟨hxF, fun _ => ⟨hnumF, hxEq⟩, fun h => absurd h1 h, fun h => absurd h1 h⟩
    · by_cases h2 : f64ValRat gW < -f64ValRat lnW
      · obtain ⟨numW, hnumRel, hdivRel⟩ := hBrNeg h1 h2
        have ⟨hnumNN, hnumNO⟩ := fadd_nearestOrOverflow hgF hlnF
        have hnumEq : numW = f64Add gW lnW := floatResultRel_eq_pack_of_res_not_nan hnumRel hnumNN
        have hlnNN : 0 ≤ f64ValRat lnW := hlnV ▸ (R.hlamNN j).2
        have hnumExAbs : (f64ValRat gW + f64ValRat lnW).abs ≤ R.M_g + l0LeafDeltaC R := by
          rw [rat_abs_eq (f64ValRat gW + f64ValRat lnW),
            ite_eq_right (by grind : ¬(0 ≤ f64ValRat gW + f64ValRat lnW))]
          rw [rat_abs_le_iff] at hgAbsLe; grind
        have hnumF : f64IsFinite (f64Add gW lnW) = true :=
          f64IsFinite_of_nearestOrOverflow_lt hnumNO
            (pow2Z_le_lt_maxFinP (Rat.le_trans hnumExAbs hMgdc635) (by omega))
        have hnumRelErr := fadd_exact_subnormal_relErr hgF hlnF hnumF
        have hnumAbs636 : (f64ValRat (f64Add gW lnW)).abs ≤ pow2Z 636 := by
          have ht := rat_abs_add_le (f64ValRat (f64Add gW lnW) - (f64ValRat gW + f64ValRat lnW))
            (f64ValRat gW + f64ValRat lnW)
          rw [show f64ValRat (f64Add gW lnW) - (f64ValRat gW + f64ValRat lnW) +
            (f64ValRat gW + f64ValRat lnW) = f64ValRat (f64Add gW lnW) by grind] at ht
          have h1u : 1 + u64 ≤ 2 := by have := u64_le_half; grind
          have := rat_mul_le_mul (by have := u64_pos; grind : 0 ≤ 1 + u64) (rat_abs_nonneg _)
            h1u (Rat.le_trans hnumExAbs hMgdc635)
          have h636 : pow2Z 636 = 2 * pow2Z 635 := by rw [← pow2Z_add_one]; rfl
          grind
        have ⟨hdNN, _⟩ := fdiv_nearestOrOverflow hnumF hcurvF (by grind)
        rw [hnumEq] at hdivRel
        have hxEq : xuncW = f64Div (f64Add gW lnW) curvW :=
          floatResultRel_eq_pack_of_res_not_nan hdivRel hdNN
        have hxF : f64IsFinite xuncW = true := hxEq ▸ hdivFinOf _ hnumF hnumAbs636
        exact ⟨hxF, fun h => absurd h h1, fun _ _ => ⟨hnumF, hxEq⟩, fun _ h => absurd h2 h⟩
      · have hx0 := hBrZero h1 h2
        rw [hx0]
        exact ⟨f64IsFinite_zero, fun h => absurd h h1, fun _ h => absurd h h2,
          fun _ _ => f64ValRat_zero⟩
  have hxuncF := hxuncRes.1
  dsimp only at hbnewDef
  have hbnewF : f64IsFinite bnewW = true := by
    rw [hbnewDef]; split <;> split <;> assumption
  have hbnewVal : f64ValRat bnewW = ratClamp (f64ValRat loW) (f64ValRat hiW) (f64ValRat xuncW) := by
    rw [hbnewDef]; unfold ratClamp
    have hboxW : f64ValRat loW ≤ f64ValRat hiW := by rw [hloV, hhiV]; exact B.hbox j
    by_cases hlt : fcmpLeaf .lt .d xuncW loW = true
    · have hltR := (fcmpLeaf_eq_rat_lt hxuncF hloF).mp hlt
      have hngt : fcmpLeaf .gt .d loW hiW = false := by
        cases h : fcmpLeaf .gt .d loW hiW with
        | false => rfl
        | true => have := (fcmpLeaf_eq_rat_gt hloF hhiF).mp h; grind
      simp [hlt, hltR, hngt]
    · have hnltR : ¬(f64ValRat xuncW < f64ValRat loW) :=
        fun hc => hlt ((fcmpLeaf_eq_rat_lt hxuncF hloF).mpr hc)
      by_cases hgt : fcmpLeaf .gt .d xuncW hiW = true
      · have hgtR := (fcmpLeaf_eq_rat_gt hxuncF hhiF).mp hgt
        simp [hlt, hnltR, hgt, hgtR]
      · have hngtR : ¬(f64ValRat hiW < f64ValRat xuncW) :=
          fun hc => hgt ((fcmpLeaf_eq_rat_gt hxuncF hhiF).mpr hc)
        simp [hlt, hnltR, hgt, hngtR]
  have hProx := leaf_scalar_prox_err hgF hcurvF hlpF hlnF hloF hhiF
    (hlpV ▸ (R.hlamNN j).1) (hlnV ▸ (R.hlamNN j).2) (by rw [hloV, hhiV]; exact B.hbox j)
    hcurvPos (B.curv_pos j) hgErr hcurvErr hxuncF hxuncRes.2 hbnewVal
  have hbnewBox : B.lo j ≤ f64ValRat bnewW ∧ f64ValRat bnewW ≤ B.hi j := by
    rw [hloV, hhiV] at hProx; exact hProx.1
  have hProx2 : (f64ValRat bnewW - B.coordTarget β j).abs ≤
      ((2 + u64) * u64 * (ratSoftAsym (B.lamPos j) (B.lamNeg j) (f64ValRat gW)).abs +
        l0LeafDeltaC R) / f64ValRat curvW +
      (ratSoftAsym (B.lamPos j) (B.lamNeg j) (B.colSq j * β j + B.corr β j)).abs * R.δ_a /
        (f64ValRat curvW * B.curv j) + eta64 := by
    have h2 := hProx.2; rw [hloV, hhiV, hlpV, hlnV] at h2; exact h2
  have hδcNN : 0 ≤ l0LeafDeltaC R := Rat.le_trans (rat_abs_nonneg _) hgErr
  have hbnewErrCMin : (f64ValRat bnewW - B.coordTarget β j).abs ≤ l0LeafEpsCoordCMin R :=
    leaf_ccd_prox_err_of_curv_lo R j (rat_div_pos R.hcMinPos (by decide)) R.hcMinPos
      hcurvPos hcurvLo (R.hcurvLo j) hgAbsLe hgExAbs hδcNN hProx2
  have hbnewErr : 0 < R.ρMin → R.cMin = R.ρMin →
      (f64ValRat bnewW - B.coordTarget β j).abs ≤ l0LeafEpsCoord R := fun hρPos hcMinEq =>
    leaf_ccd_prox_err_of_curv_lo R j (rat_div_pos hρPos (by decide)) hρPos
      hcurvPos (hcurvLoRho hρPos hcMinEq) (hcMinEq ▸ R.hcurvLo j) hgAbsLe hgExAbs hδcNN hProx2
  -- `diffW = bnewW - boldW`
  have ⟨hdNN, hdNO⟩ := fsub_nearestOrOverflow hbnewF hboldF
  have hdiffEq : diffW = f64Sub bnewW boldW := floatResultRel_eq_pack_of_res_not_nan hdiffRel hdNN
  have hbnewAbs : (f64ValRat bnewW).abs ≤ R.M_β := by
    have h1 := (rat_abs_le_iff.mp (R.hbox j).1).1
    have h2 := (rat_abs_le_iff.mp (R.hbox j).2).2
    exact rat_abs_le_iff.mpr ⟨Rat.le_trans h1 hbnewBox.1, Rat.le_trans hbnewBox.2 h2⟩
  have hdiffF : f64IsFinite diffW = true := by
    rw [hdiffEq]
    refine f64IsFinite_of_nearestOrOverflow_lt hdNO ?_
    have ht := rat_abs_add_le (f64ValRat bnewW) (-f64ValRat boldW)
    rw [rat_abs_neg, hboldV, show f64ValRat bnewW + -β j = f64ValRat bnewW - β j by grind] at ht
    have h201 : 2 * R.M_β ≤ pow2Z 201 := by
      have h := R.hNoOverflow.2.2.1; rw [show (201 : Int) = 200 + 1 by omega, pow2Z_add_one]; grind
    exact pow2Z_le_lt_maxFinP (Rat.le_trans (by rw [hboldV]; grind) h201) (by omega)
  have hdiffZero := fsub_eq_zero_iff_valRat_eq hbnewF hboldF (hdiffEq ▸ hdiffF)
  rw [← hdiffEq, hboldV] at hdiffZero
  exact ⟨hxuncF, hbnewF, hbnewBox.1, hbnewBox.2, hbnewErrCMin, hbnewErr, hdiffF, hdiffZero⟩

/-- Non-FMA residual update step `prod = diff * xj[i]; rNew = r[i] - prod` in
`bwen_l0_vsolv_leaf_ccd`: advances `l0LeafDriftBound R j → l0LeafDriftBound R (j + 1)`! -/
public theorem leaf_ccd_res_update_step {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (hpM : p ≤ l0VsolvMaxP) {β : RVec p} (j : Fin p) (i : Fin n)
    (hβBox : B.BoxFeas β)
    {boldW bnewW diffW xW rW prodW rNewW : BitVec 64}
    (hboldF : f64IsFinite boldW = true) (hboldV : f64ValRat boldW = β j)
    (hbnewF : f64IsFinite bnewW = true)
    (hbnewBox : B.lo j ≤ f64ValRat bnewW ∧ f64ValRat bnewW ≤ B.hi j)
    (hdiffRel : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d bnewW) (unpackFloat .d boldW)) diffW)
    (hdiffF : f64IsFinite diffW = true)
    (hxF : f64IsFinite xW = true) (hxV : f64ValRat xW = B.X i j)
    (hrF : f64IsFinite rW = true)
    (hrDrift : (f64ValRat rW - B.res β i).abs ≤ l0LeafDriftBound R j.val)
    (hpRel : floatResultRel .d (UnpackedFloat.mul .binary64
      (unpackFloat .d diffW) (unpackFloat .d xW)) prodW)
    (hrNewRel : floatResultRel .d (UnpackedFloat.sub .binary64
      (unpackFloat .d rW) (unpackFloat .d prodW)) rNewW) :
    let β' := setCoord β j (f64ValRat bnewW)
    f64IsFinite prodW = true ∧ f64IsFinite rNewW = true ∧
    (f64ValRat rNewW - B.res β' i).abs ≤ l0LeafDriftBound R (j.val + 1) := by
  intro β'
  have hBds := l0_regime_pow2_bounds R hpM
  have hMrHat414 := hBds.2.2.2.1
  have hβ'Box : B.BoxFeas β' := B.setCoord_boxFeas hβBox j hbnewBox
  have holdBAbs : (β j).abs ≤ R.M_β := R.boxFeas_abs_le hβBox j
  have hnewBAbs : (f64ValRat bnewW).abs ≤ R.M_β := by
    have h := R.boxFeas_abs_le hβ'Box j; dsimp only [β'] at h; unfold setCoord at h; simpa using h
  have hdiffExAbs : (f64ValRat bnewW - β j).abs ≤ 2 * R.M_β := by
    have ht := rat_abs_add_le (f64ValRat bnewW) (-β j)
    rw [rat_abs_neg, show f64ValRat bnewW + -β j = f64ValRat bnewW - β j by grind] at ht; grind
  have ⟨hdNN, _⟩ := fsub_nearestOrOverflow hbnewF hboldF
  have hdiffEq : diffW = f64Sub bnewW boldW := floatResultRel_eq_pack_of_res_not_nan hdiffRel hdNN
  have hdiffRelErr := fsub_exact_subnormal_relErr hbnewF hboldF (hdiffEq ▸ hdiffF)
  rw [← hdiffEq, hboldV] at hdiffRelErr
  have hdiffAbs : (f64ValRat diffW).abs ≤ 3 * R.M_β := by
    have ht := rat_abs_add_le (f64ValRat diffW - (f64ValRat bnewW - β j)) (f64ValRat bnewW - β j)
    rw [show f64ValRat diffW - (f64ValRat bnewW - β j) + (f64ValRat bnewW - β j) =
      f64ValRat diffW by grind] at ht
    have hm := Rat.mul_le_mul_of_nonneg_right u64_le_half (rat_abs_nonneg (f64ValRat bnewW - β j))
    grind
  have hprodExAbs : (f64ValRat diffW * f64ValRat xW).abs ≤ 3 * R.M_X * R.M_β := by
    rw [rat_abs_mul, hxV]
    have hm := rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) hdiffAbs (R.hX i j); grind
  have ⟨hpNN, hpNO⟩ := fmul_nearestOrOverflow hdiffF hxF
  have hpEq : prodW = f64Mul diffW xW := floatResultRel_eq_pack_of_res_not_nan hpRel hpNN
  have hpF : f64IsFinite prodW = true := by
    rw [hpEq]
    refine f64IsFinite_of_nearestOrOverflow_lt hpNO ?_
    have h4Mb : 3 * R.M_β ≤ pow2Z 202 := by
      have h1 := pow2Z_two_mul_le R.hNoOverflow.2.2.1 (c := 201) (by omega)
      have h2 := pow2Z_two_mul_le h1 (c := 202) (by omega); have := R.hMβ; grind
    have h402 := pow2Z_mul_le (by have := R.hMβ; grind : 0 ≤ 3 * R.M_β) R.hMX
      h4Mb R.hNoOverflow.1 (c := 402) (by omega)
    have h402' : 3 * R.M_X * R.M_β ≤ pow2Z 402 := by grind
    exact pow2Z_le_lt_maxFinP (Rat.le_trans hprodExAbs h402') (by omega)
  have hpMix := fmul_mixedRnErr hdiffF hxF (hpEq ▸ hpF)
  unfold MixedRnErr at hpMix; rw [← hpEq] at hpMix
  have hresId := B.res_setCoord β j (f64ValRat bnewW) i
  have hmidErr : (f64ValRat rW - f64ValRat prodW - B.res β' i).abs ≤
      l0LeafDriftBound R j.val + 5 * u64 * R.M_X * R.M_β + eta64 := by
    have heq : f64ValRat rW - f64ValRat prodW - B.res β' i =
        (f64ValRat rW - B.res β i) -
        ((f64ValRat prodW - f64ValRat diffW * f64ValRat xW) +
          (f64ValRat diffW - (f64ValRat bnewW - β j)) * B.X i j) := by
      dsimp only [β']; rw [hresId, hxV]; grind
    rw [heq]
    have ht1 := rat_abs_add_le (f64ValRat rW - B.res β i)
      (-((f64ValRat prodW - f64ValRat diffW * f64ValRat xW) +
          (f64ValRat diffW - (f64ValRat bnewW - β j)) * B.X i j))
    rw [rat_abs_neg] at ht1
    have ht2 := rat_abs_add_le (f64ValRat prodW - f64ValRat diffW * f64ValRat xW)
      ((f64ValRat diffW - (f64ValRat bnewW - β j)) * B.X i j)
    rw [rat_abs_mul] at ht2
    have h1 : (f64ValRat diffW - (f64ValRat bnewW - β j)).abs ≤ 2 * u64 * R.M_β := by
      have hm := Rat.mul_le_mul_of_nonneg_left hdiffExAbs (Rat.le_of_lt u64_pos); grind
    have h2 : (f64ValRat diffW - (f64ValRat bnewW - β j)).abs * (B.X i j).abs ≤
        2 * u64 * R.M_X * R.M_β := by
      have hm := rat_mul_le_mul (rat_abs_nonneg _) (rat_abs_nonneg _) h1 (R.hX i j); grind
    have h3 := Rat.mul_le_mul_of_nonneg_left hprodExAbs (Rat.le_of_lt u64_pos)
    grind
  have hmidAbs : (f64ValRat rW - f64ValRat prodW).abs ≤
      R.M_r + l0LeafDriftBound R j.val + 5 * u64 * R.M_X * R.M_β + eta64 := by
    have ht := rat_abs_add_le (f64ValRat rW - f64ValRat prodW - B.res β' i) (B.res β' i)
    rw [show f64ValRat rW - f64ValRat prodW - B.res β' i + B.res β' i =
      f64ValRat rW - f64ValRat prodW by grind] at ht
    have hres' := (regime_res_abs_le_Mr R hβ'Box i).2
    grind
  have hMxMbLe : R.M_X * R.M_β ≤ R.M_r := by
    unfold BwenBoxRegime.M_r
    have hp1 : (1 : Rat) ≤ (p : Rat) := Rat.natCast_le_natCast.mpr R.hDims.2.2.1
    have hm := Rat.mul_le_mul_of_nonneg_right hp1 (Rat.mul_nonneg R.hMX R.hMβ)
    have := R.hMy; grind
  have ⟨hrNN, hrNO⟩ := fsub_nearestOrOverflow hrF hpF
  have hrNewEq : rNewW = f64Sub rW prodW := floatResultRel_eq_pack_of_res_not_nan hrNewRel hrNN
  have hrNewF : f64IsFinite rNewW = true := by
    rw [hrNewEq]
    refine f64IsFinite_of_nearestOrOverflow_lt hrNO ?_
    have hδLe := l0LeafDriftBound_le_max R hpM (Nat.le_of_lt j.isLt)
    have h5u : 5 * u64 * R.M_X * R.M_β ≤ R.M_r := by
      have h5 : 5 * u64 ≤ 1 := by have := u64_mul_32_le_quarter; have := u64_pos; grind
      have := rat_mul_le_mul (by have := u64_pos; grind : 0 ≤ 5 * u64)
        (Rat.mul_nonneg R.hMX R.hMβ) h5 hMxMbLe
      grind
    have hMr2 : R.M_r + l0LeafDriftBound R j.val + 5 * u64 * R.M_X * R.M_β ≤ 2 * l0LeafMrHat R := by
      have hδrmNN : 0 ≤ l0LeafDeltaRMax R :=
        Rat.le_trans (Rat.le_trans (rat_abs_nonneg _) hrDrift) hδLe
      unfold l0LeafMrHat; have := R.M_r_nonneg; grind
    have h415 := pow2Z_two_mul_le hMrHat414 (c := 415) (by omega)
    exact pow2Z_le_lt_maxFinP
      (Rat.le_trans hmidAbs (pow2Z_sum_le (Rat.le_trans hMr2 h415) eta64_le_pow2Z
        (k := 415) (c := 416) (by omega) (by omega) (by omega)))
      (by omega)
  have hrSubRel := fsub_exact_subnormal_relErr hrF hpF (hrNewEq ▸ hrNewF)
  rw [← hrNewEq] at hrSubRel
  refine ⟨hpF, hrNewF, ?_⟩
  have hstepTri : (f64ValRat rNewW - B.res β' i).abs ≤
      (1 + u64) * l0LeafDriftBound R j.val +
        (u64 * R.M_r + (1 + u64) * (5 * u64 * R.M_X * R.M_β + eta64)) := by
    have ht := rat_abs_add_le (f64ValRat rNewW - (f64ValRat rW - f64ValRat prodW))
      (f64ValRat rW - f64ValRat prodW - B.res β' i)
    rw [show f64ValRat rNewW - (f64ValRat rW - f64ValRat prodW) +
      (f64ValRat rW - f64ValRat prodW - B.res β' i) = f64ValRat rNewW - B.res β' i by grind] at ht
    have hm := Rat.mul_le_mul_of_nonneg_left hmidAbs (Rat.le_of_lt u64_pos)
    grind
  have hArBd : u64 * R.M_r + (1 + u64) * (5 * u64 * R.M_X * R.M_β + eta64) ≤
      8 * u64 * R.M_r + 2 * eta64 := by
    have h1u : 1 + u64 ≤ 7 / 5 := by have := u64_mul_32_le_quarter; have := u64_pos; grind
    have hm1 := Rat.mul_le_mul_of_nonneg_left hMxMbLe (Rat.le_of_lt u64_pos)
    have hm2 := rat_mul_le_mul (by have := u64_pos; grind : 0 ≤ (1 + u64) * 5)
      (Rat.mul_nonneg (Rat.le_of_lt u64_pos) (Rat.mul_nonneg R.hMX R.hMβ))
      (by grind : (1 + u64) * 5 ≤ 7) hm1
    have hm3 := Rat.mul_le_mul_of_nonneg_right (by grind : 1 + u64 ≤ 2) (Rat.le_of_lt eta64_pos)
    grind
  have hArNN : 0 ≤ 8 * u64 * R.M_r + 2 * eta64 := by
    have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 8 * u64) R.M_r_nonneg
    have := eta64_pos; grind
  have hpowGe1 := ratPow_one_add_u64_ge_one (j.val + 1)
  have hArMul := Rat.mul_le_mul_of_nonneg_right hpowGe1 hArNN
  have hcast : ((j.val + 1 : Nat) : Rat) = (j.val : Rat) + 1 := by simp [Rat.natCast_add]
  unfold l0LeafDriftBound at hstepTri ⊢
  rw [ratPow_succ, hcast]; rw [ratPow_succ] at hArMul; grind

/-- For a `fixed0` coordinate on `B_a = leafBwenProb P a`, `coordTarget` is identically `0`! -/
public theorem leaf_ccd_fixed0_target {n p : Nat} (P : L0BwenProb n p)
    (a : Fin p → NodeState) (j : Fin p) (ha0 : a j = .fixed0) (β : RVec p) :
    (leafBwenProb P a).coordTarget β j = 0 := by
  unfold BwenProblem.coordTarget ratClamp leafBwenProb
  simp only [ha0, ↓reduceIte]; split <;> grind

/-! ## 4. Full-Cycle Contraction & `K`-Sweep Suboptimality (`<= std3`) -/

public theorem leaf_approxCycle_boxFeas {n p : Nat} {B : BwenProblem n p}
    (steps : List (ApproxStep p)) {β0 : RVec p} (hβ0 : B.BoxFeas β0)
    (hstepBox : ∀ st ∈ steps, st.accepted = true →
      B.lo st.coord ≤ st.value ∧ st.value ≤ B.hi st.coord) :
    B.BoxFeas (approxCycle steps β0) := by
  induction steps generalizing β0 with
  | nil => exact hβ0
  | cons st rest ih =>
    apply ih
    · unfold applyApproxStep; split
      · rename_i ha; exact B.setCoord_boxFeas hβ0 st.coord (hstepBox st List.mem_cons_self ha)
      · exact hβ0
    · intro s hs ha; exact hstepBox s (List.mem_cons_of_mem st hs) ha

public theorem leaf_approxCycle_snoc_accepted {p : Nat} (steps : List (ApproxStep p)) (j : Fin p)
    (v : Rat) (β0 : RVec p) :
    approxCycle (steps ++ [⟨j, v, true⟩]) β0 = setCoord (approxCycle steps β0) j v := by
  rw [approxCycle_append]; rfl

public theorem leaf_finRange_take_succ {p j : Nat} (hj : j < p) :
    (List.finRange p).take (j + 1) = (List.finRange p).take j ++ [⟨j, hj⟩] := by
  have hjLen : j < (List.finRange p).length := by simp [hj]
  rw [List.take_succ_eq_append_getElem hjLen]; simp only [List.getElem_finRange]; rfl

public theorem leaf_list_split_of_snoc {α : Type} :
    ∀ {xs pre suf : List α} {xNew x : α},
      xs ++ [xNew] = pre ++ x :: suf →
      (pre = xs ∧ x = xNew ∧ suf = []) ∨
      (∃ suf', suf = suf' ++ [xNew] ∧ xs = pre ++ x :: suf')
  | xs, [], suf, xNew, x, h => by
    cases xs with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      exact Or.inl ⟨rfl, h.1.symm, h.2.symm⟩
    | cons a rest =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, hrest⟩ := h; exact Or.inr ⟨rest, hrest.symm, rfl⟩
  | xs, a :: pre, suf, xNew, x, h => by
    cases xs with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      have hlen := congrArg List.length h.2; simp at hlen
    | cons b rest =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, hrest⟩ := h
      rcases leaf_list_split_of_snoc hrest with ⟨rfl, rfl, rfl⟩ | ⟨suf', rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · exact Or.inr ⟨suf', rfl, rfl⟩

public theorem leaf_setCoord_of_getD_update {p : Nat} (betaWs : List (BitVec 64)) (j : Fin p)
    (newB : BitVec 64) (hlen : betaWs.length = p) :
    (fun k : Fin p => f64ValRat ((betaWs.set j.val newB).getD k.val 0#64)) =
      setCoord (fun k : Fin p => f64ValRat (betaWs.getD k.val 0#64)) j (f64ValRat newB) := by
  funext k; unfold setCoord
  by_cases hkj : k = j
  · subst hkj; rw [ite_eq_left rfl, getD_set_self betaWs k.val newB 0#64 (by omega)]
  · have hne : k.val ≠ j.val := fun hv => hkj (Fin.ext hv)
    rw [ite_eq_right hkj, getD_set_ne betaWs j.val k.val newB 0#64 hne]

public theorem l0LeafEpsCoord_nonneg {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (hρPos : 0 < R.ρMin) : 0 ≤ l0LeafEpsCoord R := by
  have hpNN : (0 : Rat) ≤ (p : Rat) := Rat.natCast_nonneg
  have hnNN : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
  have huNN : 0 ≤ u64 := Rat.le_of_lt u64_pos
  have heNN : 0 ≤ eta64 := Rat.le_of_lt eta64_pos
  have hδrmNN : 0 ≤ l0LeafDeltaRMax R := by
    unfold l0LeafDeltaRMax
    have h1 := Rat.mul_nonneg (Rat.mul_nonneg (by grind : 0 ≤ 24 * (p : Rat)) huNN) R.M_r_nonneg
    have h2 := Rat.mul_nonneg (by grind : 0 ≤ 12 * (p : Rat)) heNN; grind
  have hddNN : 0 ≤ l0LeafDeltaDot R := by
    unfold l0LeafDeltaDot
    have h1 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
      (by grind : 0 ≤ 2 * (n : Rat)) hnNN) huNN) R.hMX) (l0LeafMrHat_nonneg R)
    have h2 := Rat.mul_nonneg (by grind : 0 ≤ 2 * (n : Rat)) heNN; grind
  have hdrNN : 0 ≤ l0LeafDeltaDrift R := Rat.mul_nonneg (Rat.mul_nonneg hnNN R.hMX) hδrmNN
  have hδdgNN : 0 ≤ R.δ_diag := by
    unfold BwenBoxRegime.δ_diag
    have h1 := Rat.mul_nonneg (Rat.mul_nonneg (by grind : 0 ≤ 1 + u64) R.δ_col_nonneg) R.hMβ
    have h2 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg huNN hnNN)
      (ratSq_nonneg R.M_X)) R.hMβ
    grind
  have hdcNN : 0 ≤ l0LeafDeltaC R := by
    unfold l0LeafDeltaC
    have h1 := Rat.mul_nonneg (by grind : 0 ≤ 1 + u64) (by grind : 0 ≤ l0LeafDeltaDot R +
      l0LeafDeltaDrift R + R.δ_diag)
    have h2 := Rat.mul_nonneg huNN R.M_g_nonneg; grind
  unfold l0LeafEpsCoord
  have h1 := Rat.mul_nonneg (Rat.mul_nonneg (by grind : 0 ≤ 2 + u64) huNN)
    (by have := R.M_g_nonneg; grind : 0 ≤ R.M_g + l0LeafDeltaC R)
  have h2 := rat_div_nonneg (by grind : 0 ≤ (2 + u64) * u64 * (R.M_g + l0LeafDeltaC R) +
    l0LeafDeltaC R) (rat_div_pos hρPos (by decide : (0 : Rat) < 2))
  have h3 := rat_div_nonneg (Rat.mul_nonneg R.M_g_nonneg R.δ_a_nonneg)
    (rat_mul_pos (rat_div_pos hρPos (by decide : (0 : Rat) < 2)) hρPos)
  grind

/-- **Full-Cycle Leaf CCD Geometric Contraction (`<= std3`):**
Bridges a completed covering step list on `B_a = leafBwenProb P a` directly into
`B_a.obj β' - B_a.obj γ ≤ q * (B_a.obj β0 - B_a.obj γ) + l0LeafECyc R`! -/
public theorem leaf_ccd_cycle_contraction {n p : Nat} {B : BwenProblem n p} (R : BwenBoxRegime B)
    (hρPos : 0 < R.ρMin) (hcMinEq : R.cMin = R.ρMin)
    {steps : List (ApproxStep p)} (hcoords : steps.map ApproxStep.coord = List.finRange p)
    (hacc : ∀ st ∈ steps, st.accepted = true)
    {β0 : RVec p} (hβ0 : B.BoxFeas β0)
    (hstepBox : ∀ st ∈ steps, B.lo st.coord ≤ st.value ∧ st.value ≤ B.hi st.coord)
    (hstepErr : ∀ pre st suf, steps = pre ++ st :: suf →
      (st.value - B.coordTarget (approxCycle pre β0) st.coord).abs ≤ l0LeafEpsCoord R) :
    let β' := approxCycle steps β0
    B.BoxFeas β' ∧
    ∀ γ : RVec p, B.BoxFeas γ →
      B.obj β' - B.obj γ ≤ bwenCycleFactorQ p R.ρMin R.L * (B.obj β0 - B.obj γ) + l0LeafECyc R := by
  intro β'
  have hlen : steps.length = p := by
    have := congrArg List.length hcoords; simp at this; exact this
  have hnodup : (steps.map ApproxStep.coord).Nodup := by
    rw [hcoords]; exact List.nodup_finRange p
  have hfinalBox : B.BoxFeas β' :=
    leaf_approxCycle_boxFeas steps hβ0 (fun st hst _ => hstepBox st hst)
  refine ⟨hfinalBox, fun γ hγ => ?_⟩
  let before : Fin p → RVec p := fun j => approxCycle (steps.take j.val) β0
  have hsplit_j : ∀ j : Fin p,
      steps = steps.take j.val ++ steps[j.val]'(by omega) :: steps.drop (j.val + 1) ∧
      (steps[j.val]'(by omega)).coord = j := by
    intro j
    have hj : j.val < steps.length := by omega
    refine ⟨by rw [← List.drop_eq_getElem_cons hj, List.take_append_drop], ?_⟩
    have hmap := congrArg (fun l => l[j.val]?) hcoords
    rw [List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some,
      List.getElem?_eq_getElem (by simp [j.isLt]), List.getElem_finRange] at hmap
    exact Option.some.inj hmap
  have hbefore : ∀ j : Fin p, ∃ pre suf st, steps = pre ++ st :: suf ∧ st.coord = j ∧
      before j = approxCycle pre β0 := fun j =>
    ⟨steps.take j.val, steps.drop (j.val + 1), steps[j.val]'(by omega),
      (hsplit_j j).1, (hsplit_j j).2, rfl⟩
  have hcover : ∀ j : Fin p, ∃ pre suf st, steps = pre ++ st :: suf ∧ st.coord = j := fun j =>
    let ⟨pre, suf, st, hs, hc, _⟩ := hbefore j; ⟨pre, suf, st, hs, hc⟩
  let w : RVec p := fun j => B.coordTarget (before j) j
  have hwBox : B.BoxFeas w := fun j => B.coordTarget_boxFeas (before j) j
  have hepsNN := l0LeafEpsCoord_nonneg R hρPos
  have hfinal_sub_w : ∀ j : Fin p, (β' j - w j).abs ≤ l0LeafEpsCoord R := by
    intro j
    have ⟨hsp, hcj⟩ := hsplit_j j
    let pre := steps.take j.val
    let st := steps[j.val]'(by omega)
    let suf := steps.drop (j.val + 1)
    have htail_nodup : ((st :: suf).map ApproxStep.coord).Nodup := by
      rw [hsp, List.map_append] at hnodup; exact (List.nodup_append.mp hnodup).2.1
    simp only [List.map_cons, List.nodup_cons] at htail_nodup
    have hstAcc : st.accepted = true := hacc st (List.getElem_mem (by omega))
    have hβ'j : β' j = st.value := by
      dsimp only [β']; rw [hsp, approxCycle_append]
      change approxCycle suf (applyApproxStep (before j) st) j = st.value
      rw [approxCycle_apply_of_not_mem (hcj ▸ htail_nodup.1)]
      unfold applyApproxStep; rw [ite_eq_left hstAcc]
      unfold setCoord; rw [hcj, ite_eq_left rfl]
    rw [hβ'j]; have herr := hstepErr pre st suf hsp; rwa [hcj] at herr
  have hΔ2 : normSq (vecSub β' w) ≤ l0LeafDelta2 R := by
    unfold normSq vecSub l0LeafDelta2
    rw [← finSum_const (n := p)]
    refine finSum_le fun j => rat_sq_le_sq_of_abs_le ?_
    rw [rat_abs_eq (l0LeafEpsCoord R)]; simp [hepsNN, hfinal_sub_w j]
  have hEw : B.obj β' - B.obj w ≤ l0LeafEw R :=
    B.obj_sub_le_of_coord_err R.hMX R.hMy R.hMβ R.hMlam R.hMρ hepsNN
      R.hX R.hy R.hlamNN R.hlam R.hrhoHi (fun j => R.boxFeas_abs_le hwBox j) hfinal_sub_w
  have hstepObj : ∀ pre st suf, steps = pre ++ st :: suf → st.accepted = true →
      B.obj (setCoord (approxCycle pre β0) st.coord st.value) -
      B.obj (setCoord (approxCycle pre β0) st.coord (B.coordTarget (approxCycle pre β0) st.coord)) ≤
        l0LeafEStep R := by
    intro pre st suf hsp _
    have hpreBox : B.BoxFeas (approxCycle pre β0) :=
      leaf_approxCycle_boxFeas pre hβ0 (fun s hs _ => hstepBox s (by rw [hsp]; simp [hs]))
    have htBox : (B.coordTarget (approxCycle pre β0) st.coord).abs ≤ R.M_β :=
      R.boxFeas_abs_le (fun k => B.coordTarget_boxFeas (approxCycle pre β0) k) st.coord
    exact B.coord_obj_lipschitz_excess R.hMX R.hMy R.hMβ R.hMρ hepsNN
      R.hX R.hy R.hlamNN R.hlam R.hrhoHi (fun k => R.boxFeas_abs_le hpreBox k)
      st.coord htBox (hstepErr pre st suf hsp)
  have hEStepNN : 0 ≤ l0LeafEStep R := by
    unfold l0LeafEStep
    have h1 := Rat.mul_nonneg (rat_div_nonneg R.c_max_nonneg (by decide : (0 : Rat) < 2))
      (ratSq_nonneg (l0LeafEpsCoord R))
    have h2 := Rat.mul_nonneg R.G_1_nonneg hepsNN; grind
  have hPath : actualStepSq steps β0 ≤ (4 / R.ρMin) * (B.obj β0 - B.obj β') + l0LeafEPath R := by
    have hp := B.actualStepSq_le_of_step_slack hρPos (hcMinEq ▸ R.hcurvLo) hEStepNN steps β0 hβ0
      (fun st hst _ => hstepBox st hst) (fun pre st suf hsp _ => hstepErr pre st suf hsp) hstepObj
    rwa [hlen] at hp
  have hcon := B.perturbed_ccd_cycle_contraction hρPos R.hrhoLo R.hLip hnodup hcover hγ
    before hbefore hEw hPath
  dsimp only at hcon
  let c := (4 * (p : Rat) * ratSq R.L) / ratSq R.ρMin
  have hcNN : 0 ≤ c := rat_div_nonneg
    (Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := p); grind) (ratSq_nonneg R.L))
    (rat_mul_pos hρPos hρPos)
  have h1cPos : 0 < 1 + c := by grind
  have hcoefNN : 0 ≤ (p : Rat) * ratSq R.L / R.ρMin :=
    rat_div_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := p)) (ratSq_nonneg R.L)) hρPos
  have hnumLe :
      l0LeafEw R + ((p : Rat) * ratSq R.L / R.ρMin) * (l0LeafEPath R + 4 * normSq (vecSub β' w)) ≤
      l0LeafEw R + ((p : Rat) * ratSq R.L / R.ρMin) * (l0LeafEPath R + 4 * l0LeafDelta2 R) := by
    have hm := Rat.mul_le_mul_of_nonneg_left
      (by grind : l0LeafEPath R + 4 * normSq (vecSub β' w) ≤ l0LeafEPath R + 4 * l0LeafDelta2 R)
      hcoefNN
    grind
  have hEcycLe := rat_div_le_div_of_nonneg_right hnumLe h1cPos
  unfold bwenCycleFactorQ l0LeafECyc bwenCycleRatioC
  dsimp only [β', w, c] at hcon hEcycLe ⊢; grind

/-- Geometric induction step across sweeps of `bwen_l0_vsolv_leaf_ccd`. -/
public theorem leaf_ccd_geom_step {p : Nat} {ρMin L H0 E d0 d1 : Rat} {k : Nat}
    (hρPos : 0 < ρMin) (hPrev : d0 ≤ ratPow (bwenCycleFactorQ p ρMin L) k * H0 +
      E / (1 - bwenCycleFactorQ p ρMin L))
    (hStep : d1 ≤ bwenCycleFactorQ p ρMin L * d0 + E) :
    d1 ≤ ratPow (bwenCycleFactorQ p ρMin L) (k + 1) * H0 +
      E / (1 - bwenCycleFactorQ p ρMin L) := by
  let c := bwenCycleRatioC p ρMin L
  have hcNN : 0 ≤ c := rat_div_nonneg
    (Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := p); grind) (ratSq_nonneg L))
    (rat_mul_pos hρPos hρPos)
  have h1cPos : 0 < 1 + c := by grind
  let q := bwenCycleFactorQ p ρMin L
  have hqNN : 0 ≤ q := rat_div_nonneg hcNN h1cPos
  have hqLt1 : q < 1 := by
    dsimp only [q, bwenCycleFactorQ]
    have hd := rat_div_le_div_of_nonneg_right (show c ≤ 1 + c by grind) h1cPos
    have hne : c / (1 + c) ≠ 1 := fun h => by have := congrArg (· * (1 + c)) h; grind
    have h1 : (1 + c) / (1 + c) = 1 := by grind
    rw [h1] at hd; grind
  have hm := Rat.mul_le_mul_of_nonneg_left hPrev hqNN
  have h1qNe : 1 - q ≠ 0 := by grind
  have hident : q * (E / (1 - q)) + E = E / (1 - q) := by grind
  rw [ratPow_succ]
  dsimp only [q] at hm hident ⊢; grind

#assert_std3 rn_dot_step
#assert_std3 rn_dot_finish
#assert_std3 rn_refresh_step
#assert_std3 rn_refresh_skip
#assert_std3 rn_refresh_finish
#assert_std3 l0LeafDriftBound_le_max
#assert_std3 leaf_ccd_coord_curv_g_prox
#assert_std3 leaf_ccd_res_update_step
#assert_std3 leaf_ccd_cycle_contraction
#assert_std3 leaf_ccd_geom_step

end LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafCcdMath
