/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
import LeanQbe.T.Examples.NumOpt.Proofs.SolverHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Solver.BlasKernels`: Verified WP Proofs for VerifiedSolver BLAS Kernels

Verifies the three core BLAS & residual kernels of `bwen_verified_solver.h` (`<= std3`):
1. `bwen_vsolv_dot_wp`: 4-way unrolled + tree-combined + tail FMA dot product supporting both
   aliased (`aPtr = bPtr`) and disjoint read-only inputs, with no-overflow finiteness,
   `2 * n * u64 * absDot + 2 * n * eta64` error bound, and nonnegativity preservation.
2. `bwen_vsolv_axpy_wp`: 4-way unrolled + tail FMA AXPY `dst[i] = fma(scale, src[i], dst[i])`.
3. `bwen_vsolv_refresh_residual_wp`: sparse-aware residual refresh `r = y - X * beta` calling
   `bwen_vsolv_axpy`, with per-row sequential FMA no-overflow finiteness and
   `2 * p * u64 * Mr + 2 * p * eta64` error bound.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Solver.BlasKernels

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Src.VerifiedSolver
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverHelpers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
open Float.Model

/-! ## 1. Pure Math & FMA Error-Propagation Helpers -/

private def rangeFold (f : Nat → Rat) (k : Nat) : Rat :=
  (List.range k).foldl (fun acc i => acc + f i) 0

private theorem rangeFold_zero (f : Nat → Rat) : rangeFold f 0 = 0 := rfl

private theorem rangeFold_succ (f : Nat → Rat) (k : Nat) :
    rangeFold f (k + 1) = rangeFold f k + f k := by
  unfold rangeFold; rw [List.range_succ, List.foldl_append]; simp

private theorem rangeFold_nonneg {f : Nat → Rat} (hf : ∀ i, 0 ≤ f i) :
    ∀ k : Nat, 0 ≤ rangeFold f k
  | 0 => by rw [rangeFold_zero]; decide
  | k + 1 => by
    rw [rangeFold_succ]; have := rangeFold_nonneg hf k; have := hf k; grind

private theorem rangeFold_abs_le (f : Nat → Rat) :
    ∀ k : Nat,
      0 ≤ rangeFold (fun i => (f i).abs) k ∧
      (rangeFold f k).abs ≤ rangeFold (fun i => (f i).abs) k
  | 0 => by rw [rangeFold_zero, rangeFold_zero]; decide
  | k + 1 => by
    obtain ⟨hnn, habs⟩ := rangeFold_abs_le f k
    rw [rangeFold_succ, rangeFold_succ]
    have h1 := rat_abs_nonneg (f k)
    have h2 := rat_abs_add_le (rangeFold f k) (f k)
    exact ⟨by grind, by grind⟩

private theorem rangeFold_mono_nonneg {f : Nat → Rat} (hf : ∀ i, 0 ≤ f i) :
    ∀ {a b : Nat}, a ≤ b → rangeFold f a ≤ rangeFold f b := by
  intro a b hab
  induction hab with
  | refl => exact Rat.le_refl
  | @step m _ ih =>
    rw [rangeFold_succ]; have := hf m; grind

private theorem rangeFold_four_lanes (f : Nat → Rat) :
    ∀ q : Nat,
      rangeFold f (4 * q) =
        (rangeFold (fun k => f (4 * k)) q + rangeFold (fun k => f (4 * k + 1)) q) +
        (rangeFold (fun k => f (4 * k + 2)) q + rangeFold (fun k => f (4 * k + 3)) q)
  | 0 => by simp only [Nat.mul_zero, rangeFold_zero]; grind
  | q + 1 => by
    have h4 : 4 * (q + 1) = 4 * q + 4 := by omega
    rw [h4,
      show 4 * q + 4 = (4 * q + 3) + 1 by omega, rangeFold_succ,
      show 4 * q + 3 = (4 * q + 2) + 1 by omega, rangeFold_succ,
      show 4 * q + 2 = (4 * q + 1) + 1 by omega, rangeFold_succ,
      rangeFold_succ, rangeFold_four_lanes f q,
      rangeFold_succ (fun k => f (4 * k)) q,
      rangeFold_succ (fun k => f (4 * k + 1)) q,
      rangeFold_succ (fun k => f (4 * k + 2)) q,
      rangeFold_succ (fun k => f (4 * k + 3)) q]
    grind

private theorem rangeFold_lane_le_full {f : Nat → Rat} (hf : ∀ i, 0 ≤ f i)
    {q n l : Nat} (hl : l < 4) (hq : 4 * q ≤ n) :
    rangeFold (fun k => f (4 * k + l)) q ≤ rangeFold f n := by
  have h4 := rangeFold_four_lanes f q
  have hle := rangeFold_mono_nonneg hf hq
  have h0 := rangeFold_nonneg (fun k => hf (4 * k)) q
  have h1 := rangeFold_nonneg (fun k => hf (4 * k + 1)) q
  have h2 := rangeFold_nonneg (fun k => hf (4 * k + 2)) q
  have h3 := rangeFold_nonneg (fun k => hf (4 * k + 3)) q
  have hlCases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases hlCases with rfl | rfl | rfl | rfl <;> grind

private theorem ratPow_one_add_u64_ge_one (d : Nat) : 1 ≤ ratPow (1 + u64) d := by
  have h := ratPow_mono_of_ge_one (by have := u64_pos; grind : 1 ≤ 1 + u64) (Nat.zero_le d)
  rwa [ratPow_zero] at h

private theorem fmaEtaCoeff_le_succ {u : Rat} (hu : 0 ≤ u) (k : Nat) :
    fmaEtaCoeff u k ≤ fmaEtaCoeff u (k + 1) := by
  change fmaEtaCoeff u k ≤ (1 + u) * fmaEtaCoeff u k + 1
  have hnn := fmaEtaCoeff_nonneg hu k
  have hm := Rat.mul_nonneg hu hnn
  grind

private theorem fma_acc_step {aBit bBit sOld sNew : BitVec 64}
    {E0 A0 c0 bound : Rat} {d0 n : Nat}
    (hn : n ≤ bwenMaxDim) (hd : d0 ≤ n)
    (hc0_le : c0 ≤ 2 * (n : Rat))
    (haF : f64IsFinite aBit = true) (hbF : f64IsFinite bBit = true)
    (hsOldF : f64IsFinite sOld = true)
    (hA0 : 0 ≤ A0) (hE0 : E0.abs ≤ A0)
    (hPrev : (f64ValRat sOld - E0).abs ≤ (ratPow (1 + u64) d0 - 1) * A0 + c0 * eta64)
    (hA1_le : A0 + (f64ValRat aBit * f64ValRat bBit).abs ≤ bound)
    (hBound : 2 * bound + 2 * (n : Rat) * eta64 < pow2Z 900)
    (hRel : floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d aBit) (unpackFloat .d bBit) (unpackFloat .d sOld)) sNew) :
    sNew = f64Fma aBit bBit sOld ∧
    f64IsFinite sNew = true ∧
    (f64ValRat sNew - (E0 + f64ValRat aBit * f64ValRat bBit)).abs ≤
      (ratPow (1 + u64) (d0 + 1) - 1) * (A0 + (f64ValRat aBit * f64ValRat bBit).abs) +
      ((1 + u64) * c0 + 1) * eta64 ∧
    (0 ≤ f64ValRat aBit * f64ValRat bBit → 0 ≤ f64ValRat sOld → 0 ≤ f64ValRat sNew) := by
  obtain ⟨hNotNan, hNO⟩ := ffma_nearestOrOverflow haF hbF hsOldF
  have hEq : sNew = f64Fma aBit bBit sOld := floatResultRel_eq_pack_of_res_not_nan hRel hNotNan
  have hd21 : d0 ≤ 2 ^ 21 := by unfold bwenMaxDim at hn; omega
  have hpow2 : ratPow (1 + u64) d0 ≤ 2 := ratPow_one_add_u64_le_two hd21
  have hpow1 : 1 ≤ ratPow (1 + u64) d0 := ratPow_one_add_u64_ge_one d0
  have hsAbs : (f64ValRat sOld).abs ≤ ratPow (1 + u64) d0 * A0 + c0 * eta64 := by
    have h1 := rat_abs_add_le (f64ValRat sOld - E0) E0
    rw [show f64ValRat sOld - E0 + E0 = f64ValRat sOld by grind] at h1; grind
  have hxAbs : (f64ValRat aBit * f64ValRat bBit + f64ValRat sOld).abs < f64ValRat ivMaxFinP := by
    have h1 := rat_abs_add_le (f64ValRat aBit * f64ValRat bBit) (f64ValRat sOld)
    have h2 := Rat.mul_le_mul_of_nonneg_right hpow1
      (rat_abs_nonneg (f64ValRat aBit * f64ValRat bBit))
    have hA1_nn : 0 ≤ A0 + (f64ValRat aBit * f64ValRat bBit).abs := by
      have := rat_abs_nonneg (f64ValRat aBit * f64ValRat bBit); grind
    have h3 := Rat.mul_le_mul_of_nonneg_right hpow2 hA1_nn
    have h4 := Rat.mul_le_mul_of_nonneg_right hc0_le (Rat.le_of_lt eta64_pos)
    have h5 := pow2Z_900_lt_maxFinP
    grind
  have hFin : f64IsFinite sNew = true :=
    hEq ▸ f64IsFinite_of_nearestOrOverflow_lt hNO hxAbs
  have hMix := ffma_mixedRnErr haF hbF hsOldF (hEq ▸ hFin)
  have hErr := fmaStep_err (Rat.le_of_lt u64_pos) (Rat.le_of_lt eta64_pos) hA0 hE0 hPrev
    (hEq ▸ hMix)
  refine ⟨hEq, hFin, hErr, fun h1 h2 => ?_⟩
  rw [hEq]
  exact ffma_nonneg_of_nonneg haF hbF hsOldF (hEq ▸ hFin) (by grind)

private theorem fadd_acc_combine {sL sR sNew : BitVec 64}
    {EL ER AL AR cL cR bound : Rat} {d n : Nat}
    (hn : n ≤ bwenMaxDim) (hd : d ≤ n)
    (hAL : 0 ≤ AL) (hAR : 0 ≤ AR) (hEL : EL.abs ≤ AL) (hER : ER.abs ≤ AR)
    (hcSum : cL + cR ≤ 2 * (n : Rat))
    (hsLF : f64IsFinite sL = true) (hsRF : f64IsFinite sR = true)
    (hL : (f64ValRat sL - EL).abs ≤ (ratPow (1 + u64) d - 1) * AL + cL * eta64)
    (hR : (f64ValRat sR - ER).abs ≤ (ratPow (1 + u64) d - 1) * AR + cR * eta64)
    (hABound : AL + AR ≤ bound)
    (hBound : 2 * bound + 2 * (n : Rat) * eta64 < pow2Z 900)
    (hRel : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d sL) (unpackFloat .d sR)) sNew) :
    sNew = f64Add sL sR ∧
    f64IsFinite sNew = true ∧
    (f64ValRat sNew - (EL + ER)).abs ≤
      (ratPow (1 + u64) (d + 1) - 1) * (AL + AR) + (1 + u64) * (cL + cR) * eta64 ∧
    (0 ≤ f64ValRat sL → 0 ≤ f64ValRat sR → 0 ≤ f64ValRat sNew) := by
  obtain ⟨hNotNan, hNO⟩ := fadd_nearestOrOverflow hsLF hsRF
  have hEq : sNew = f64Add sL sR := floatResultRel_eq_pack_of_res_not_nan hRel hNotNan
  have hd21 : d ≤ 2 ^ 21 := by unfold bwenMaxDim at hn; omega
  have hpow2 : ratPow (1 + u64) d ≤ 2 := ratPow_one_add_u64_le_two hd21
  have hsLAbs : (f64ValRat sL).abs ≤ ratPow (1 + u64) d * AL + cL * eta64 := by
    have h1 := rat_abs_add_le (f64ValRat sL - EL) EL
    rw [show f64ValRat sL - EL + EL = f64ValRat sL by grind] at h1; grind
  have hsRAbs : (f64ValRat sR).abs ≤ ratPow (1 + u64) d * AR + cR * eta64 := by
    have h1 := rat_abs_add_le (f64ValRat sR - ER) ER
    rw [show f64ValRat sR - ER + ER = f64ValRat sR by grind] at h1; grind
  have hxAbs : (f64ValRat sL + f64ValRat sR).abs < f64ValRat ivMaxFinP := by
    have h1 := rat_abs_add_le (f64ValRat sL) (f64ValRat sR)
    have h2 := Rat.mul_le_mul_of_nonneg_right hpow2 (by grind : 0 ≤ AL + AR)
    have h3 := Rat.mul_le_mul_of_nonneg_right hcSum (Rat.le_of_lt eta64_pos)
    have h4 := pow2Z_900_lt_maxFinP
    grind
  have hFin : f64IsFinite sNew = true :=
    hEq ▸ f64IsFinite_of_nearestOrOverflow_lt hNO hxAbs
  have hRelErr := fadd_exact_subnormal_relErr hsLF hsRF (hEq ▸ hFin)
  have hComb := fmaAdd_combine_err (Rat.le_of_lt u64_pos) (Rat.le_of_lt eta64_pos)
    hAL hAR hEL hER hL hR (hEq ▸ hRelErr)
  rw [Nat.max_self] at hComb
  refine ⟨hEq, hFin, hComb, fun h1 h2 => ?_⟩
  rw [hEq]
  exact fadd_nonneg_of_nonneg hsLF hsRF (hEq ▸ hFin) h1 h2

private theorem bv64_measure_sub1 {x : BitVec 64} {n : Nat}
    (hlt : x.toNat < n) (hn : n < 2 ^ 64) :
    (x + 1).toNat = x.toNat + 1 ∧ (x + 1).toNat ≤ n ∧ n - (x + 1).toNat < n - x.toNat := by
  have h1 := bv64_add1_toNat x (by omega)
  exact ⟨h1, by rw [h1]; omega, by rw [h1]; omega⟩

private theorem bv64_measure_sub4 {x : BitVec 64} {n : Nat}
    (hlt : x.toNat < n - n % 4) (hmod : x.toNat % 4 = 0) (hn : n < 2 ^ 64) :
    (x + 4).toNat = x.toNat + 4 ∧ x.toNat + 3 < n ∧
    (n - n % 4) - (x + 4).toNat < (n - n % 4) - x.toNat ∧
    (x + 4).toNat ≤ n - n % 4 ∧ (x + 4).toNat % 4 = 0 := by
  have h4 := bv64_add_toNat x 4 (by change x.toNat + 4 < 2 ^ 64; omega)
  have h4c : (4 : BitVec 64).toNat = 4 := rfl
  rw [h4c] at h4
  exact ⟨h4, by omega, by rw [h4]; omega, by rw [h4]; omega, by rw [h4]; omega⟩

/-! ## 2. `bwen_vsolv_dot_wp` -/

private def dotTerm (as bs : List (BitVec 64)) (idx : Nat) : Rat :=
  f64ValRat (as.getD idx 0#64) * f64ValRat (bs.getD idx 0#64)

private def DotGood (as bs : List (BitVec 64)) (n : Nat) : Prop :=
  n ≤ bwenMaxDim ∧
  (∀ i : Fin n,
    f64IsFinite (as.getD i.val 0#64) = true ∧ f64IsFinite (bs.getD i.val 0#64) = true) ∧
  2 * finSum (fun i : Fin n => (dotTerm as bs i.val).abs) +
    2 * (n : Rat) * eta64 < pow2Z 900

private theorem dotGood_absDot_eq {as bs : List (BitVec 64)} {n : Nat} :
    finSum (fun i : Fin n => (dotTerm as bs i.val).abs) =
      rangeFold (fun k => (dotTerm as bs k).abs) n :=
  finSum_eq_foldl_range _ _ (fun _ => rfl)

private def vsolvDotLoop4Inv (as bs : List (BitVec 64)) (n n4 : Nat)
    (s0 s1 s2 s3 i : BitVec 64) : Prop :=
  i.toNat ≤ n4 ∧ i.toNat % 4 = 0 ∧
  let q := i.toNat / 4
  (q = 0 → s0 = 0#64 ∧ s1 = 0#64 ∧ s2 = 0#64 ∧ s3 = 0#64) ∧
  (DotGood as bs n →
    let f := dotTerm as bs
    let E (l : Nat) := rangeFold (fun k => f (4 * k + l)) q
    let A (l : Nat) := rangeFold (fun k => (f (4 * k + l)).abs) q
    f64IsFinite s0 = true ∧ f64IsFinite s1 = true ∧
    f64IsFinite s2 = true ∧ f64IsFinite s3 = true ∧
    (f64ValRat s0 - E 0).abs ≤ (ratPow (1 + u64) q - 1) * A 0 + fmaEtaCoeff u64 q * eta64 ∧
    (f64ValRat s1 - E 1).abs ≤ (ratPow (1 + u64) q - 1) * A 1 + fmaEtaCoeff u64 q * eta64 ∧
    (f64ValRat s2 - E 2).abs ≤ (ratPow (1 + u64) q - 1) * A 2 + fmaEtaCoeff u64 q * eta64 ∧
    (f64ValRat s3 - E 3).abs ≤ (ratPow (1 + u64) q - 1) * A 3 + fmaEtaCoeff u64 q * eta64 ∧
    ((∀ idx : Fin n, 0 ≤ f idx.val) →
      0 ≤ f64ValRat s0 ∧ 0 ≤ f64ValRat s1 ∧ 0 ≤ f64ValRat s2 ∧ 0 ≤ f64ValRat s3))

private def vsolvDotTailInv (as bs : List (BitVec 64)) (n : Nat)
    (s j : BitVec 64) : Prop :=
  j.toNat ≤ n ∧
  (DotGood as bs n →
    let f := dotTerm as bs
    let E := rangeFold f j.toNat
    let A := rangeFold (fun k => (f k).abs) j.toNat
    f64IsFinite s = true ∧
    (∃ (d : Nat) (c : Rat),
      d ≤ j.toNat ∧ 0 ≤ c ∧ c ≤ (j.toNat : Rat) * ratPow (1 + u64) d ∧
      (f64ValRat s - E).abs ≤ (ratPow (1 + u64) d - 1) * A + c * eta64) ∧
    ((∀ idx : Fin n, 0 ≤ f idx.val) → 0 ≤ f64ValRat s))

private theorem vsolvDot_lane_step {as bs : List (BitVec 64)} {n q l : Nat}
    {sOld sNew : BitVec 64}
    (hl : l < 4) (hq : 4 * (q + 1) ≤ n) (hGood : DotGood as bs n)
    (hsOldF : f64IsFinite sOld = true)
    (hPrev : (f64ValRat sOld - rangeFold (fun k => dotTerm as bs (4 * k + l)) q).abs ≤
      (ratPow (1 + u64) q - 1) * rangeFold (fun k => (dotTerm as bs (4 * k + l)).abs) q +
      fmaEtaCoeff u64 q * eta64)
    (hRel : floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d (as.getD (4 * q + l) 0#64))
      (unpackFloat .d (bs.getD (4 * q + l) 0#64))
      (unpackFloat .d sOld)) sNew) :
    f64IsFinite sNew = true ∧
    (f64ValRat sNew - rangeFold (fun k => dotTerm as bs (4 * k + l)) (q + 1)).abs ≤
      (ratPow (1 + u64) (q + 1) - 1) *
        rangeFold (fun k => (dotTerm as bs (4 * k + l)).abs) (q + 1) +
      fmaEtaCoeff u64 (q + 1) * eta64 ∧
    ((∀ idx : Fin n, 0 ≤ dotTerm as bs idx.val) →
      0 ≤ f64ValRat sOld → 0 ≤ f64ValRat sNew) := by
  rcases hGood with ⟨hnM, hFinAll, hBd⟩
  rw [dotGood_absDot_eq] at hBd
  have hidx : 4 * q + l < n := by omega
  have hFinIdx := hFinAll ⟨4 * q + l, hidx⟩
  have hEA := rangeFold_abs_le (fun k => dotTerm as bs (4 * k + l)) q
  have hcLe : fmaEtaCoeff u64 q ≤ 2 * (n : Rat) := by
    have hq21 : q ≤ 2 ^ 21 := by unfold bwenMaxDim at hnM; omega
    have h1 := fmaEtaCoeff_u64_le_two_mul hq21
    have h2 : (q : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr (by omega)
    grind
  have hA1Le : rangeFold (fun k => (dotTerm as bs (4 * k + l)).abs) q +
      (f64ValRat (as.getD (4 * q + l) 0#64) * f64ValRat (bs.getD (4 * q + l) 0#64)).abs ≤
      rangeFold (fun k => (dotTerm as bs k).abs) n := by
    have heq : rangeFold (fun k => (dotTerm as bs (4 * k + l)).abs) (q + 1) =
        rangeFold (fun k => (dotTerm as bs (4 * k + l)).abs) q +
          (f64ValRat (as.getD (4 * q + l) 0#64) * f64ValRat (bs.getD (4 * q + l) 0#64)).abs :=
      rangeFold_succ (fun k => (dotTerm as bs (4 * k + l)).abs) q
    rw [← heq]
    exact rangeFold_lane_le_full (fun k => rat_abs_nonneg (dotTerm as bs k)) hl hq
  have hSt := fma_acc_step hnM (by omega) hcLe hFinIdx.1 hFinIdx.2 hsOldF
    hEA.1 hEA.2 hPrev hA1Le hBd hRel
  rw [rangeFold_succ (fun k => dotTerm as bs (4 * k + l)) q,
    rangeFold_succ (fun k => (dotTerm as bs (4 * k + l)).abs) q]
  refine ⟨hSt.2.1, hSt.2.2.1, fun hNN hsNN => hSt.2.2.2 (hNN ⟨4 * q + l, hidx⟩) hsNN⟩

private theorem vsolvDot_combine_tree {as bs : List (BitVec 64)} {n n4 : Nat}
    {s0 s1 s2 s3 s01 s23 s i : BitVec 64}
    (hn4 : n4 = n - n % 4) (hiEq : i.toNat = n4)
    (hInv : vsolvDotLoop4Inv as bs n n4 s0 s1 s2 s3 i)
    (hs01 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d s0) (unpackFloat .d s1)) s01)
    (hs23 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d s2) (unpackFloat .d s3)) s23)
    (hs : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d s01) (unpackFloat .d s23)) s) :
    vsolvDotTailInv as bs n s i := by
  rcases hInv with ⟨hiLe, hiMod4, hq0, hGoodImp⟩
  refine ⟨by omega, fun hGood => ?_⟩
  let q := i.toNat / 4
  have h4q : i.toNat = 4 * q := by omega
  rcases Nat.eq_zero_or_pos q with hqZ | hqPos
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := hq0 hqZ
    have hadd0 : (UnpackedFloat.add .binary64 (unpackFloat .d 0#64)
        (unpackFloat .d 0#64)).isNaN = false := rfl
    have hz : f64Add 0#64 0#64 = 0#64 := by decide
    have h1 : s01 = 0#64 := (floatResultRel_eq_pack_of_res_not_nan hs01 hadd0).trans hz
    have h2 : s23 = 0#64 := (floatResultRel_eq_pack_of_res_not_nan hs23 hadd0).trans hz
    rw [h1, h2] at hs
    have h3 : s = 0#64 := (floatResultRel_eq_pack_of_res_not_nan hs hadd0).trans hz
    subst h3
    have hi0 : i.toNat = 0 := by omega
    refine ⟨f64IsFinite_zero, ⟨0, 0, Nat.zero_le _, by decide, by rw [ratPow_zero]; grind, ?_⟩,
      fun _ => by rw [f64ValRat_zero]; decide⟩
    rw [hi0, rangeFold_zero, rangeFold_zero, f64ValRat_zero, ratPow_zero]
    rw [show (0 : Rat) - 0 = 0 by grind, show (0 : Rat).abs = 0 by decide]; grind
  · obtain ⟨hs0F, hs1F, hs2F, hs3F, hE0, hE1, hE2, hE3, hNN4⟩ := hGoodImp hGood
    rcases hGood with ⟨hnM, _, hBd⟩
    rw [dotGood_absDot_eq] at hBd
    let f := dotTerm as bs
    have hb0 := rangeFold_abs_le (fun k => f (4 * k)) q
    have hb1 := rangeFold_abs_le (fun k => f (4 * k + 1)) q
    have hb2 := rangeFold_abs_le (fun k => f (4 * k + 2)) q
    have hb3 := rangeFold_abs_le (fun k => f (4 * k + 3)) q
    have hS4 := rangeFold_four_lanes f q
    have hA4 := rangeFold_four_lanes (fun k => (f k).abs) q
    have hA4Le : rangeFold (fun k => (f k).abs) (4 * q) ≤ rangeFold (fun k => (f k).abs) n :=
      rangeFold_mono_nonneg (fun k => rat_abs_nonneg (f k)) (by omega)
    have hq21 : q ≤ 2 ^ 21 := by unfold bwenMaxDim at hnM; omega
    have hq1_21 : q + 1 ≤ 2 ^ 21 := by unfold bwenMaxDim at hnM; omega
    have hcQ_nn : 0 ≤ fmaEtaCoeff u64 q := fmaEtaCoeff_nonneg (Rat.le_of_lt u64_pos) q
    have hcQ_le : fmaEtaCoeff u64 q ≤ (q : Rat) * ratPow (1 + u64) q :=
      fmaEtaCoeff_le (Rat.le_of_lt u64_pos) q
    have hpowQ2 : ratPow (1 + u64) q ≤ 2 := ratPow_one_add_u64_le_two hq21
    have hpowQ1_2 : ratPow (1 + u64) (q + 1) ≤ 2 := ratPow_one_add_u64_le_two hq1_21
    have h2cQ : fmaEtaCoeff u64 q + fmaEtaCoeff u64 q ≤ 2 * (n : Rat) := by
      have h1 := Rat.mul_le_mul_of_nonneg_left hpowQ2 (Rat.natCast_nonneg (a := q))
      have h2 : (4 * q : Rat) ≤ (n : Rat) := by
        have := Rat.natCast_le_natCast.mpr (show 4 * q ≤ n by omega)
        rwa [Rat.natCast_mul] at this
      grind
    have hC01 := fadd_acc_combine hnM (by omega) hb0.1 hb1.1 hb0.2 hb1.2 h2cQ
      hs0F hs1F hE0 hE1 (by rw [hA4] at hA4Le; grind) hBd hs01
    have hC23 := fadd_acc_combine hnM (by omega) hb2.1 hb3.1 hb2.2 hb3.2 h2cQ
      hs2F hs3F hE2 hE3 (by rw [hA4] at hA4Le; grind) hBd hs23
    have h4cQ : (1 + u64) * (fmaEtaCoeff u64 q + fmaEtaCoeff u64 q) +
        (1 + u64) * (fmaEtaCoeff u64 q + fmaEtaCoeff u64 q) ≤ 2 * (n : Rat) := by
      have h1 := Rat.mul_le_mul_of_nonneg_left hcQ_le (by have := u64_pos; grind : 0 ≤ 1 + u64)
      have h2 : (1 + u64) * ((q : Rat) * ratPow (1 + u64) q) =
          (q : Rat) * ratPow (1 + u64) (q + 1) := by rw [ratPow_succ]; grind
      have h3 := Rat.mul_le_mul_of_nonneg_left hpowQ1_2 (Rat.natCast_nonneg (a := q))
      have h4 : (4 * q : Rat) ≤ (n : Rat) := by
        have := Rat.natCast_le_natCast.mpr (show 4 * q ≤ n by omega)
        rwa [Rat.natCast_mul] at this
      grind
    have hCAll := fadd_acc_combine hnM (by omega)
      (by grind) (by grind)
      (Rat.le_trans (rat_abs_add_le _ _) (by grind))
      (Rat.le_trans (rat_abs_add_le _ _) (by grind))
      h4cQ hC01.2.1 hC23.2.1 hC01.2.2.1 hC23.2.2.1
      (by rw [← hA4]; exact hA4Le) hBd hs
    have hcOutNN : 0 ≤ (1 + u64) *
        ((1 + u64) * (fmaEtaCoeff u64 q + fmaEtaCoeff u64 q) +
         (1 + u64) * (fmaEtaCoeff u64 q + fmaEtaCoeff u64 q)) := by
      have hu1 : 0 ≤ 1 + u64 := by have := u64_pos; grind
      have h1 := Rat.mul_nonneg hu1 (by grind : 0 ≤ fmaEtaCoeff u64 q + fmaEtaCoeff u64 q)
      exact Rat.mul_nonneg hu1 (by grind)
    have hcOutLe : (1 + u64) *
        ((1 + u64) * (fmaEtaCoeff u64 q + fmaEtaCoeff u64 q) +
         (1 + u64) * (fmaEtaCoeff u64 q + fmaEtaCoeff u64 q)) ≤
        (i.toNat : Rat) * ratPow (1 + u64) (q + 1 + 1) := by
      have hu1 : 0 ≤ 1 + u64 := by have := u64_pos; grind
      have h1 := Rat.mul_le_mul_of_nonneg_left hcQ_le hu1
      have h2 := Rat.mul_le_mul_of_nonneg_left h1 hu1
      have h4qR : (i.toNat : Rat) = 4 * (q : Rat) := by rw [h4q, Rat.natCast_mul]; rfl
      rw [h4qR, ratPow_succ (1 + u64) (q + 1), ratPow_succ (1 + u64) q]
      grind
    refine ⟨hCAll.2.1, ⟨q + 1 + 1, _, by omega, hcOutNN, hcOutLe, ?_⟩, fun hNN => ?_⟩
    · rw [h4q, hS4, hA4]; exact hCAll.2.2.1
    · obtain ⟨h0, h1, h2, h3⟩ := hNN4 hNN
      exact hCAll.2.2.2 (hC01.2.2.2 h0 h1) (hC23.2.2.2 h2 h3)

private theorem vsolvDot_tail_step {as bs : List (BitVec 64)} {n : Nat}
    {sOld sNew j : BitVec 64} (hjLt : j.toNat < n)
    (hInv : vsolvDotTailInv as bs n sOld j)
    (hRel : floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d (as.getD j.toNat 0#64))
      (unpackFloat .d (bs.getD j.toNat 0#64))
      (unpackFloat .d sOld)) sNew)
    (hj1 : (j + 1#64).toNat = j.toNat + 1) :
    vsolvDotTailInv as bs n sNew (j + 1#64) := by
  rcases hInv with ⟨_, hGoodImp⟩
  refine ⟨by rw [hj1]; omega, fun hGood => ?_⟩
  obtain ⟨hsOldF, ⟨d, c, hdLe, hcNN, hcLe, hErr⟩, hNN⟩ := hGoodImp hGood
  rcases hGood with ⟨hnM, hFinAll, hBd⟩
  rw [dotGood_absDot_eq] at hBd
  have hFinJ := hFinAll ⟨j.toNat, hjLt⟩
  have hEA := rangeFold_abs_le (dotTerm as bs) j.toNat
  have hd21 : d ≤ 2 ^ 21 := by unfold bwenMaxDim at hnM; omega
  have hpow2 : ratPow (1 + u64) d ≤ 2 := ratPow_one_add_u64_le_two hd21
  have hc2n : c ≤ 2 * (n : Rat) := by
    have h1 := Rat.mul_le_mul_of_nonneg_left hpow2 (Rat.natCast_nonneg (a := j.toNat))
    have h2 : (j.toNat : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr (by omega)
    grind
  have hA1Le : rangeFold (fun k => (dotTerm as bs k).abs) j.toNat +
      (f64ValRat (as.getD j.toNat 0#64) * f64ValRat (bs.getD j.toNat 0#64)).abs ≤
      rangeFold (fun k => (dotTerm as bs k).abs) n := by
    have heq : rangeFold (fun k => (dotTerm as bs k).abs) (j.toNat + 1) =
        rangeFold (fun k => (dotTerm as bs k).abs) j.toNat +
          (f64ValRat (as.getD j.toNat 0#64) * f64ValRat (bs.getD j.toNat 0#64)).abs :=
      rangeFold_succ (fun k => (dotTerm as bs k).abs) j.toNat
    rw [← heq]
    exact rangeFold_mono_nonneg (fun k => rat_abs_nonneg (dotTerm as bs k)) (by omega)
  have hSt := fma_acc_step hnM (by omega) hc2n hFinJ.1 hFinJ.2 hsOldF
    hEA.1 hEA.2 hErr hA1Le hBd hRel
  have hcNextNN : 0 ≤ (1 + u64) * c + 1 := by
    have := Rat.mul_nonneg (by have := u64_pos; grind : 0 ≤ 1 + u64) hcNN; grind
  have hcNextLe : (1 + u64) * c + 1 ≤
      ((j + 1#64).toNat : Rat) * ratPow (1 + u64) (d + 1) := by
    rw [hj1, Rat.natCast_add, ratPow_succ (1 + u64) d]
    have h1 := Rat.mul_le_mul_of_nonneg_left hcLe (by have := u64_pos; grind : 0 ≤ 1 + u64)
    have hge1 := ratPow_one_add_u64_ge_one (d + 1)
    rw [ratPow_succ (1 + u64) d] at hge1
    grind
  refine ⟨hSt.2.1, ⟨d + 1, (1 + u64) * c + 1, by rw [hj1]; omega, hcNextNN, hcNextLe, ?_⟩,
    fun hNNAll => hSt.2.2.2 (hNNAll ⟨j.toNat, hjLt⟩) (hNN hNNAll)⟩
  rw [hj1, rangeFold_succ (dotTerm as bs) j.toNat,
    rangeFold_succ (fun k => (dotTerm as bs k).abs) j.toNat]
  exact hSt.2.2.1

private theorem vsolvDot_finish {as bs : List (BitVec 64)} {n : Nat} {s j : BitVec 64}
    (hjEq : j.toNat = n) (hInv : vsolvDotTailInv as bs n s j) :
    n ≤ bwenMaxDim →
    (∀ i : Fin n,
      f64IsFinite (as.getD i.val 0#64) = true ∧ f64IsFinite (bs.getD i.val 0#64) = true) →
    let aVec : RVec n := fun i => f64ValRat (as.getD i.val 0#64)
    let bVec : RVec n := fun i => f64ValRat (bs.getD i.val 0#64)
    let absDot := finSum (fun i : Fin n => (aVec i * bVec i).abs)
    2 * absDot + 2 * (n : Rat) * eta64 < pow2Z 900 →
    f64IsFinite s = true ∧
    (f64ValRat s - dot aVec bVec).abs ≤
      2 * (n : Rat) * u64 * absDot + 2 * (n : Rat) * eta64 ∧
    ((∀ i : Fin n, 0 ≤ aVec i * bVec i) → 0 ≤ f64ValRat s) := by
  intro hnM hFinAll aVec bVec absDot hBd
  have hGood : DotGood as bs n := ⟨hnM, hFinAll, hBd⟩
  obtain ⟨hsF, ⟨d, c, hdLe, _, hcLe, hErr⟩, hNN⟩ := hInv.2 hGood
  rw [hjEq] at hdLe hcLe hErr
  have hdotEq : dot aVec bVec = rangeFold (dotTerm as bs) n :=
    finSum_eq_foldl_range _ _ (fun _ => rfl)
  have habsEq : absDot = rangeFold (fun k => (dotTerm as bs k).abs) n :=
    finSum_eq_foldl_range _ _ (fun _ => rfl)
  have hAbsNN : 0 ≤ absDot := (habsEq ▸ rangeFold_abs_le (dotTerm as bs) n).1
  have hn21 : n ≤ 2 ^ 21 := by unfold bwenMaxDim at hnM; omega
  have hd21 : d ≤ 2 ^ 21 := by omega
  have hpowLe : ratPow (1 + u64) d - 1 ≤ 2 * (n : Rat) * u64 := by
    have h1 := ratPow_mono_of_ge_one (by have := u64_pos; grind : 1 ≤ 1 + u64) hdLe
    have h2 := ratPow_one_add_u64_sub_one_le hn21
    grind
  have hc2n : c ≤ 2 * (n : Rat) := by
    have h1 := Rat.mul_le_mul_of_nonneg_left (ratPow_one_add_u64_le_two hd21)
      (Rat.natCast_nonneg (a := n))
    grind
  have hm1 := Rat.mul_le_mul_of_nonneg_right hpowLe hAbsNN
  have hm2 := Rat.mul_le_mul_of_nonneg_right hc2n (Rat.le_of_lt eta64_pos)
  rw [← hdotEq, ← habsEq] at hErr
  exact ⟨hsF, by grind, hNN⟩

private theorem vsolvDotLoop4Inv_init (as bs : List (BitVec 64)) (n n4 : Nat) :
    vsolvDotLoop4Inv as bs n n4 0#64 0#64 0#64 0#64 0#64 := by
  refine ⟨Nat.zero_le _, rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ => ?_⟩
  have hq0 : (0#64 : BitVec 64).toNat / 4 = 0 := rfl
  have hz : (f64ValRat 0#64 - 0).abs = 0 := by
    rw [f64ValRat_zero, show (0 : Rat) - 0 = 0 by grind]; decide
  have hnn : 0 ≤ f64ValRat 0#64 := by rw [f64ValRat_zero]; decide
  dsimp only
  rw [hq0, rangeFold_zero, rangeFold_zero, rangeFold_zero, rangeFold_zero,
    rangeFold_zero, rangeFold_zero, rangeFold_zero, rangeFold_zero,
    ratPow_zero, fmaEtaCoeff, hz]
  exact ⟨f64IsFinite_zero, f64IsFinite_zero, f64IsFinite_zero, f64IsFinite_zero,
    by grind, by grind, by grind, by grind, fun _ => ⟨hnn, hnn, hnn, hnn⟩⟩

private theorem fma_c_eta_step_s {u : Rat} (hu : 0 ≤ u) {c : Rat} {k d : Nat}
    (hc : c ≤ (k : Rat) * ratPow (1 + u) d) :
    (1 + u) * c + 1 ≤ ((k + 1 : Nat) : Rat) * ratPow (1 + u) (d + 1) := by
  have h1 : 1 ≤ ratPow (1 + u) (d + 1) := by
    have := ratPow_mono_of_ge_one (by grind : 1 ≤ 1 + u) (Nat.zero_le (d + 1))
    rwa [ratPow_zero] at this
  have h2 := Rat.mul_le_mul_of_nonneg_left hc (by grind : 0 ≤ 1 + u)
  rw [show (1 + u) * ((k : Rat) * ratPow (1 + u) d) =
      (k : Rat) * ratPow (1 + u) (d + 1) by rw [ratPow_succ]; grind] at h2
  rw [Rat.natCast_add]; grind

private theorem fma_lane_step_s {aBit bBit sOld sNew : BitVec 64}
    {E0 A0 c0 : Rat} {d0 : Nat}
    (hA0 : 0 ≤ A0) (hE0 : E0.abs ≤ A0)
    (hsRel : floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d aBit) (unpackFloat .d bBit) (unpackFloat .d sOld)) sNew)
    (hsNewF : f64IsFinite sNew = true)
    (hPrev : f64IsFinite sOld = true →
      (f64ValRat sOld - E0).abs ≤ (ratPow (1 + u64) d0 - 1) * A0 + c0 * eta64) :
    f64IsFinite aBit = true ∧ f64IsFinite bBit = true ∧ f64IsFinite sOld = true ∧
    (f64ValRat sNew - (E0 + f64ValRat aBit * f64ValRat bBit)).abs ≤
      (ratPow (1 + u64) (d0 + 1) - 1) * (A0 + (f64ValRat aBit * f64ValRat bBit).abs) +
      ((1 + u64) * c0 + 1) * eta64 := by
  have hsEq : sNew = f64Fma aBit bBit sOld := (floatResultRel_eq_pack_of_finite hsRel hsNewF).2
  obtain ⟨haF, hbF, hsOldF⟩ := f64IsFinite_operands_of_ffma (hsEq ▸ hsNewF)
  have hstep := fmaStep_err (Rat.le_of_lt u64_pos) (Rat.le_of_lt eta64_pos) hA0 hE0 (hPrev hsOldF)
    (hsEq ▸ ffma_mixedRnErr haF hbF hsOldF (hsEq ▸ hsNewF))
  exact ⟨haF, hbF, hsOldF, hstep⟩

private def dotSoundLoop4Inv (as bs : List (BitVec 64)) (n4 : Nat)
    (s0 s1 s2 s3 i : BitVec 64) : Prop :=
  i.toNat ≤ n4 ∧ i.toNat % 4 = 0 ∧
  let q := i.toNat / 4
  let fa : Nat → Rat := fun k => f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)
  let faA : Nat → Rat := fun k => (fa k).abs
  let lanE (l : Nat) : Rat := rangeFold (fun k => fa (4 * k + l)) q
  let lanA (l : Nat) : Rat := rangeFold (fun k => faA (4 * k + l)) q
  (q = 0 → s0 = 0#64 ∧ s1 = 0#64 ∧ s2 = 0#64 ∧ s3 = 0#64) ∧
  (f64IsFinite s0 = true ∧ f64IsFinite s1 = true ∧
   f64IsFinite s2 = true ∧ f64IsFinite s3 = true →
    (∀ k, k < i.toNat →
      f64IsFinite (as.getD k 0#64) = true ∧ f64IsFinite (bs.getD k 0#64) = true) ∧
    ∃ c0 c1 c2 c3 : Rat,
      c0 ≤ (q : Rat) * ratPow (1 + u64) q ∧ c1 ≤ (q : Rat) * ratPow (1 + u64) q ∧
      c2 ≤ (q : Rat) * ratPow (1 + u64) q ∧ c3 ≤ (q : Rat) * ratPow (1 + u64) q ∧
      (f64ValRat s0 - lanE 0).abs ≤ (ratPow (1 + u64) q - 1) * lanA 0 + c0 * eta64 ∧
      (f64ValRat s1 - lanE 1).abs ≤ (ratPow (1 + u64) q - 1) * lanA 1 + c1 * eta64 ∧
      (f64ValRat s2 - lanE 2).abs ≤ (ratPow (1 + u64) q - 1) * lanA 2 + c2 * eta64 ∧
      (f64ValRat s3 - lanE 3).abs ≤ (ratPow (1 + u64) q - 1) * lanA 3 + c3 * eta64)

private def dotSoundTailInv (as bs : List (BitVec 64)) (n : Nat) (s i : BitVec 64) : Prop :=
  i.toNat ≤ n ∧
  let fa : Nat → Rat := fun k => f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)
  let faA : Nat → Rat := fun k => (fa k).abs
  f64IsFinite s = true →
    (∀ k, k < i.toNat →
      f64IsFinite (as.getD k 0#64) = true ∧ f64IsFinite (bs.getD k 0#64) = true) ∧
    ∃ d c_eta, d ≤ i.toNat ∧ c_eta ≤ (i.toNat : Rat) * ratPow (1 + u64) d ∧
      (f64ValRat s - rangeFold fa i.toNat).abs ≤
        (ratPow (1 + u64) d - 1) * rangeFold faA i.toNat + c_eta * eta64

private theorem dotSoundLoop4Inv_init (as bs : List (BitVec 64)) (n4 : Nat) :
    dotSoundLoop4Inv as bs n4 0#64 0#64 0#64 0#64 0#64 := by
  refine ⟨Nat.zero_le _, rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩,
    fun _ => ⟨fun _ h => by simp at h, 0, 0, 0, 0,
      by simp, by simp, by simp, by simp,
      by simp [rangeFold, f64ValRat_zero, ratPow_zero]; grind,
      by simp [rangeFold, f64ValRat_zero, ratPow_zero]; grind,
      by simp [rangeFold, f64ValRat_zero, ratPow_zero]; grind,
      by simp [rangeFold, f64ValRat_zero, ratPow_zero]; grind⟩⟩

private theorem dotSoundLoop4Inv_step {as bs : List (BitVec 64)} {n n4 : Nat}
    {s0 s1 s2 s3 s0' s1' s2' s3' i : BitVec 64}
    (hn4 : n4 ≤ n) (hn4Mod : n4 % 4 = 0) (hiLt : i.toNat < n4) (hn58 : n < 2 ^ 58)
    (hinv : dotSoundLoop4Inv as bs n4 s0 s1 s2 s3 i)
    (hs0' : floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d (as.getD i.toNat 0#64)) (unpackFloat .d (bs.getD i.toNat 0#64))
      (unpackFloat .d s0)) s0')
    (hs1' : floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d (as.getD (i.toNat + 1) 0#64)) (unpackFloat .d (bs.getD (i.toNat + 1) 0#64))
      (unpackFloat .d s1)) s1')
    (hs2' : floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d (as.getD (i.toNat + 2) 0#64)) (unpackFloat .d (bs.getD (i.toNat + 2) 0#64))
      (unpackFloat .d s2)) s2')
    (hs3' : floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d (as.getD (i.toNat + 3) 0#64)) (unpackFloat .d (bs.getD (i.toNat + 3) 0#64))
      (unpackFloat .d s3)) s3') :
    dotSoundLoop4Inv as bs n4 s0' s1' s2' s3' (i + 4#64) := by
  rcases hinv with ⟨hiLe, hiMod, hq0, hfinPrev⟩
  have hi4 : (i + 4#64).toNat = i.toNat + 4 :=
    bv64_add_toNat i 4 (by change i.toNat + 4 < 2 ^ 64; omega)
  have hqStep : (i + 4#64).toNat / 4 = i.toNat / 4 + 1 := by rw [hi4]; omega
  refine ⟨by rw [hi4]; omega, by rw [hi4]; omega, fun h => by rw [hqStep] at h; omega, ?_⟩
  rintro ⟨hf0', hf1', hf2', hf3'⟩
  have hf0 := (f64IsFinite_operands_of_ffma ((floatResultRel_eq_pack_of_finite hs0' hf0').2 ▸ hf0')).2.2
  have hf1 := (f64IsFinite_operands_of_ffma ((floatResultRel_eq_pack_of_finite hs1' hf1').2 ▸ hf1')).2.2
  have hf2 := (f64IsFinite_operands_of_ffma ((floatResultRel_eq_pack_of_finite hs2' hf2').2 ▸ hf2')).2.2
  have hf3 := (f64IsFinite_operands_of_ffma ((floatResultRel_eq_pack_of_finite hs3' hf3').2 ▸ hf3')).2.2
  obtain ⟨hfinK, c0, c1, c2, c3, hc0, hc1, hc2, hc3, hL0, hL1, hL2, hL3⟩ :=
    hfinPrev ⟨hf0, hf1, hf2, hf3⟩
  let q := i.toNat / 4
  have h4q : 4 * q = i.toNat := by omega
  let fa : Nat → Rat := fun k => f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)
  have hB0 := rangeFold_abs_le (fun k => fa (4 * k)) q
  have hB1 := rangeFold_abs_le (fun k => fa (4 * k + 1)) q
  have hB2 := rangeFold_abs_le (fun k => fa (4 * k + 2)) q
  have hB3 := rangeFold_abs_le (fun k => fa (4 * k + 3)) q
  have hS0 := fma_lane_step_s hB0.1 hB0.2 hs0' hf0' (fun _ => hL0)
  have hS1 := fma_lane_step_s hB1.1 hB1.2 hs1' hf1' (fun _ => hL1)
  have hS2 := fma_lane_step_s hB2.1 hB2.2 hs2' hf2' (fun _ => hL2)
  have hS3 := fma_lane_step_s hB3.1 hB3.2 hs3' hf3' (fun _ => hL3)
  refine ⟨fun k hk => ?_, (1 + u64) * c0 + 1, (1 + u64) * c1 + 1,
    (1 + u64) * c2 + 1, (1 + u64) * c3 + 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hi4] at hk
    by_cases hlt : k < i.toNat
    · exact hfinK k hlt
    · have hcases : k = i.toNat ∨ k = i.toNat + 1 ∨ k = i.toNat + 2 ∨ k = i.toNat + 3 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · exact ⟨hS0.1, hS0.2.1⟩
      · exact ⟨hS1.1, hS1.2.1⟩
      · exact ⟨hS2.1, hS2.2.1⟩
      · exact ⟨hS3.1, hS3.2.1⟩
  · rw [hqStep]; exact fma_c_eta_step_s (Rat.le_of_lt u64_pos) hc0
  · rw [hqStep]; exact fma_c_eta_step_s (Rat.le_of_lt u64_pos) hc1
  · rw [hqStep]; exact fma_c_eta_step_s (Rat.le_of_lt u64_pos) hc2
  · rw [hqStep]; exact fma_c_eta_step_s (Rat.le_of_lt u64_pos) hc3
  · dsimp only; rw [hqStep, rangeFold_succ, rangeFold_succ, h4q]; exact hS0.2.2.2
  · dsimp only; rw [hqStep, rangeFold_succ, rangeFold_succ, h4q]; exact hS1.2.2.2
  · dsimp only; rw [hqStep, rangeFold_succ, rangeFold_succ, h4q]; exact hS2.2.2.2
  · dsimp only; rw [hqStep, rangeFold_succ, rangeFold_succ, h4q]; exact hS3.2.2.2

private theorem dotSoundLoop4Inv_combine {as bs : List (BitVec 64)} {n n4 : Nat}
    {s0 s1 s2 s3 s01 s23 s i : BitVec 64}
    (hn4 : n4 ≤ n) (hiEq : i.toNat = n4)
    (hinv : dotSoundLoop4Inv as bs n4 s0 s1 s2 s3 i)
    (hs01 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d s0) (unpackFloat .d s1)) s01)
    (hs23 : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d s2) (unpackFloat .d s3)) s23)
    (hs : floatResultRel .d (UnpackedFloat.add .binary64
      (unpackFloat .d s01) (unpackFloat .d s23)) s) :
    dotSoundTailInv as bs n s i := by
  rcases hinv with ⟨_, hiMod, hq0, hfinL⟩
  refine ⟨by omega, fun hsf => ?_⟩
  have hsEq : s = f64Add s01 s23 := (floatResultRel_eq_pack_of_finite hs hsf).2
  obtain ⟨hs01f, hs23f⟩ := f64IsFinite_operands_of_fadd (hsEq ▸ hsf)
  have hs01Eq : s01 = f64Add s0 s1 := (floatResultRel_eq_pack_of_finite hs01 hs01f).2
  have hs23Eq : s23 = f64Add s2 s3 := (floatResultRel_eq_pack_of_finite hs23 hs23f).2
  obtain ⟨hs0f, hs1f⟩ := f64IsFinite_operands_of_fadd (hs01Eq ▸ hs01f)
  obtain ⟨hs2f, hs3f⟩ := f64IsFinite_operands_of_fadd (hs23Eq ▸ hs23f)
  obtain ⟨hfinK, c0, c1, c2, c3, hc0, hc1, hc2, hc3, hL0, hL1, hL2, hL3⟩ :=
    hfinL ⟨hs0f, hs1f, hs2f, hs3f⟩
  let q := i.toNat / 4
  have h4q : 4 * q = i.toNat := by omega
  by_cases hqz : q = 0
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := hq0 hqz
    have hi0 : i.toNat = 0 := by omega
    have hs01z : s01 = 0#64 := hs01Eq.trans (by decide)
    have hs23z : s23 = 0#64 := hs23Eq.trans (by decide)
    have hsz : s = 0#64 := hsEq.trans (by rw [hs01z, hs23z]; decide)
    refine ⟨hfinK, 0, 0, Nat.zero_le _, by simp [hi0], ?_⟩
    rw [hi0, hsz]; simp [rangeFold, f64ValRat_zero, ratPow_zero]; grind
  · have hq1 : 1 ≤ q := by omega
    have hu0 : 0 ≤ u64 := Rat.le_of_lt u64_pos
    have heta0 : 0 ≤ eta64 := Rat.le_of_lt eta64_pos
    let fa : Nat → Rat := fun k => f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)
    have hB0 := rangeFold_abs_le (fun k => fa (4 * k)) q
    have hB1 := rangeFold_abs_le (fun k => fa (4 * k + 1)) q
    have hB2 := rangeFold_abs_le (fun k => fa (4 * k + 2)) q
    have hB3 := rangeFold_abs_le (fun k => fa (4 * k + 3)) q
    have hc01 := fmaAdd_combine_err hu0 heta0 hB0.1 hB1.1 hB0.2 hB1.2 hL0 hL1
      (hs01Eq ▸ fadd_exact_subnormal_relErr hs0f hs1f (hs01Eq ▸ hs01f))
    have hc23 := fmaAdd_combine_err hu0 heta0 hB2.1 hB3.1 hB2.2 hB3.2 hL2 hL3
      (hs23Eq ▸ fadd_exact_subnormal_relErr hs2f hs3f (hs23Eq ▸ hs23f))
    rw [Nat.max_self] at hc01 hc23
    have hcAll := fmaAdd_combine_err hu0 heta0 (by grind) (by grind)
      (Rat.le_trans (rat_abs_add_le _ _) (by grind))
      (Rat.le_trans (rat_abs_add_le _ _) (by grind)) hc01 hc23
      (hsEq ▸ fadd_exact_subnormal_relErr hs01f hs23f (hsEq ▸ hsf))
    rw [Nat.max_self] at hcAll
    have hcLe : (1 + u64) * ((1 + u64) * (c0 + c1) + (1 + u64) * (c2 + c3)) ≤
        ((4 * q : Nat) : Rat) * ratPow (1 + u64) (q + 2) := by
      have hsum : c0 + c1 + (c2 + c3) ≤ ((4 * q : Nat) : Rat) * ratPow (1 + u64) q := by
        rw [Rat.natCast_mul]; grind
      have hm1 := Rat.mul_le_mul_of_nonneg_left hsum (by grind : 0 ≤ 1 + u64)
      have hm2 := Rat.mul_le_mul_of_nonneg_left hm1 (by grind : 0 ≤ 1 + u64)
      rw [show ratPow (1 + u64) (q + 2) = (1 + u64) * ((1 + u64) * ratPow (1 + u64) q) by
        rw [ratPow_succ, ratPow_succ]]
      grind
    refine ⟨hfinK, q + 2, (1 + u64) * ((1 + u64) * (c0 + c1) + (1 + u64) * (c2 + c3)),
      by omega, by rw [← h4q]; exact hcLe, ?_⟩
    rw [← h4q, rangeFold_four_lanes fa q, rangeFold_four_lanes (fun k => (fa k).abs) q]
    exact hcAll

private theorem dotSoundTailInv_step {as bs : List (BitVec 64)} {n : Nat} {s s' i : BitVec 64}
    (hiLt : i.toNat < n) (hn58 : n < 2 ^ 58)
    (hinv : dotSoundTailInv as bs n s i)
    (hs' : floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d (as.getD i.toNat 0#64)) (unpackFloat .d (bs.getD i.toNat 0#64))
      (unpackFloat .d s)) s') :
    dotSoundTailInv as bs n s' (i + 1#64) := by
  rcases hinv with ⟨hiLe, hfinPrev⟩
  have hi1 : (i + 1#64).toNat = i.toNat + 1 := bv64_add1_toNat i (by omega)
  refine ⟨by rw [hi1]; omega, fun hsf' => ?_⟩
  have hsEq : s' = f64Fma (as.getD i.toNat 0#64) (bs.getD i.toNat 0#64) s :=
    (floatResultRel_eq_pack_of_finite hs' hsf').2
  obtain ⟨haF, hbF, hsf⟩ := f64IsFinite_operands_of_ffma (hsEq ▸ hsf')
  obtain ⟨hfinK, d, c_eta, hd, hc, hbd⟩ := hfinPrev hsf
  let fa : Nat → Rat := fun k => f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)
  have hB := rangeFold_abs_le fa i.toNat
  have hS := fma_lane_step_s hB.1 hB.2 hs' hsf' (fun _ => hbd)
  refine ⟨fun k hk => ?_, d + 1, (1 + u64) * c_eta + 1, by rw [hi1]; omega,
    by rw [hi1]; exact fma_c_eta_step_s (Rat.le_of_lt u64_pos) hc, ?_⟩
  · rw [hi1] at hk
    by_cases hlt : k < i.toNat
    · exact hfinK k hlt
    · obtain rfl : k = i.toNat := by omega
      exact ⟨haF, hbF⟩
  · rw [hi1, rangeFold_succ, rangeFold_succ]; exact hS.2.2.2

private theorem dotSoundTailInv_finish {as bs : List (BitVec 64)} {n : Nat} {s j : BitVec 64}
    (hjEq : j.toNat = n) (hinv : dotSoundTailInv as bs n s j) :
    f64IsFinite s = true →
      (∀ i : Fin n,
        f64IsFinite (as.getD i.val 0#64) = true ∧ f64IsFinite (bs.getD i.val 0#64) = true) ∧
      let aVec : RVec n := fun i => f64ValRat (as.getD i.val 0#64)
      let bVec : RVec n := fun i => f64ValRat (bs.getD i.val 0#64)
      ∃ d c_eta, d ≤ n ∧ c_eta ≤ (n : Rat) * ratPow (1 + u64) d ∧
        (f64ValRat s - dot aVec bVec).abs ≤
          (ratPow (1 + u64) d - 1) * finSum (fun i => (aVec i * bVec i).abs) + c_eta * eta64 := by
  intro hsf
  obtain ⟨hfinK, d, c_eta, hd, hc, hbd⟩ := hinv.2 hsf
  rw [hjEq] at hfinK hd hc hbd
  have hdotEq : dot (fun i : Fin n => f64ValRat (as.getD i.val 0#64))
      (fun i : Fin n => f64ValRat (bs.getD i.val 0#64)) =
      rangeFold (fun k => f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)) n :=
    finSum_eq_foldl_range _ _ (fun _ => rfl)
  have habsEq : finSum (fun i : Fin n =>
      (f64ValRat (as.getD i.val 0#64) * f64ValRat (bs.getD i.val 0#64)).abs) =
      rangeFold (fun k => (f64ValRat (as.getD k 0#64) * f64ValRat (bs.getD k 0#64)).abs) n :=
    finSum_eq_foldl_range _ _ (fun _ => rfl)
  rw [← hdotEq, ← habsEq] at hbd
  exact ⟨fun i => hfinK i.val i.isLt, d, c_eta, hd, hc, hbd⟩

set_option maxHeartbeats 900000 in
/-- `bwen_vsolv_dot` satisfies `bwenVsolvDotSpec` for both aliased and disjoint inputs. -/
public theorem bwen_vsolv_dot_wp (Γ : Env) :
    ∀ xs m Q X, bwenVsolvDotSpec xs m Q X → Func.wp Γ bwen_vsolv_dot_body xs m Q X := by
  rintro ⟨aPtr, bPtr, n, ⟨⟩⟩ mem Q X ⟨as, bs, R, hm, hAB, hasL, hbsL, hn58, hQ⟩
  unfold Func.wp bwen_vsolv_dot_body
  obtain ⟨⟨Ra, hRa⟩, ⟨Rb, hRb⟩⟩ := hAB mem hm
  let n4 : Nat := (n &&& ~~~3#64).toNat
  have hn4Eq : n4 = n.toNat - n.toNat % 4 := bv64_and_not3_toNat n
  have hnLt64 : n.toNat < 2 ^ 64 := by omega
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv_same (ts := [f64, f64, f64, f64, i64])
        (fun (s0, s1, s2, s3, i, ()) =>
          vsolvDotLoop4Inv as bs n.toNat n4 s0 s1 s2 s3 i ∧
          dotSoundLoop4Inv as bs n4 s0 s1 s2 s3 i)
        (fun (_, _, _, _, i, ()) => n4 - i.toNat)
        (fun J1 hJ1 => ?_) (fun J1 (s0, s1, s2, s3, i, ()) hinv1 ih1 => ?_)
      · sym =>
          fsteps
          tactic => exact ⟨vsolvDotLoop4Inv_init as bs n.toNat n4, dotSoundLoop4Inv_init as bs n4⟩
      · rcases hinv1 with ⟨⟨hiLe, hiMod4, hq0, hGoodImp⟩, hSnd1⟩
        sym =>
          fsteps_nogrp
          · tactic =>
              have hiLt : i.toNat < n.toNat - n.toNat % 4 := by
                rw [← hn4Eq]; dsimp only [n4]; exact by assumption
              have h4 := bv64_measure_sub4 hiLt hiMod4 hnLt64
              rw [hn4Eq]; exact h4.2.2.1
          · tactic =>
              rename_i s0' hs0' s1' hs1' s2' hs2' hs3'
              have hiLt : i.toNat < n.toNat - n.toNat % 4 := by
                rw [← hn4Eq]; dsimp only [n4]; exact by assumption
              obtain ⟨hi4, hi3, _, hi4Le, hi4Mod⟩ := bv64_measure_sub4 hiLt hiMod4 hnLt64
              have hqStep : (i + 4).toNat / 4 = i.toNat / 4 + 1 := by rw [hi4]; omega
              have h4q : 4 * (i.toNat / 4) = i.toNat := by omega
              have hga0 : as[i.toNat]'(by omega) = as.getD (4 * (i.toNat / 4) + 0) 0#64 :=
                getElem_eq_getD as 0#64 (by omega) (by omega)
              have hgb0 : bs[i.toNat]'(by omega) = bs.getD (4 * (i.toNat / 4) + 0) 0#64 :=
                getElem_eq_getD bs 0#64 (by omega) (by omega)
              have hga1 : as[i.toNat + 1]'(by omega) = as.getD (4 * (i.toNat / 4) + 1) 0#64 :=
                getElem_eq_getD as 0#64 (by omega) (by omega)
              have hgb1 : bs[i.toNat + 1]'(by omega) = bs.getD (4 * (i.toNat / 4) + 1) 0#64 :=
                getElem_eq_getD bs 0#64 (by omega) (by omega)
              have hga2 : as[i.toNat + 2]'(by omega) = as.getD (4 * (i.toNat / 4) + 2) 0#64 :=
                getElem_eq_getD as 0#64 (by omega) (by omega)
              have hgb2 : bs[i.toNat + 2]'(by omega) = bs.getD (4 * (i.toNat / 4) + 2) 0#64 :=
                getElem_eq_getD bs 0#64 (by omega) (by omega)
              have hga3 : as[i.toNat + 3]'(by omega) = as.getD (4 * (i.toNat / 4) + 3) 0#64 :=
                getElem_eq_getD as 0#64 (by omega) (by omega)
              have hgb3 : bs[i.toNat + 3]'(by omega) = bs.getD (4 * (i.toNat / 4) + 3) 0#64 :=
                getElem_eq_getD bs 0#64 (by omega) (by omega)
              rw [hga0, hgb0] at hs0'; rw [hga1, hgb1] at hs1'
              rw [hga2, hgb2] at hs2'; rw [hga3, hgb3] at hs3'
              refine ⟨⟨hn4Eq.symm ▸ hi4Le, hi4Mod, fun h => by rw [hqStep] at h; omega,
                fun hGood => ?_⟩, ?_⟩
              · obtain ⟨hs0F, hs1F, hs2F, hs3F, hE0, hE1, hE2, hE3, hNN⟩ := hGoodImp hGood
                have hL0 := vsolvDot_lane_step (l := 0) (by decide) (by omega) hGood hs0F hE0 hs0'
                have hL1 := vsolvDot_lane_step (l := 1) (by decide) (by omega) hGood hs1F hE1 hs1'
                have hL2 := vsolvDot_lane_step (l := 2) (by decide) (by omega) hGood hs2F hE2 hs2'
                have hL3 := vsolvDot_lane_step (l := 3) (by decide) (by omega) hGood hs3F hE3 hs3'
                dsimp only; rw [hqStep]
                exact ⟨hL0.1, hL1.1, hL2.1, hL3.1, hL0.2.1, hL1.2.1, hL2.2.1, hL3.2.1,
                  fun hAll =>
                    let ⟨h0, h1, h2, h3⟩ := hNN hAll
                    ⟨hL0.2.2 hAll h0, hL1.2.2 hAll h1, hL2.2.2 hAll h2, hL3.2.2 hAll h3⟩⟩
              · rw [h4q, Nat.add_zero] at hs0'
                rw [h4q] at hs1' hs2' hs3'
                exact dotSoundLoop4Inv_step (by omega) (by omega) (by omega) hn58 hSnd1
                  hs0' hs1' hs2' hs3'
          · ftactic =>
              have hnotLt : ¬(i.toNat < n4) := by dsimp only [n4]; exact by assumption
              have hiEq : i.toNat = n4 := by omega
              refine wp_loop_inv_same (ts := [i64, f64])
                (fun (j, s, ()) =>
                  vsolvDotTailInv as bs n.toNat s j ∧ dotSoundTailInv as bs n.toNat s j)
                (fun (j, _, ()) => n.toNat - j.toNat)
                (fun J2 hJ2 => ?_) (fun J2 (j, s, ()) hinv2 ih2 => ?_)
              · sym =>
                  fsteps
                  tactic =>
                    rename_i s01 hs01 s23 hs23 hs
                    exact ⟨vsolvDot_combine_tree hn4Eq hiEq ⟨hiLe, hiMod4, hq0, hGoodImp⟩
                        hs01 hs23 hs,
                      dotSoundLoop4Inv_combine (n := n.toNat) (by omega) hiEq hSnd1 hs01 hs23 hs⟩
              · rcases hinv2 with ⟨hT1, hT2⟩
                sym =>
                  fsteps
                  · tactic =>
                      have hjLt : j.toNat < n.toNat := by assumption
                      exact (bv64_measure_sub1 hjLt hnLt64).2.2
                  · tactic =>
                      rename_i hsNew
                      have hjLt : j.toNat < n.toNat := by assumption
                      have hj1 := (bv64_measure_sub1 hjLt hnLt64).1
                      have hga : as[j.toNat]'(by omega) = as.getD j.toNat 0#64 :=
                        getElem_eq_getD as 0#64 (by omega) rfl
                      have hgb : bs[j.toNat]'(by omega) = bs.getD j.toNat 0#64 :=
                        getElem_eq_getD bs 0#64 (by omega) rfl
                      rw [hga, hgb] at hsNew
                      exact ⟨vsolvDot_tail_step hjLt hT1 hsNew hj1,
                        dotSoundTailInv_step hjLt hn58 hT2 hsNew⟩
                  · tactic =>
                      have hjEq : j.toNat = n.toNat := by have := hT1.1; omega
                      exact vsolvDot_finish hjEq hT1
                  · tactic =>
                      have hjEq : j.toNat = n.toNat := by have := hT1.1; omega
                      exact dotSoundTailInv_finish hjEq hT2

/-! ## 3. `bwen_vsolv_axpy_wp` Helpers & Guarded Core -/

private def axpyElemOk (scale src dst dst' : BitVec 64) : Prop :=
  floatResultRel .d
    (UnpackedFloat.fma .binary64
      (unpackFloat .d scale) (unpackFloat .d src) (unpackFloat .d dst))
    dst'

private def axpyPrefixInv (dstWs srcWs : List (BitVec 64)) (scale : BitVec 64)
    (n k : Nat) (cur : List (BitVec 64)) : Prop :=
  cur.length = n ∧
  ∀ idx : Fin n,
    if idx.val < k then
      axpyElemOk scale (srcWs.getD idx.val 0#64) (dstWs.getD idx.val 0#64) (cur.getD idx.val 0#64)
    else
      cur.getD idx.val 0#64 = dstWs.getD idx.val 0#64

private theorem axpyPrefixInv_step1 {dstWs srcWs cur : List (BitVec 64)}
    {scale rNew : BitVec 64} {n k : Nat} (hk : k < n)
    (hInv : axpyPrefixInv dstWs srcWs scale n k cur)
    (hRel : floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d scale)
      (unpackFloat .d (srcWs.getD k 0#64))
      (unpackFloat .d (cur.getD k 0#64))) rNew) :
    axpyPrefixInv dstWs srcWs scale n (k + 1) (cur.set k rNew) := by
  rcases hInv with ⟨hL, hEl⟩
  refine ⟨by simp [hL], fun idx => ?_⟩
  by_cases hki : idx.val = k
  · have heq : idx = ⟨k, hk⟩ := Fin.ext hki
    subst heq
    simp only [Nat.lt_succ_self, ↓reduceIte]
    rw [getD_set_self cur k rNew 0#64 (by omega)]
    have hprev := hEl ⟨k, hk⟩
    simp only [Nat.lt_irrefl, ↓reduceIte] at hprev
    unfold axpyElemOk; rwa [hprev] at hRel
  · rw [getD_set_ne cur k idx.val rNew 0#64 hki]
    have hprev := hEl idx
    by_cases hlt : idx.val < k
    · have hlt1 : idx.val < k + 1 := by omega
      simp only [hlt, hlt1, ↓reduceIte] at hprev ⊢; exact hprev
    · have hlt1 : ¬(idx.val < k + 1) := by omega
      simp only [hlt, hlt1, ↓reduceIte] at hprev ⊢; exact hprev

private theorem axpyPrefixInv_step4 {dstWs srcWs cur p0 p1 p2 p3 : List (BitVec 64)}
    {scale r0 r1 r2 r3 : BitVec 64} {n k : Nat} (hk3 : k + 3 < n)
    (hInv : axpyPrefixInv dstWs srcWs scale n k cur)
    (hp0 : p0 = cur.set k r0) (hp1 : p1 = p0.set (k + 1) r1)
    (hp2 : p2 = p1.set (k + 2) r2) (hp3 : p3 = p2.set (k + 3) r3)
    (h0 : floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d scale) (unpackFloat .d (srcWs.getD k 0#64))
      (unpackFloat .d (cur.getD k 0#64))) r0)
    (h1 : floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d scale) (unpackFloat .d (srcWs.getD (k + 1) 0#64))
      (unpackFloat .d (p0.getD (k + 1) 0#64))) r1)
    (h2 : floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d scale) (unpackFloat .d (srcWs.getD (k + 2) 0#64))
      (unpackFloat .d (p1.getD (k + 2) 0#64))) r2)
    (h3 : floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d scale) (unpackFloat .d (srcWs.getD (k + 3) 0#64))
      (unpackFloat .d (p2.getD (k + 3) 0#64))) r3) :
    axpyPrefixInv dstWs srcWs scale n (k + 4) p3 := by
  subst hp0 hp1 hp2 hp3
  have s1 := axpyPrefixInv_step1 (by omega) hInv h0
  have s2 := axpyPrefixInv_step1 (by omega) s1 h1
  have s3 := axpyPrefixInv_step1 (by omega) s2 h2
  exact axpyPrefixInv_step1 hk3 s3 h3

private theorem bwen_vsolv_axpy_wp_rel (Γ : Env)
    (dstPtr srcPtr scale n : BitVec 64) (mem : Mem 64) (Q : Post []) (X : XPost)
    (dstWs srcWs : List (BitVec 64)) (R : Mem 64 → Prop)
    (hm : (array64 dstPtr dstWs ⋆ array64 srcPtr srcWs ⋆ R) mem)
    (hdstL : dstWs.length = n.toNat) (hsrcL : srcWs.length = n.toNat) (hn58 : n.toNat < 2 ^ 58)
    (hQ : ∀ (dstWs' : List (BitVec 64)) (m' : Mem 64),
      dstWs'.length = n.toNat →
      (array64 dstPtr dstWs' ⋆ array64 srcPtr srcWs ⋆ R) m' →
      (∀ i : Fin n.toNat,
        axpyElemOk scale (srcWs.getD i.val 0#64) (dstWs.getD i.val 0#64)
          (dstWs'.getD i.val 0#64)) →
      Q () m') :
    Func.wp Γ bwen_vsolv_axpy_body (dstPtr, srcPtr, scale, n, ()) mem Q X := by
  unfold Func.wp bwen_vsolv_axpy_body
  let n4 : Nat := (n &&& ~~~3#64).toNat
  have hn4Eq : n4 = n.toNat - n.toNat % 4 := bv64_and_not3_toNat n
  have hnLt64 : n.toNat < 2 ^ 64 := by omega
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv_mu (ts := [i64])
        (fun (i, ()) ml => i.toNat ≤ n4 ∧ i.toNat % 4 = 0 ∧
          ∃ cur : List (BitVec 64),
            axpyPrefixInv dstWs srcWs scale n.toNat i.toNat cur ∧
            (array64 dstPtr cur ⋆ array64 srcPtr srcWs ⋆ R) ml)
        (fun (i, ()) => n4 - i.toNat)
        (fun J1 hJ1 => ?_) (fun J1 (i, ()) ml hinv1 ih1 => ?_)
      · sym =>
          fsteps
          tactic =>
            refine ⟨Nat.zero_le _, rfl, dstWs, ⟨hdstL, fun _ => by simp⟩, hm⟩
      · rcases hinv1 with ⟨hiLe, hiMod4, cur, hPref, hml⟩
        have hcurL : cur.length = n.toNat := hPref.1
        sym =>
          fsteps_nogrp
          · tactic =>
              have hiLt : i.toNat < n.toNat - n.toNat % 4 := by
                rw [← hn4Eq]; dsimp only [n4]; exact by assumption
              have h4 := bv64_measure_sub4 hiLt hiMod4 hnLt64
              rw [hn4Eq]; exact h4.2.2.1
          · tactic =>
              rename_i r0 hr0 _ p0 hp0 _ _
                r1 hr1 _ p1 hp1 _ _
                r2 hr2 _ p2 hp2 _ _
                hr3 _ p3 hp3 _ hmFin
              have hiLt : i.toNat < n.toNat - n.toNat % 4 := by
                rw [← hn4Eq]; dsimp only [n4]; exact by assumption
              obtain ⟨hi4, hi3, _, hi4Le, hi4Mod⟩ := bv64_measure_sub4 hiLt hiMod4 hnLt64
              have hs0 : srcWs[i.toNat]'(by omega) = srcWs.getD i.toNat 0#64 :=
                getElem_eq_getD srcWs 0#64 (by omega) rfl
              have hs1 : srcWs[i.toNat + 1]'(by omega) = srcWs.getD (i.toNat + 1) 0#64 :=
                getElem_eq_getD srcWs 0#64 (by omega) rfl
              have hs2 : srcWs[i.toNat + 2]'(by omega) = srcWs.getD (i.toNat + 2) 0#64 :=
                getElem_eq_getD srcWs 0#64 (by omega) rfl
              have hs3 : srcWs[i.toNat + 3]'(by omega) = srcWs.getD (i.toNat + 3) 0#64 :=
                getElem_eq_getD srcWs 0#64 (by omega) rfl
              have hd0 : cur[i.toNat]'(by omega) = cur.getD i.toNat 0#64 :=
                getElem_eq_getD cur 0#64 (by omega) rfl
              have hp0L : p0.length = n.toNat := by simp [hp0, hcurL]
              have hp1L : p1.length = n.toNat := by simp [hp1, hp0L]
              have hp2L : p2.length = n.toNat := by simp [hp2, hp1L]
              have hd1 : (cur.set i.toNat r0)[i.toNat + 1]'(by simp [hcurL]; omega) =
                  p0.getD (i.toNat + 1) 0#64 := by
                rw [getElem_eq_getD (cur.set i.toNat r0) 0#64 (by simp [hcurL]; omega) rfl, ← hp0]
              have hd2 : (p0.set (i.toNat + 1) r1)[i.toNat + 2]'(by simp [hp0L]; omega) =
                  p1.getD (i.toNat + 2) 0#64 := by
                rw [getElem_eq_getD (p0.set (i.toNat + 1) r1) 0#64 (by simp [hp0L]; omega) rfl,
                  ← hp1]
              have hd3 : (p1.set (i.toNat + 2) r2)[i.toNat + 3]'(by simp [hp1L]; omega) =
                  p2.getD (i.toNat + 3) 0#64 := by
                rw [getElem_eq_getD (p1.set (i.toNat + 2) r2) 0#64 (by simp [hp1L]; omega) rfl,
                  ← hp2]
              rw [hs0, hd0] at hr0; rw [hs1, hd1] at hr1
              rw [hs2, hd2] at hr2; rw [hs3, hd3] at hr3
              have hStep := axpyPrefixInv_step4 hi3 hPref hp0 hp1 hp2 hp3 hr0 hr1 hr2 hr3
              exact ⟨hn4Eq.symm ▸ hi4Le, hi4Mod, p3, hi4.symm ▸ hStep, sep_cast hmFin (by ac_rfl)⟩
          · ftactic =>
              refine wp_loop_inv_mu (ts := [i64])
                (fun (j, ()) ml2 => j.toNat ≤ n.toNat ∧
                  ∃ cur2 : List (BitVec 64),
                    axpyPrefixInv dstWs srcWs scale n.toNat j.toNat cur2 ∧
                    (array64 dstPtr cur2 ⋆ array64 srcPtr srcWs ⋆ R) ml2)
                (fun (j, ()) => n.toNat - j.toNat)
                (fun J2 hJ2 => ?_) (fun J2 (j, ()) ml2 hinv2 ih2 => ?_)
              · sym =>
                  fsteps
                  tactic => exact ⟨by omega, cur, hPref, hml⟩
              · rcases hinv2 with ⟨hjLe, cur2, hPref2, hml2⟩
                have hcur2L : cur2.length = n.toNat := hPref2.1
                sym =>
                  fsteps_nogrp
                  · tactic =>
                      have hjLt : j.toNat < n.toNat := by assumption
                      exact (bv64_measure_sub1 hjLt hnLt64).2.2
                  · tactic =>
                      rename_i hrNew _ pNew hpNew _ hmFin
                      have hjLt : j.toNat < n.toNat := by assumption
                      obtain ⟨hj1, hj1Le, _⟩ := bv64_measure_sub1 hjLt hnLt64
                      have hsj : srcWs[j.toNat]'(by omega) = srcWs.getD j.toNat 0#64 :=
                        getElem_eq_getD srcWs 0#64 (by omega) rfl
                      have hdj : cur2[j.toNat]'(by omega) = cur2.getD j.toNat 0#64 :=
                        getElem_eq_getD cur2 0#64 (by omega) rfl
                      rw [hsj, hdj] at hrNew
                      have hStep := axpyPrefixInv_step1 hjLt hPref2 hrNew
                      subst hpNew
                      exact ⟨hj1Le, _, hj1.symm ▸ hStep, sep_cast hmFin (by ac_rfl)⟩
                  · tactic =>
                      have hjEq : j.toNat = n.toNat := by omega
                      refine hQ cur2 ml2 hcur2L hml2 fun idx => ?_
                      have h := hPref2.2 idx
                      simp only [hjEq, idx.isLt, ↓reduceIte] at h
                      exact h

public theorem bwen_vsolv_axpy_wp (Γ : Env) :
    ∀ xs m Q X, bwenVsolvAxpySpec xs m Q X → Func.wp Γ bwen_vsolv_axpy_body xs m Q X := by
  rintro ⟨dstPtr, srcPtr, scale, n, ⟨⟩⟩ mem Q X ⟨dstWs, srcWs, R, hm, hdstL, hsrcL, hn58, hQ⟩
  refine bwen_vsolv_axpy_wp_rel Γ dstPtr srcPtr scale n mem Q X dstWs srcWs R hm hdstL hsrcL hn58
    fun dstWs' m' hlen hm' hRel => hQ dstWs' m' hlen hm' fun i hS hSrc hDst => ?_
  have hNotNan := (ffma_nearestOrOverflow hS hSrc hDst).1
  exact floatResultRel_eq_pack_of_res_not_nan (hRel i) hNotNan

/-! ## 4. `bwen_vsolv_refresh_residual_wp` -/

private def RefreshGood (P : UnifiedProb) (betaWs : List (BitVec 64)) (Mr : Rat) : Prop :=
  0 ≤ Mr ∧
  (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) ∧
  (∀ i : Fin P.n,
    (P.y i).abs +
      finSum (fun j : Fin P.p => (P.X i j * f64ValRat (betaWs.getD j.val 0#64)).abs) ≤ Mr) ∧
  2 * Mr + 2 * (P.p : Rat) * eta64 < pow2Z 900

private def refreshRowInv (P : UnifiedProb) (betaWs : List (BitVec 64))
    (j : Nat) (rCur : List (BitVec 64)) : Prop :=
  j ≤ P.p ∧ rCur.length = P.n ∧
  ∀ (Mr : Rat), RefreshGood P betaWs Mr →
    let β : RVec P.p := fun k => f64ValRat (betaWs.getD k.val 0#64)
    ∀ i : Fin P.n,
      let E := P.y i - rangeSum 0 j (fun k => P.X i k * β k)
      let A := (P.y i).abs + rangeSum 0 j (fun k => (P.X i k * β k).abs)
      f64IsFinite (rCur.getD i.val 0#64) = true ∧
      (f64ValRat (rCur.getD i.val 0#64) - E).abs ≤
        (ratPow (1 + u64) j - 1) * A + fmaEtaCoeff u64 j * eta64

private theorem rangeSum_le_finSum_nonneg {p : Nat} (j : Nat) {f : Fin p → Rat}
    (hf : ∀ k, 0 ≤ f k) : rangeSum 0 j f ≤ finSum f := by
  unfold rangeSum
  refine finSum_le fun k => ?_
  split
  · exact Rat.le_refl
  · exact hf k

private theorem rangeSum_abs_le {p : Nat} (j : Nat) (f : Fin p → Rat) :
    (rangeSum 0 j f).abs ≤ rangeSum 0 j (fun k => (f k).abs) := by
  unfold rangeSum
  refine Rat.le_trans (finSum_abs_le_l1 _) ?_
  unfold l1Norm
  refine finSum_le fun k => ?_
  dsimp only
  split
  · exact Rat.le_refl
  · rw [show (0 : Rat).abs = 0 by decide]; exact Rat.le_refl

private theorem refreshRowInv_init {P : UnifiedProb} {yWs betaWs rCur : List (BitVec 64)}
    (hrL : rCur.length = P.n)
    (hY : ∀ i : Fin P.n,
      f64IsFinite (yWs.getD i.val 0#64) = true ∧ f64ValRat (yWs.getD i.val 0#64) = P.y i)
    (hCopy : ∀ i : Fin P.n, rCur.getD i.val 0#64 = yWs.getD i.val 0#64) :
    refreshRowInv P betaWs 0 rCur := by
  refine ⟨Nat.zero_le _, hrL, fun _ _ i => ?_⟩
  rw [hCopy i, rangeSum_empty, rangeSum_empty, (hY i).2, ratPow_zero, fmaEtaCoeff]
  refine ⟨(hY i).1, ?_⟩
  rw [show P.y i - 0 = P.y i by grind, show P.y i - P.y i = 0 by grind,
    show (0 : Rat).abs = 0 by decide]
  grind

private theorem refreshRowInv_step_zero {P : UnifiedProb} {betaWs rCur : List (BitVec 64)}
    {j : Nat} (hj : j < P.p) (hInv : refreshRowInv P betaWs j rCur)
    (hZero : fcmpLeaf .ne .d (betaWs.getD j 0#64) 0#64 = false) :
    refreshRowInv P betaWs (j + 1) rCur := by
  rcases hInv with ⟨_, hrL, hRows⟩
  refine ⟨by omega, hrL, fun Mr hGood i => ?_⟩
  have hbjF : f64IsFinite (betaWs.getD j 0#64) = true := hGood.2.1 ⟨j, hj⟩
  have hbj0 : f64ValRat (betaWs.getD j 0#64) = 0 := by
    by_cases h0 : f64ValRat (betaWs.getD j 0#64) = 0
    · exact h0
    · exfalso
      have ht := (fcmpLeaf_ne_zero_iff hbjF).mpr h0
      exact Bool.false_ne_true (hZero.symm.trans ht)
  obtain ⟨hrF, hrErr⟩ := hRows Mr hGood i
  refine ⟨hrF, ?_⟩
  dsimp only at hrErr ⊢
  rw [rangeSum_step (Nat.zero_le j) hj, rangeSum_step (Nat.zero_le j) hj]
  have hz1 : P.X i ⟨j, hj⟩ * f64ValRat (betaWs.getD j 0#64) = 0 := by rw [hbj0]; grind
  rw [hz1, show (0 : Rat).abs = 0 by decide]
  have hA_nn : 0 ≤ (P.y i).abs + rangeSum 0 j
      (fun k => (P.X i k * f64ValRat (betaWs.getD k.val 0#64)).abs) := by
    have h1 := rat_abs_nonneg (P.y i)
    have h2 := rangeSum_nonneg (p := P.p) (g0 := 0) (g1 := j)
      (f := fun k => (P.X i k * f64ValRat (betaWs.getD k.val 0#64)).abs)
      (fun k _ _ => rat_abs_nonneg _)
    grind
  have hPowMono := ratPow_mono_of_ge_one (by have := u64_pos; grind : 1 ≤ 1 + u64) (Nat.le_succ j)
  have hEtaMono := fmaEtaCoeff_le_succ (Rat.le_of_lt u64_pos) j
  have hm1 := Rat.mul_le_mul_of_nonneg_right (by grind : ratPow (1 + u64) j - 1 ≤
    ratPow (1 + u64) (j + 1) - 1) hA_nn
  have hm2 := Rat.mul_le_mul_of_nonneg_right hEtaMono (Rat.le_of_lt eta64_pos)
  grind

private theorem refreshRowInv_step_axpy {P : UnifiedProb}
    {betaWs xjWs rCur rNext : List (BitVec 64)}
    {j : Nat} (hj : j < P.p) (hInv : refreshRowInv P betaWs j rCur)
    (hrNextL : rNext.length = P.n)
    (hXCol : ∀ i : Fin P.n,
      f64IsFinite (xjWs.getD i.val 0#64) = true ∧ f64ValRat (xjWs.getD i.val 0#64) = P.X i ⟨j, hj⟩)
    (hAxpy : ∀ i : Fin P.n,
      f64IsFinite (betaWs.getD j 0#64 ^^^ 0x8000000000000000#64) = true →
      f64IsFinite (xjWs.getD i.val 0#64) = true →
      f64IsFinite (rCur.getD i.val 0#64) = true →
      rNext.getD i.val 0#64 =
        f64Fma (betaWs.getD j 0#64 ^^^ 0x8000000000000000#64)
          (xjWs.getD i.val 0#64) (rCur.getD i.val 0#64)) :
    refreshRowInv P betaWs (j + 1) rNext := by
  rcases hInv with ⟨_, _, hRows⟩
  refine ⟨by omega, hrNextL, fun Mr hGood i => ?_⟩
  obtain ⟨hrF, hrErr⟩ := hRows Mr hGood i
  rcases hGood with ⟨_, hβFin, hMr, hBd⟩
  have hbjF : f64IsFinite (betaWs.getD j 0#64) = true := hβFin ⟨j, hj⟩
  have hnegF : f64IsFinite (betaWs.getD j 0#64 ^^^ 0x8000000000000000#64) = true := by
    rw [f64IsFinite_fneg]; exact hbjF
  have hnegV : f64ValRat (betaWs.getD j 0#64 ^^^ 0x8000000000000000#64) =
      -f64ValRat (betaWs.getD j 0#64) := f64ValRat_neg _
  have ⟨hxiF, hxiV⟩ := hXCol i
  have hEq : rNext.getD i.val 0#64 =
      f64Fma (betaWs.getD j 0#64 ^^^ 0x8000000000000000#64)
        (xjWs.getD i.val 0#64) (rCur.getD i.val 0#64) := hAxpy i hnegF hxiF hrF
  have ⟨hNotNan, _⟩ := ffma_nearestOrOverflow hnegF hxiF hrF
  have hRel : floatResultRel .d (UnpackedFloat.fma .binary64
      (unpackFloat .d (betaWs.getD j 0#64 ^^^ 0x8000000000000000#64))
      (unpackFloat .d (xjWs.getD i.val 0#64))
      (unpackFloat .d (rCur.getD i.val 0#64))) (rNext.getD i.val 0#64) := by
    unfold floatResultRel
    rw [hNotNan]
    exact hEq
  have hpM : P.p ≤ bwenMaxDim := P.hp.2
  have hcLe : fmaEtaCoeff u64 j ≤ 2 * (P.p : Rat) := by
    have hj21 : j ≤ 2 ^ 21 := by unfold bwenMaxDim at hpM; omega
    have h1 := fmaEtaCoeff_u64_le_two_mul hj21
    have h2 : (j : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr (by omega)
    grind
  let β : RVec P.p := fun k => f64ValRat (betaWs.getD k.val 0#64)
  let E0 := P.y i - rangeSum 0 j (fun k => P.X i k * β k)
  let A0 := (P.y i).abs + rangeSum 0 j (fun k => (P.X i k * β k).abs)
  have hA0_nn : 0 ≤ A0 := by
    have h1 := rat_abs_nonneg (P.y i)
    have h2 := rangeSum_nonneg (p := P.p) (g0 := 0) (g1 := j)
      (f := fun k => (P.X i k * β k).abs) (fun k _ _ => rat_abs_nonneg _)
    dsimp only [A0]; grind
  have hE0_abs : E0.abs ≤ A0 := by
    have h1 := rat_abs_add_le (P.y i) (-(rangeSum 0 j (fun k => P.X i k * β k)))
    rw [rat_abs_neg, show P.y i + -(rangeSum 0 j (fun k => P.X i k * β k)) = E0 by
      dsimp only [E0]; grind] at h1
    have h2 := rangeSum_abs_le j (fun k => P.X i k * β k)
    dsimp only [A0]; grind
  have hProdEq : f64ValRat (betaWs.getD j 0#64 ^^^ 0x8000000000000000#64) *
      f64ValRat (xjWs.getD i.val 0#64) = -(P.X i ⟨j, hj⟩ * β ⟨j, hj⟩) := by
    rw [hnegV, hxiV]; dsimp only [β]; grind
  have hProdAbs : (f64ValRat (betaWs.getD j 0#64 ^^^ 0x8000000000000000#64) *
      f64ValRat (xjWs.getD i.val 0#64)).abs = (P.X i ⟨j, hj⟩ * β ⟨j, hj⟩).abs := by
    rw [hProdEq, rat_abs_neg]
  have hA1Le : A0 + (f64ValRat (betaWs.getD j 0#64 ^^^ 0x8000000000000000#64) *
      f64ValRat (xjWs.getD i.val 0#64)).abs ≤ Mr := by
    rw [hProdAbs]
    have hstep : A0 + (P.X i ⟨j, hj⟩ * β ⟨j, hj⟩).abs =
        (P.y i).abs + rangeSum 0 (j + 1) (fun k => (P.X i k * β k).abs) := by
      rw [rangeSum_step (Nat.zero_le j) hj]; dsimp only [A0]; grind
    rw [hstep]
    have hle := rangeSum_le_finSum_nonneg (j + 1) (f := fun k => (P.X i k * β k).abs)
      (fun k => rat_abs_nonneg _)
    have hmi := hMr i
    dsimp only [β] at hle; grind
  have hSt := fma_acc_step hpM (by omega) hcLe hnegF hxiF hrF hA0_nn hE0_abs hrErr hA1Le hBd hRel
  refine ⟨hSt.2.1, ?_⟩
  have hE1 : E0 + f64ValRat (betaWs.getD j 0#64 ^^^ 0x8000000000000000#64) *
      f64ValRat (xjWs.getD i.val 0#64) =
      P.y i - rangeSum 0 (j + 1) (fun k => P.X i k * β k) := by
    rw [hProdEq, rangeSum_step (Nat.zero_le j) hj]; dsimp only [E0]; grind
  have hA1 : A0 + (f64ValRat (betaWs.getD j 0#64 ^^^ 0x8000000000000000#64) *
      f64ValRat (xjWs.getD i.val 0#64)).abs =
      (P.y i).abs + rangeSum 0 (j + 1) (fun k => (P.X i k * β k).abs) := by
    rw [hProdAbs, rangeSum_step (Nat.zero_le j) hj]; dsimp only [A0]; grind
  have hErr' := hSt.2.2.1
  rw [hE1, hA1] at hErr'
  exact hErr'

private theorem refreshRowInv_finish {P : UnifiedProb} {betaWs rCur : List (BitVec 64)}
    (hInv : refreshRowInv P betaWs P.p rCur) :
    ∀ (Mr : Rat),
      0 ≤ Mr →
      (∀ j : Fin P.p, f64IsFinite (betaWs.getD j.val 0#64) = true) →
      let β : RVec P.p := fun j => f64ValRat (betaWs.getD j.val 0#64)
      (∀ i : Fin P.n, (P.y i).abs + finSum (fun j : Fin P.p => (P.X i j * β j).abs) ≤ Mr) →
      2 * Mr + 2 * (P.p : Rat) * eta64 < pow2Z 900 →
      ∀ i : Fin P.n,
        f64IsFinite (rCur.getD i.val 0#64) = true ∧
        (f64ValRat (rCur.getD i.val 0#64) - P.res β i).abs ≤
          2 * (P.p : Rat) * u64 * Mr + 2 * (P.p : Rat) * eta64 := by
  intro Mr hMrNN hβFin β hMr hBd i
  obtain ⟨hrF, hrErr⟩ := hInv.2.2 Mr ⟨hMrNN, hβFin, hMr, hBd⟩ i
  refine ⟨hrF, ?_⟩
  rw [rangeSum_full, rangeSum_full] at hrErr
  have hpM : P.p ≤ bwenMaxDim := P.hp.2
  have hp21 : P.p ≤ 2 ^ 21 := by unfold bwenMaxDim at hpM; omega
  have hpowLe := ratPow_one_add_u64_sub_one_le hp21
  have hetaLe := fmaEtaCoeff_u64_le_two_mul hp21
  have hpowNN : 0 ≤ ratPow (1 + u64) P.p - 1 := by
    have := ratPow_one_add_u64_ge_one P.p; grind
  have hm1 := Rat.mul_le_mul_of_nonneg_left (hMr i) hpowNN
  have hm2 := Rat.mul_le_mul_of_nonneg_right hpowLe hMrNN
  have hm3 := Rat.mul_le_mul_of_nonneg_right hetaLe (Rat.le_of_lt eta64_pos)
  have hresEq : P.y i - finSum (fun k => P.X i k * β k) = P.res β i := rfl
  rw [hresEq] at hrErr
  grind

set_option maxHeartbeats 600000 in
/-- `bwen_vsolv_refresh_residual` satisfies `bwenVsolvRefreshResidualSpec`. -/
public theorem bwen_vsolv_refresh_residual_wp (Γ : Env)
    (hAxpy : Γ.Has "bwen_vsolv_axpy" bwenVsolvAxpySpec) :
    ∀ xs m Q X, bwenVsolvRefreshResidualSpec xs m Q X →
      Func.wp Γ bwen_vsolv_refresh_residual_body xs m Q X := by
  rintro ⟨probPtr, betaPtr, rPtr, ⟨⟩⟩ mem Q X
    ⟨ps, pb, P, betaWs, rWs, R, hm, hVal, hbetaL, hrL, hQ⟩
  unfold Func.wp bwen_vsolv_refresh_residual_body
  have hPn : ps.n.toNat = P.n := hVal.1
  have hPp : ps.p.toNat = P.p := hVal.2.1
  have hPnMax : P.n ≤ bwenMaxDim := P.hn.2
  have hPpMax : P.p ≤ bwenMaxDim := P.hp.2
  have hPnLt64 : P.n < 2 ^ 64 := by unfold bwenMaxDim at hPnMax; omega
  have hPpLt64 : P.p < 2 ^ 64 := by unfold bwenMaxDim at hPpMax; omega
  have hXLen : pb.xWs.length = P.n * P.p := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hVal; exact h
  have hYLen : pb.yWs.length = P.n := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hVal; exact h
  have hXVal : ∀ (i : Fin P.n) (j : Fin P.p),
      f64IsFinite (pb.xWs.getD (j.val * P.n + i.val) 0#64) = true ∧
      f64ValRat (pb.xWs.getD (j.val * P.n + i.val) 0#64) = P.X i j := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hVal; exact h
  have hYVal : ∀ i : Fin P.n,
      f64IsFinite (pb.yWs.getD i.val 0#64) = true ∧ f64ValRat (pb.yWs.getD i.val 0#64) = P.y i := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hVal; exact h
  let Rrest : Mem 64 → Prop :=
    array64 ps.pLamPos pb.lpWs ⋆ array64 ps.pLamNeg pb.lnWs ⋆
    array64 ps.pRho pb.rhoWs ⋆ array64 ps.pLo pb.loWs ⋆ array64 ps.pHi pb.hiWs ⋆
    (if ps.nGroups = 0#64 then emp
     else array (t := i32) ps.pGroupPtr pb.gPtrWs ⋆
          array (t := i32) ps.pGroupKind pb.gKindWs ⋆
          array64 ps.pGroupW pb.gWws) ⋆ R
  have hMemEq : ∀ (rCur : List (BitVec 64)) (m0 : Mem 64),
      (ProbMem probPtr ps pb ⋆ array64 betaPtr betaWs ⋆ array64 rPtr rCur ⋆ R) m0 ↔
      (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
          ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
        array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
        array64 betaPtr betaWs ⋆ array64 rPtr rCur ⋆ Rrest) m0 := by
    intro rCur m0
    unfold ProbMem BwenProbMem BwenProbStruct.toWords
    dsimp only [Rrest]
    constructor <;> intro h <;> exact sep_cast h (by ac_rfl)
  have hm0 := (hMemEq rWs mem).mp hm
  clear hm
  sym =>
    fsteps_nogrp
    ftactic =>
      -- Loop 1: `while (i < n) { r[i] = prob->y[i]; i = i + 1; }`
      refine wp_loop_inv_mu (ts := [i64])
        (fun (i, ()) m1 => i.toNat ≤ P.n ∧
          ∃ rCur : List (BitVec 64), rCur.length = P.n ∧
            (∀ idx : Fin P.n, idx.val < i.toNat →
              rCur.getD idx.val 0#64 = pb.yWs.getD idx.val 0#64) ∧
            (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
                ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
              array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
              array64 betaPtr betaWs ⋆ array64 rPtr rCur ⋆ Rrest) m1)
        (fun (i, ()) => P.n - i.toNat)
        (fun J1 hJ1 => ?_) (fun J1 (i, ()) m1 hinv1 ih1 => ?_)
      · sym =>
          fsteps
          tactic => exact ⟨Nat.zero_le _, rWs, hrL, fun _ h => by simp at h, hm0⟩
      · rcases hinv1 with ⟨hiLe, rCur, hrCurL, hCopied, hm1⟩
        sym =>
          fsteps_nogrp
          · tactic =>
              have hiLt : i.toNat < P.n := hPn ▸ (by assumption)
              exact (bv64_measure_sub1 hiLt hPnLt64).2.2
          · tactic =>
              rename_i _ pNew hpNew hpL hmFin
              have hiLt : i.toNat < P.n := hPn ▸ (by assumption)
              obtain ⟨hi1, hi1Le, _⟩ := bv64_measure_sub1 hiLt hPnLt64
              refine ⟨hi1Le, pNew, hpL.trans hrCurL, fun idx hidx => ?_, sep_cast hmFin (by ac_rfl)⟩
              rw [hpNew]
              rw [hi1] at hidx
              by_cases hik : idx.val = i.toNat
              · rw [hik, getD_set_self rCur i.toNat _ 0#64 (by omega)]
                exact getElem_eq_getD pb.yWs 0#64 (by omega) rfl
              · rw [getD_set_ne rCur i.toNat idx.val _ 0#64 hik]
                exact hCopied idx (by omega)
          · ftactic =>
              have hiEq : i.toNat = P.n := by omega
              have hInitRow : refreshRowInv P betaWs 0 rCur :=
                refreshRowInv_init hrCurL hYVal (fun idx => hCopied idx (by omega))
              -- Loop 2: `while (j < p)`
              refine wp_loop_inv_mu (ts := [i64])
                (fun (j, ()) m2 =>
                  ∃ r2 : List (BitVec 64),
                    refreshRowInv P betaWs j.toNat r2 ∧
                    (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY, ps.pLamPos, ps.pLamNeg,
                        ps.pRho, ps.pLo, ps.pHi, ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
                      array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
                      array64 betaPtr betaWs ⋆ array64 rPtr r2 ⋆ Rrest) m2)
                (fun (j, ()) => P.p - j.toNat)
                (fun J2 hJ2 => ?_) (fun J2 (j, ()) m2 hinv2 ih2 => ?_)
              · sym =>
                  fsteps
                  tactic => exact ⟨rCur, hInitRow, hm1⟩
              · rcases hinv2 with ⟨r2, hRow2, hm2⟩
                have hjLe2 : j.toNat ≤ P.p := hRow2.1
                have hr2L : r2.length = P.n := hRow2.2.1
                sym =>
                  fsteps_nogrp
                  · -- Loop body `j < p`: join block after `if (bj != 0.0)`
                    fstep
                    ftactic =>
                      have hjLt : j.toNat < P.p := hPp ▸ (by assumption)
                      have hJoinOk : ∀ (rNext : List (BitVec 64)) (mNext : Mem 64),
                          refreshRowInv P betaWs (j.toNat + 1) rNext →
                          (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY,
                              ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi,
                              ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
                            array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
                            array64 betaPtr betaWs ⋆ array64 rPtr rNext ⋆ Rrest) mNext →
                          J () mNext := by
                        intro rNext mNext hRowNext hmNext
                        apply hJ () mNext
                        sym =>
                          fsteps
                          · tactic => exact (bv64_measure_sub1 hjLt hPpLt64).2.2
                          · tactic =>
                              have hj1 := (bv64_measure_sub1 hjLt hPpLt64).1
                              exact ⟨rNext, hj1.symm ▸ hRowNext, hmNext⟩
                      clear hJ
                      sym =>
                        fsteps_nogrp
                        · -- Branch `bj != 0.0`: call `bwen_vsolv_axpy(r, prob->X + j * n, -bj, n)`
                          ftactic =>
                            let xjOff : Nat := j.toNat * P.n
                            have hxjMul : (j * ps.n).toNat = xjOff := by
                              rw [BitVec.toNat_mul, hPn]
                              have h1 := Nat.mul_le_mul (show j.toNat ≤ 1048576 by
                                unfold bwenMaxDim at hPpMax; omega)
                                (show P.n ≤ 1048576 by unfold bwenMaxDim at hPnMax; omega)
                              exact Nat.mod_eq_of_lt (by omega)
                            have hxjAddr : ps.pX + BitVec.ofNat 64 (8 * xjOff) =
                                ps.pX + (j * ps.n) * 8#64 :=
                              (addr_mul8 ps.pX (j * ps.n) xjOff hxjMul).symm
                            have hxjBound : xjOff + P.n ≤ pb.xWs.length := by
                              dsimp only [xjOff]
                              have h1 : (j.toNat + 1) * P.n ≤ P.p * P.n :=
                                Nat.mul_le_mul_right P.n (by omega)
                              rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm P.p P.n] at h1; omega
                            let xjWs : List (BitVec 64) := (pb.xWs.drop xjOff).take P.n
                            have hxjWsL : xjWs.length = P.n := by
                              dsimp only [xjWs]; simp; omega
                            let Rxj : Mem 64 → Prop :=
                              array64 ps.pX (pb.xWs.take xjOff) ⋆
                              array64 (ps.pX + BitVec.ofNat 64 (8 * (xjOff + P.n)))
                                (pb.xWs.drop (xjOff + P.n))
                            have hSliceEq : array64 ps.pX pb.xWs =
                                (array64 (ps.pX + (j * ps.n) * 8#64) xjWs ⋆ Rxj) := by
                              dsimp only [xjWs, Rxj]
                              rw [array64_slice_out ps.pX pb.xWs xjOff P.n hxjBound, hxjAddr]
                            let Rax : Mem 64 → Prop :=
                              array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY,
                                  ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi,
                                  ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
                                Rxj ⋆ array64 ps.pY pb.yWs ⋆ array64 betaPtr betaWs ⋆ Rrest
                            have hmAx : (array64 rPtr r2 ⋆
                                array64 (ps.pX + (j * ps.n) * 8#64) xjWs ⋆ Rax) m2 := by
                              rw [hSliceEq] at hm2; dsimp only [Rax]; exact sep_cast hm2 (by ac_rfl)
                            have hgbj : betaWs[j.toNat]'(by omega) = betaWs.getD j.toNat 0#64 :=
                              getElem_eq_getD betaWs 0#64 (by omega) rfl
                            have hxjCol : ∀ i : Fin P.n,
                                f64IsFinite (xjWs.getD i.val 0#64) = true ∧
                                f64ValRat (xjWs.getD i.val 0#64) = P.X i ⟨j.toNat, hjLt⟩ := by
                              intro i
                              have hget : xjWs.getD i.val 0#64 =
                                  pb.xWs.getD (xjOff + i.val) 0#64 := by
                                rw [getD_eq_getElem _ _ _ (by omega)]
                                dsimp only [xjWs]
                                rw [List.getElem_take, List.getElem_drop]
                                exact getElem_eq_getD pb.xWs 0#64 (by omega) rfl
                              rw [hget]; exact hXVal i ⟨j.toNat, hjLt⟩
                            refine head_wp_call
                              (vs := (rPtr, ps.pX + (j * ps.n) * 8#64,
                                betaWs[j.toNat]'(by omega) ^^^ 0x8000000000000000#64, ps.n, ()))
                              rfl
                              (hAxpy (rPtr, ps.pX + (j * ps.n) * 8#64,
                                betaWs[j.toNat]'(by omega) ^^^ 0x8000000000000000#64, ps.n, ())
                                m2 _ X
                                ⟨r2, xjWs, Rax, hmAx, by omega, by omega,
                                  by unfold bwenMaxDim at hPnMax; omega,
                                  fun rNext mNext hrNextL hmNext hFmaEq => ?_⟩)
                            have hRowNext : refreshRowInv P betaWs (j.toNat + 1) rNext := by
                              refine refreshRowInv_step_axpy hjLt hRow2 (by omega) hxjCol ?_
                              intro i hS hSrc hDst
                              have hfi := hFmaEq ⟨i.val, by omega⟩ (hgbj ▸ hS) hSrc hDst
                              rwa [hgbj] at hfi
                            have hmBack : (array64 probPtr [ps.n, ps.p, ps.nGroups, ps.pX, ps.pY,
                                  ps.pLamPos, ps.pLamNeg, ps.pRho, ps.pLo, ps.pHi,
                                  ps.pGroupPtr, ps.pGroupKind, ps.pGroupW] ⋆
                                array64 ps.pX pb.xWs ⋆ array64 ps.pY pb.yWs ⋆
                                array64 betaPtr betaWs ⋆ array64 rPtr rNext ⋆ Rrest) mNext := by
                              rw [hSliceEq]; dsimp only [Rax] at hmNext
                              exact sep_cast hmNext (by ac_rfl)
                            sym =>
                              fsteps
                              tactic => exact hJoinOk rNext mNext hRowNext hmBack
                        · -- Branch `bj == 0.0`: skip AXPY
                          tactic =>
                            have hgbj : betaWs[j.toNat]'(by omega) = betaWs.getD j.toNat 0#64 :=
                              getElem_eq_getD betaWs 0#64 (by omega) rfl
                            have hcf : fcmpLeaf .ne .d (betaWs.getD j.toNat 0#64) 0#64 = false := by
                              rw [← hgbj]; exact by assumption
                            exact hJoinOk r2 m2 (refreshRowInv_step_zero hjLt hRow2 hcf) hm2
                  · -- Exit Loop 2 (`j = p`)
                    tactic =>
                      have hjEq : j.toNat = P.p := by omega
                      exact hQ r2 m2 hr2L ((hMemEq r2 m2).mpr hm2)
                        (refreshRowInv_finish (hjEq ▸ hRow2))

#assert_std3 bwen_vsolv_dot_wp
#assert_std3 bwen_vsolv_axpy_wp
#assert_std3 bwen_vsolv_refresh_residual_wp

end LeanQbe.T.Examples.NumOpt.Proofs.Solver.BlasKernels
