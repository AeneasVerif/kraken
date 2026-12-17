/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.CompleteSpecs
public import LeanQbe.T.Examples.NumOpt.Spec.L0.L0RscAndCoercive
public import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.LeafPrimalKMathBase
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Card.LeafCcdCardMath
import LeanQbe.T.Examples.NumOpt.Proofs.L0.L0Solver.LeafMath
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.L0Card.LeafPrimalKMath`: Support-`K` Outward Primal Interval Math (`<= std3`)

Pure rational & binary64 outward-rounding error bounds (zero C0 stepping, zero `sorry`, `<= std3`)
for the sparse column-major interval `bwen_l0_card_primal_upper` proof in `LeafPrimalKComp.lean`.
Works for all `0 ≤ K ≤ p` and all `Rg.ρMin ≥ 0` (including `ρ = 0` Pure BSS).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafPrimalKMath

open LeanQbe.T Float.Model
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs.L0CardSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.CompleteSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafCcdCardMath
open LeanQbe.T.Examples.NumOpt.Proofs.L0Solver.LeafMath

open LeafPrimalKMathBase

public section

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩

theorem pu_fit_step_math {n p K : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    (hnMax : n ≤ bwenMaxDim) (hpMax : p ≤ l0CardMaxP) (hKp : K ≤ p)
    {i : Nat} (hiLt : i < n) {resEx rLo rHi ra fitEx fitHi : Rat}
    (hresExBd : resEx.abs ≤ l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β)
    (hrLo1 : resEx - (K : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β ≤ rLo) (hrLo2 : rLo ≤ resEx)
    (hrHi1 : resEx ≤ rHi) (hrHi2 : rHi ≤ resEx + (K : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β)
    (hraDef : ra = if rLo.abs > rHi.abs then rLo.abs else rHi.abs)
    (hfitExNN : 0 ≤ fitEx)
    (hfitExUb : fitEx ≤ (i : Rat) * ratSq (l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β))
    (hfitLo : fitEx ≤ fitHi)
    (hfitHi : fitHi ≤ fitEx + (i : Rat) * (puFitRowAct K Rg.M_X Rg.M_y Rg.M_β +
      puFitAddStep n K Rg.M_X Rg.M_y Rg.M_β)) :
    ratSq resEx ≤ ratSq ra ∧ (ra * ra).abs ≤ pow2Z 950 ∧
    ∀ sq : Rat, ra * ra ≤ sq → sq ≤ ra * ra + 4 * u64 * (ra * ra).abs + 4 * eta64 →
      (fitHi + sq).abs ≤ pow2Z 950 ∧
      ∀ fitN : Rat, fitHi + sq ≤ fitN →
        fitN ≤ fitHi + sq + 4 * u64 * (fitHi + sq).abs + 4 * eta64 →
        fitEx + ratSq resEx ≤ fitN ∧
        fitN ≤ fitEx + ratSq resEx + ((i + 1 : Nat) : Rat) *
          (puFitRowAct K Rg.M_X Rg.M_y Rg.M_β + puFitAddStep n K Rg.M_X Rg.M_y Rg.M_β) := by
  let mr := l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β
  let r2m := puR2Max K Rg.M_X Rg.M_y Rg.M_β
  let dra := (K : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β
  have hMrNN := pu_mrK_nonneg K Rg.hMX Rg.hMy Rg.hMβ
  have hdraNN : 0 ≤ dra := r_mn r_nn
    (r_an (r_mn (r_mn (r_nle 0 10 rfl) r_u_nn) hMrNN) (r_mn (r_nle 0 10 rfl) r_e_nn))
  have hradNN : 0 ≤ ra := by rw [hraDef]; split; exact rat_abs_nonneg _; exact rat_abs_nonneg _
  have hraUb : ra ≤ resEx.abs + dra := by
    have hL : rLo.abs ≤ resEx.abs + dra := by
      rw [rat_abs_le_iff]; constructor
      · have hneg : -resEx.abs ≤ resEx := by
          have h := Rat.neg_le_neg (rat_neg_le_abs resEx); rwa [Rat.neg_neg] at h
        rw [show -(resEx.abs + dra) = -resEx.abs - dra by rw [Rat.sub_eq_add_neg, Rat.neg_add]]
        exact r_tr (r_sub_le hneg Rat.le_refl) hrLo1
      · exact r_tr hrLo2 (r_tr (rat_le_abs resEx) (r_le_add_r hdraNN))
    have hH : rHi.abs ≤ resEx.abs + dra := by
      rw [rat_abs_le_iff]; constructor
      · have h1 := r_tr (by have h := Rat.neg_le_neg (rat_neg_le_abs resEx); rwa [Rat.neg_neg] at h)
          hrHi1
        exact r_tr (Rat.neg_le_neg (r_le_add_r (a := resEx.abs) hdraNN)) h1
      · exact r_tr hrHi2 (r_ar (rat_le_abs resEx))
    rw [hraDef]; split; exact hL; exact hH
  have hraMax : ra ≤ mr + (K : Rat) * (20 * u64 * mr + 20 * eta64) := by
    have hdraLe : dra ≤ (K : Rat) * (20 * u64 * mr + 20 * eta64) := by
      dsimp only [dra]; unfold puDeltaRStep; dsimp only [mr]
      exact r_ml (r_add_le (r_mr (r_mr (r_nle 10 20 rfl) r_u_nn) hMrNN)
        (r_mr (r_nle 10 20 rfl) r_e_nn)) r_nn
    exact r_tr hraUb (r_add_le hresExBd hdraLe)
  have hraSqGe : ratSq resEx ≤ ratSq ra := by
    have hab : resEx.abs ≤ ra := by
      have hLge : -resEx ≤ rLo.abs := r_tr (Rat.neg_le_neg hrLo2) (rat_neg_le_abs rLo)
      have hHge : resEx ≤ rHi.abs := r_tr hrHi1 (rat_le_abs rHi)
      rw [hraDef, rat_abs_eq resEx]
      by_cases hgt : rLo.abs > rHi.abs
      · simp only [hgt, ↓reduceIte]
        by_cases hp : 0 ≤ resEx
        · simp only [hp, ↓reduceIte]; exact r_tr hHge (Rat.le_of_lt hgt)
        · simp only [hp, ↓reduceIte]; exact hLge
      · simp only [hgt, ↓reduceIte]
        have hle : rLo.abs ≤ rHi.abs := Rat.not_lt.mp hgt
        by_cases hp : 0 ≤ resEx
        · simp only [hp, ↓reduceIte]; exact hHge
        · simp only [hp, ↓reduceIte]; exact r_tr hLge hle
    exact rat_sq_le_sq_of_abs_le (by rw [r_abs_nn hradNN]; exact hab)
  have hraSqLeR2 : ratSq ra ≤ r2m := by
    dsimp only [r2m]; unfold puR2Max; exact r_sq_mono hradNN hraMax
  have hraSqDiff : ratSq ra ≤ ratSq resEx + 2 * mr * dra + ratSq dra := by
    have h1 := r_sq_mono hradNN hraUb
    rw [r_sq_add, rat_abs_sq] at h1
    exact r_tr h1 (r_ar (r_al (r_mr (r_ml hresExBd (r_nle 0 2 rfl)) hdraNN)))
  have hr2m832 : r2m ≤ pow2Z 832 := pu_r2Max_le_pow832 Rg hpMax hKp
  have hr2mNN : 0 ≤ r2m := ratSq_nonneg _
  have hraAbs : (ra * ra).abs = ratSq ra := r_abs_nn (ratSq_nonneg ra)
  have hra950 : (ra * ra).abs ≤ pow2Z 950 := by
    rw [hraAbs]; exact r_tr hraSqLeR2 (r_tr hr2m832 (pow2Z_le_of_le (by decide)))
  refine ⟨hraSqGe, hra950, fun sq hsqLo hsqHi => ?_⟩
  rw [hraAbs] at hsqHi
  have h4r2 : 4 * u64 * ratSq ra ≤ 4 * u64 * r2m := r_ml hraSqLeR2 (r_mn (r_nle 0 4 rfl) r_u_nn)
  have hsqUb : sq ≤ ratSq resEx + puFitRowAct K Rg.M_X Rg.M_y Rg.M_β := by
    have hsqE : ra * ra = ratSq ra := rfl
    rw [hsqE] at hsqHi; unfold puFitRowAct; dsimp only [mr, r2m, dra] at hraSqDiff h4r2 ⊢
    have h1 := r_tr hsqHi (r_ar (r_add_le hraSqDiff h4r2))
    rwa [show ratSq resEx + 2 * mr * dra + ratSq dra + 4 * u64 * r2m + 4 * eta64 =
      ratSq resEx + (2 * mr * dra + ratSq dra + 4 * u64 * r2m + 4 * eta64) by ac_rfl] at h1
  have hsqLeR2 : sq ≤ r2m + 4 * u64 * r2m + 4 * eta64 :=
    r_tr hsqHi (r_ar (r_add_le hraSqLeR2 h4r2))
  have hMrDraSq : ratSq mr + 2 * mr * dra + ratSq dra ≤ r2m := card_mr_dra_sq K Rg
  have hn20N : n ≤ 1048576 := hnMax
  have hn20 : (n : Rat) ≤ 1048576 := Rat.natCast_le_natCast.mpr hn20N
  have hi1LeN : ((i + 1 : Nat) : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr hiLt
  have hnr2NN : 0 ≤ (n : Rat) * r2m := r_mn r_nn hr2mNN
  have hFitSumUb : fitHi + sq ≤ (n : Rat) * r2m +
      (n : Rat) * (4 * u64 * r2m + 5 * u64 * ((n : Rat) * r2m) + 9 * eta64) := by
    have h1 : fitHi ≤ (i : Rat) * r2m +
        (i : Rat) * (4 * u64 * r2m + 5 * u64 * ((n : Rat) * r2m) + 9 * eta64) := by
      have hm := r_ml hMrDraSq (r_nn (n := i))
      have ha := r_tr hfitHi (r_ar hfitExUb)
      unfold puFitRowAct puFitAddStep at ha; dsimp only [mr, r2m, dra] at hm ha ⊢
      have heq : (i : Rat) * ratSq mr + (i : Rat) * (2 * mr * dra + ratSq dra + 4 * u64 * r2m +
            4 * eta64 + (5 * u64 * ((n : Rat) * r2m) + 5 * eta64)) =
          (i : Rat) * (ratSq mr + 2 * mr * dra + ratSq dra) +
          (i : Rat) * (4 * u64 * r2m + 5 * u64 * ((n : Rat) * r2m) + 9 * eta64) := by
        rw [show (9 : Rat) * eta64 = 4 * eta64 + 5 * eta64 by
          rw [← r_nadd 4 5 9 rfl, Rat.add_mul]]
        simp only [Rat.mul_add]; ac_rfl
      rw [heq] at ha; exact r_tr ha (r_ar hm)
    let T : Rat := 4 * u64 * r2m + 5 * u64 * ((n : Rat) * r2m) + 9 * eta64
    have htermNN : 0 ≤ T := r_an (r_an (r_mn r_4u_nn hr2mNN)
      (r_mn (r_mn (r_nle 0 5 rfl) r_u_nn) hnr2NN)) (r_mn (r_nle 0 9 rfl) r_e_nn)
    have h2 : (i : Rat) * r2m + r2m ≤ (n : Rat) * r2m :=
      r_tr (r_nat_s1 i r2m ▸ Rat.le_refl) (r_mr hi1LeN hr2mNN)
    have h3 : (i : Rat) * T + (4 * u64 * r2m + 4 * eta64) ≤ (n : Rat) * T := by
      have hle1 : 4 * u64 * r2m + 4 * eta64 ≤ T :=
        r_add_le (r_le_add_r (r_mn (r_mn (r_nle 0 5 rfl) r_u_nn) hnr2NN))
          (r_mr (r_nle 4 9 rfl) r_e_nn)
      have ha := r_al (c := (i : Rat) * T) hle1; rw [← r_nat_s1] at ha
      exact r_tr ha (r_mr hi1LeN htermNN)
    have hsum := r_add_le h1 hsqLeR2
    rw [show (i : Rat) * r2m + (i : Rat) * T + (r2m + 4 * u64 * r2m + 4 * eta64) =
      ((i : Rat) * r2m + r2m) + ((i : Rat) * T + (4 * u64 * r2m + 4 * eta64)) by ac_rfl] at hsum
    exact r_tr hsum (r_add_le h2 h3)
  have h5nu : 4 * u64 + 5 * (n : Rat) * u64 ≤ 1 / 4 := by
    have h1 := r_add_le (card_cu_n 4 1 8 rfl) (card_mu_q hn20N 5 1 8 rfl)
    rwa [r_qadd_q 1 8 1 8 1 4 rfl] at h1
  have hFitSp : (n : Rat) * r2m + (n : Rat) * (4 * u64 * r2m + 5 * u64 * ((n : Rat) * r2m) +
        9 * eta64) =
      (n : Rat) * r2m + (4 * u64 + 5 * (n : Rat) * u64) * ((n : Rat) * r2m) +
        (9 * (n : Rat) * eta64) := by simp only [Rat.mul_add, Rat.add_mul]; ac_rfl
  have h4uFit : 4 * u64 * (fitHi + sq) ≤ 5 * u64 * ((n : Rat) * r2m) + eta64 := by
    refine r_tr (r_ml (hFitSp ▸ hFitSumUb) r_4u_nn) ?_
    rw [Rat.mul_add, Rat.mul_add, show 4 * u64 * (9 * (n : Rat) * eta64) =
      (36 * (n : Rat) * u64) * eta64 by rw [← r_nmul 4 9 36 rfl]; ac_rfl]
    have h2 := r_ml (r_mr h5nu hnr2NN) r_4u_nn; rw [r_4u_q4] at h2
    have hsum := r_add3 (Rat.le_refl (a := 4 * u64 * ((n : Rat) * r2m))) h2
      (r_le_one_mul (card_mu_nn hn20N 36 1 rfl) r_e_nn)
    rwa [r_4u_p1] at hsum
  have hFitAbs : (fitHi + sq).abs = fitHi + sq :=
    r_abs_nn (r_an (r_tr hfitExNN hfitLo) (r_tr (ratSq_nonneg ra) hsqLo))
  have hFit950 : (fitHi + sq).abs ≤ pow2Z 950 := by
    rw [hFitAbs]
    have hnr : (n : Rat) * r2m ≤ pow2Z 852 := by
      have h20 : (n : Rat) ≤ pow2Z ((20 : Nat) : Int) := by rw [pow2Z_ofNat_eq 20]; exact hn20
      have hm := rat_mul_le_mul r_nn hr2mNN h20 hr2m832; rwa [← pow2Z_add] at hm
    have h1 := r_tr (r_mr h5nu hnr2NN) (r_tr (r_le_one_mul (r_qle_n 1 4 1 rfl) hnr2NN) hnr)
    rw [hFitSp] at hFitSumUb
    exact r_tr hFitSumUb (r_p2_sum3 hnr h1
      (r_tr (card_me_nn hn20N 9 1 rfl) (pow2Z_one_le (k := 852) (by decide))) (by decide))
  refine ⟨hFit950, fun fitN hFN1 hFN2 => ?_⟩
  rw [hFitAbs] at hFN2
  have hsqGe : ratSq resEx ≤ sq := r_tr hraSqGe hsqLo
  refine ⟨r_tr (r_add_le hfitLo hsqGe) hFN1, ?_⟩
  have htot := r_tr hFN2 (r_ar (r_add_le (r_add_le hfitHi hsqUb) h4uFit))
  have heq : fitEx + (i : Rat) * (puFitRowAct K Rg.M_X Rg.M_y Rg.M_β +
        puFitAddStep n K Rg.M_X Rg.M_y Rg.M_β) +
      (ratSq resEx + puFitRowAct K Rg.M_X Rg.M_y Rg.M_β) +
      (5 * u64 * ((n : Rat) * r2m) + eta64) + 4 * eta64 =
      fitEx + ratSq resEx + ((i + 1 : Nat) : Rat) *
        (puFitRowAct K Rg.M_X Rg.M_y Rg.M_β + puFitAddStep n K Rg.M_X Rg.M_y Rg.M_β) := by
    rw [Rat.natCast_add, Rat.add_mul, show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul]
    unfold puFitAddStep; dsimp only [r2m]
    rw [show (5 : Rat) * eta64 = eta64 + 4 * eta64 by
      rw [← r_nadd 1 4 5 rfl, Rat.add_mul, Rat.one_mul]]
    ac_rfl
  exact heq ▸ htot

private theorem pu_card_r2_row_bound {n p K : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    (hnMax : n ≤ bwenMaxDim) (hpMax : p ≤ l0CardMaxP) (hKp : K ≤ p) :
    puR2Max K Rg.M_X Rg.M_y Rg.M_β ≤ (5 / 4) * ratSq Rg.M_r + (p : Rat) * eta64 ∧
    puFitRowAct K Rg.M_X Rg.M_y Rg.M_β + puFitAddStep n K Rg.M_X Rg.M_y Rg.M_β ≤
      60 * ((n : Rat) + (p : Rat) + 1) * u64 * ratSq Rg.M_r +
      60 * ((p : Rat) + 1) * (Rg.M_r + 1) * eta64 := by
  let mr := l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β
  let dra := (K : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β
  let r2m := puR2Max K Rg.M_X Rg.M_y Rg.M_β
  have hMrNN := pu_mrK_nonneg K Rg.hMX Rg.hMy Rg.hMβ
  have hMrLe := pu_mrK_le_Mr Rg hKp
  have hn20N : n ≤ 1048576 := hnMax
  have hK16N : K ≤ 16384 := Nat.le_trans hKp hpMax
  have hKLeP : (K : Rat) ≤ (p : Rat) := Rat.natCast_le_natCast.mpr hKp
  have hpeNN : 0 ≤ (p : Rat) * eta64 := r_mn r_nn r_e_nn
  have hkeNN : 0 ≤ (K : Rat) * eta64 := r_mn r_nn r_e_nn
  have hR2Exact : r2m ≤ (5 / 4) * ratSq Rg.M_r + (p : Rat) * eta64 := by
    have h20Ku : 20 * (K : Rat) * u64 ≤ 1 / 16 := card_mu_q hK16N 20 1 16 rfl
    have h20Ke : 20 * (K : Rat) * eta64 ≤ 1 / 512 := by
      have h1 := card_eta64_small (20 * K) (Nat.le_trans (Nat.mul_le_mul_left 20 hK16N) (by decide))
      rwa [Rat.natCast_mul] at h1
    have hmr1 : mr + 20 * (K : Rat) * u64 * mr ≤ (17 / 16) * Rg.M_r := by
      have hm := r_add_le hMrLe (r_tr (r_mr h20Ku hMrNN) (r_ml hMrLe (r_qnn 1 16 rfl)))
      rwa [show Rg.M_r + (1 / 16) * Rg.M_r = (17 / 16) * Rg.M_r by
        rw [← r_nadd_q 1 1 16 17 rfl, Rat.add_mul, Rat.one_mul]] at hm
    have hr2e : r2m = ratSq (mr + 20 * (K : Rat) * u64 * mr + 20 * (K : Rat) * eta64) := by
      dsimp only [r2m]; unfold puR2Max; congr 1; dsimp only [mr]
      rw [Rat.mul_add (K : Rat)]; ac_rfl
    rw [hr2e]
    have h1 : ratSq (mr + 20 * (K : Rat) * u64 * mr + 20 * (K : Rat) * eta64) ≤
        (17 / 16) * ratSq (mr + 20 * (K : Rat) * u64 * mr) +
        17 * ratSq (20 * (K : Rat) * eta64) := by
      let A := mr + 20 * (K : Rat) * u64 * mr
      let Bv := 20 * (K : Rat) * eta64
      have hnn := ratSq_nonneg ((1 / 4) * A - 4 * Bv)
      have hid : ratSq ((1 / 4) * A - 4 * Bv) =
          (17 / 16) * ratSq A + 17 * ratSq Bv - ratSq (A + Bv) := by
        unfold ratSq
        simp only [r_sub_mul, r_mul_sub, Rat.add_mul, Rat.mul_add]
        have h16 : (1 / 4 : Rat) * A * ((1 / 4) * A) = (1 / 16) * (A * A) := by
          rw [show (1 / 4 : Rat) * A * ((1 / 4) * A) = ((1 / 4) * (1 / 4)) * (A * A) by ac_rfl,
            r_qmul_q 1 4 1 4 1 16 rfl]
        have h1a : (1 / 4 : Rat) * A * (4 * Bv) = A * Bv := by
          rw [show (1 / 4 : Rat) * A * (4 * Bv) = ((1 / 4) * 4) * (A * Bv) by ac_rfl,
            r_qmul_n 1 4 4 1 rfl, Rat.one_mul]
        have h1b : 4 * Bv * ((1 / 4) * A) = A * Bv := by
          rw [show 4 * Bv * ((1 / 4) * A) = (4 * (1 / 4)) * (A * Bv) by ac_rfl,
            r_nmul_q 4 1 4 1 rfl, Rat.one_mul]
        have h16b : 4 * Bv * (4 * Bv) = 16 * (Bv * Bv) := by
          rw [← r_nmul 4 4 16 rfl]; ac_rfl
        have h17a : (17 / 16 : Rat) * (A * A) = A * A + (1 / 16) * (A * A) := by
          rw [← r_nadd_q 1 1 16 17 rfl, Rat.add_mul, Rat.one_mul]
        have h17b : (17 : Rat) * (Bv * Bv) = Bv * Bv + 16 * (Bv * Bv) := by
          rw [← r_nadd 1 16 17 rfl, Rat.add_mul, Rat.one_mul]
        rw [h16, h1a, h1b, h16b, h17a, h17b]
        simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
        rw [Rat.mul_comm Bv A,
          show A * A + (1 / 16) * (A * A) + (Bv * Bv + 16 * (Bv * Bv)) +
            (-(A * A) + -(A * Bv) + (-(A * Bv) + -(Bv * Bv))) =
            (A * A + -(A * A)) + (Bv * Bv + -(Bv * Bv)) +
            ((1 / 16) * (A * A) + -(A * Bv) + (-(A * Bv) + 16 * (Bv * Bv))) by ac_rfl,
          Rat.add_neg_cancel, Rat.add_neg_cancel, Rat.zero_add, Rat.zero_add]
      rw [hid] at hnn; exact r_le_of_sub_nn hnn
    have h2 : ratSq (mr + 20 * (K : Rat) * u64 * mr) ≤ ratSq ((17 / 16) * Rg.M_r) :=
      r_sq_mono (r_an hMrNN (r_mn (r_mn (r_mn (r_nle 0 20 rfl) r_nn) r_u_nn) hMrNN)) hmr1
    have h3 : (17 / 16) * ratSq ((17 / 16) * Rg.M_r) ≤ (5 / 4) * ratSq Rg.M_r := by
      have heq : (17 / 16) * ratSq ((17 / 16) * Rg.M_r) = (4913 / 4096) * ratSq Rg.M_r := by
        unfold ratSq
        rw [show (17 / 16 : Rat) * ((17 / 16) * Rg.M_r * ((17 / 16) * Rg.M_r)) =
          ((17 / 16) * ((17 / 16) * (17 / 16))) * (Rg.M_r * Rg.M_r) by ac_rfl,
          r_qmul_q 17 16 17 16 289 256 rfl, r_qmul_q 17 16 289 256 4913 4096 rfl]
      rw [heq]; exact r_mr (r_qle 4913 4096 5 4 rfl) (ratSq_nonneg Rg.M_r)
    have h4 : 17 * ratSq (20 * (K : Rat) * eta64) ≤ (p : Rat) * eta64 := by
      unfold ratSq
      rw [show 17 * (20 * (K : Rat) * eta64 * (20 * (K : Rat) * eta64)) =
        (20 * (K : Rat) * eta64) * (340 * ((K : Rat) * eta64)) by
        rw [← r_nmul 17 20 340 rfl]; ac_rfl]
      have hm := r_mr h20Ke (r_mn (r_nle 0 340 rfl) hkeNN)
      rw [show (1 / 512) * (340 * ((K : Rat) * eta64)) = (340 / 512) * ((K : Rat) * eta64) by
        rw [← r_qmul_n_q 1 512 340 340 512 rfl]; ac_rfl] at hm
      exact r_tr hm (r_tr (r_mr (r_qle_n 340 512 1 rfl) hkeNN) (by
        rw [Rat.one_mul]; exact r_mr hKLeP r_e_nn))
    exact r_tr h1 (r_add_le (r_tr (r_ml h2 (r_qnn 17 16 rfl)) h3) h4)
  refine ⟨hR2Exact, ?_⟩
  have hsqM : ratSq mr ≤ ratSq Rg.M_r := r_sq_mono hMrNN hMrLe
  have huMrSqNN : 0 ≤ u64 * ratSq Rg.M_r := r_mn r_u_nn (ratSq_nonneg Rg.M_r)
  have hMrENN : 0 ≤ Rg.M_r * eta64 := r_mn Rg.M_r_nonneg r_e_nn
  have h2mrDra : 2 * mr * dra ≤ 20 * (p : Rat) * u64 * ratSq Rg.M_r +
      20 * (p : Rat) * Rg.M_r * eta64 := by
    have heq : 2 * mr * dra = (20 * (K : Rat) * u64) * ratSq mr +
        (20 * (K : Rat) * eta64) * mr := by
      dsimp only [dra, mr]; unfold puDeltaRStep ratSq
      rw [Rat.mul_add (K : Rat), Rat.mul_add (2 * l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β),
        ← r_nmul 2 10 20 rfl]; ac_rfl
    rw [heq]
    have h1 := rat_mul_le_mul (r_mn (r_mn (r_nle 0 20 rfl) r_nn) r_u_nn) (ratSq_nonneg mr)
      (r_mr (r_ml hKLeP (r_nle 0 20 rfl)) r_u_nn) hsqM
    have h2 := rat_mul_le_mul (r_mn (r_mn (r_nle 0 20 rfl) r_nn) r_e_nn) hMrNN
      (r_mr (r_ml hKLeP (r_nle 0 20 rfl)) r_e_nn) hMrLe
    rw [show 20 * (p : Rat) * eta64 * Rg.M_r = 20 * (p : Rat) * Rg.M_r * eta64 by ac_rfl] at h2
    exact r_add_le h1 h2
  have hdraSq : ratSq dra ≤ 10 * (p : Rat) * u64 * ratSq Rg.M_r + 10 * (p : Rat) * eta64 := by
    have h10Ku : 10 * (K : Rat) * u64 ≤ 1 / 16 := card_mu_q hK16N 10 1 16 rfl
    have h10Ke : 10 * (K : Rat) * eta64 ≤ 1 / 512 := by
      have h' := card_eta64_small (10 * K) (Nat.le_trans (Nat.mul_le_mul_left 10 hK16N) (by decide))
      rwa [Rat.natCast_mul] at h'
    have hdaEq : dra = 10 * (K : Rat) * u64 * mr + 10 * (K : Rat) * eta64 := by
      dsimp only [dra]; unfold puDeltaRStep; dsimp only [mr]; rw [Rat.mul_add (K : Rat)]; ac_rfl
    rw [hdaEq]
    have hA : ratSq (10 * (K : Rat) * u64 * mr) ≤ 5 * (p : Rat) * u64 * ratSq Rg.M_r := by
      have h1' : ratSq (10 * (K : Rat) * u64 * mr) =
          (10 * (K : Rat) * u64) * (10 * (K : Rat) * u64) * ratSq mr := by unfold ratSq; ac_rfl
      rw [h1']
      have hnn := r_mn (r_mn (r_nle 0 10 rfl) (r_nn (n := K))) r_u_nn
      have hsqK : (10 * (K : Rat) * u64) * (10 * (K : Rat) * u64) ≤ 5 * (p : Rat) * u64 := by
        have hm := r_mr h10Ku hnn
        rw [show (1 / 16) * (10 * (K : Rat) * u64) = (10 / 16) * ((K : Rat) * u64) by
          rw [← r_qmul_n_q 1 16 10 10 16 rfl]; ac_rfl] at hm
        exact r_tr hm (r_tr (r_mr (r_qle_n 10 16 5 rfl) (r_mn r_nn r_u_nn))
          (by rw [← Rat.mul_assoc]; exact r_mr (r_ml hKLeP (r_nle 0 5 rfl)) r_u_nn))
      exact rat_mul_le_mul (r_mn hnn hnn) (ratSq_nonneg mr) hsqK hsqM
    have hB : ratSq (10 * (K : Rat) * eta64) ≤ 5 * (p : Rat) * eta64 := by
      have h1' : ratSq (10 * (K : Rat) * eta64) =
          (10 * (K : Rat) * eta64) * (10 * (K : Rat) * eta64) := rfl
      rw [h1']
      have hm := r_mr h10Ke (r_mn (r_mn (r_nle 0 10 rfl) (r_nn (n := K))) r_e_nn)
      rw [show (1 / 512) * (10 * (K : Rat) * eta64) = (10 / 512) * ((K : Rat) * eta64) by
        rw [← r_qmul_n_q 1 512 10 10 512 rfl]; ac_rfl] at hm
      exact r_tr hm (r_tr (r_mr (r_qle_n 10 512 5 rfl) hkeNN)
        (by rw [← Rat.mul_assoc]; exact r_mr (r_ml hKLeP (r_nle 0 5 rfl)) r_e_nn))
    have htot := r_tr (rat_sq_add_le_two_mul _ _)
      (r_add_le (r_ml hA (r_nle 0 2 rfl)) (r_ml hB (r_nle 0 2 rfl)))
    rwa [show 2 * (5 * (p : Rat) * u64 * ratSq Rg.M_r) =
        10 * (p : Rat) * u64 * ratSq Rg.M_r by rw [← r_nmul 2 5 10 rfl]; ac_rfl,
      show 2 * (5 * (p : Rat) * eta64) = 10 * (p : Rat) * eta64 by
        rw [← r_nmul 2 5 10 rfl]; ac_rfl] at htot
  have h4r2' : 4 * u64 * r2m ≤ 5 * u64 * ratSq Rg.M_r + (p : Rat) * eta64 := by
    refine r_tr (r_ml hR2Exact r_4u_nn) ?_
    rw [Rat.mul_add, show 4 * u64 * ((5 / 4) * ratSq Rg.M_r) = 5 * u64 * ratSq Rg.M_r by
        rw [show 4 * u64 * ((5 / 4) * ratSq Rg.M_r) = (4 * (5 / 4)) * (u64 * ratSq Rg.M_r) by
          ac_rfl, r_nmul_q 4 5 4 5 rfl, Rat.mul_assoc],
      show 4 * u64 * ((p : Rat) * eta64) = (4 * u64) * ((p : Rat) * eta64) by ac_rfl]
    exact r_al (r_le_one_mul (card_cu_nn 4 1 rfl) hpeNN)
  have h5nr2' : 5 * u64 * ((n : Rat) * r2m) ≤ 7 * (n : Rat) * u64 * ratSq Rg.M_r +
      (p : Rat) * eta64 := by
    refine r_tr (r_ml (r_ml hR2Exact (r_nn (n := n))) (r_mn (r_nle 0 5 rfl) r_u_nn)) ?_
    rw [Rat.mul_add (n : Rat), Rat.mul_add,
      show 5 * u64 * ((n : Rat) * ((5 / 4) * ratSq Rg.M_r)) =
        (25 / 4) * ((n : Rat) * (u64 * ratSq Rg.M_r)) by
        rw [← r_nmul_q_q 5 5 4 25 4 rfl]; ac_rfl,
      show 5 * u64 * ((n : Rat) * ((p : Rat) * eta64)) =
        (5 * (n : Rat) * u64) * ((p : Rat) * eta64) by ac_rfl,
      show 7 * (n : Rat) * u64 * ratSq Rg.M_r = 7 * ((n : Rat) * (u64 * ratSq Rg.M_r)) by ac_rfl]
    exact r_add_le (r_mr (r_qle_n 25 4 7 rfl) (r_mn (r_nn (n := n)) huMrSqNN))
      (r_le_one_mul (card_mu_nn hn20N 5 1 rfl) hpeNN)
  unfold puFitRowAct puFitAddStep; dsimp only [mr, r2m, dra] at h2mrDra hdraSq h4r2' h5nr2' ⊢
  have hsum := r_add4 (r_add_le h2mrDra hdraSq) h4r2' (Rat.le_refl (a := 4 * eta64))
    (r_ar (c := 5 * eta64) h5nr2')
  refine r_tr hsum ?_
  have hR1 : (20 * (p : Rat) * u64 * ratSq Rg.M_r + 20 * (p : Rat) * Rg.M_r * eta64 +
        (10 * (p : Rat) * u64 * ratSq Rg.M_r + 10 * (p : Rat) * eta64)) +
      (5 * u64 * ratSq Rg.M_r + (p : Rat) * eta64) + 4 * eta64 +
      (7 * (n : Rat) * u64 * ratSq Rg.M_r + (p : Rat) * eta64 + 5 * eta64) =
      (7 * ((n : Rat) * (u64 * ratSq Rg.M_r)) + 30 * ((p : Rat) * (u64 * ratSq Rg.M_r)) +
        5 * (u64 * ratSq Rg.M_r)) +
      (20 * ((p : Rat) * (Rg.M_r * eta64)) + 12 * ((p : Rat) * eta64) + 9 * eta64) := by
    rw [show (30 : Rat) * ((p : Rat) * (u64 * ratSq Rg.M_r)) =
        20 * (p : Rat) * u64 * ratSq Rg.M_r + 10 * (p : Rat) * u64 * ratSq Rg.M_r by
        rw [← r_nadd 20 10 30 rfl, Rat.add_mul]; ac_rfl,
      show (12 : Rat) * ((p : Rat) * eta64) = 10 * (p : Rat) * eta64 + (p : Rat) * eta64 +
        (p : Rat) * eta64 by
        rw [← r_nadd 11 1 12 rfl, ← r_nadd 10 1 11 rfl, Rat.add_mul, Rat.add_mul, Rat.one_mul]
        ac_rfl,
      show (9 : Rat) * eta64 = 4 * eta64 + 5 * eta64 by rw [← r_nadd 4 5 9 rfl, Rat.add_mul]]
    ac_rfl
  have hR2 : 60 * ((n : Rat) + (p : Rat) + 1) * u64 * ratSq Rg.M_r +
      60 * ((p : Rat) + 1) * (Rg.M_r + 1) * eta64 =
      (60 * ((n : Rat) * (u64 * ratSq Rg.M_r)) + 60 * ((p : Rat) * (u64 * ratSq Rg.M_r)) +
        60 * (u64 * ratSq Rg.M_r)) +
      ((60 * ((p : Rat) * (Rg.M_r * eta64)) + 60 * ((p : Rat) * eta64) + 60 * eta64) +
        60 * (Rg.M_r * eta64)) := by
    simp only [Rat.add_mul, Rat.mul_add, Rat.mul_one]; ac_rfl
  rw [hR1, hR2]
  exact r_add_le
    (r_add3 (r_mr (r_nle 7 60 rfl) (r_mn r_nn huMrSqNN))
      (r_mr (r_nle 30 60 rfl) (r_mn r_nn huMrSqNN)) (r_mr (r_nle 5 60 rfl) huMrSqNN))
    (r_tr (r_add3 (r_mr (r_nle 20 60 rfl) (r_mn r_nn hMrENN))
      (r_mr (r_nle 12 60 rfl) hpeNN) (r_mr (r_nle 9 60 rfl) r_e_nn))
      (r_le_add_r (r_mn (r_nle 0 60 rfl) hMrENN)))

private theorem pu_final_card_bound {n p K : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    (hnMax : n ≤ bwenMaxDim) (hpMax : p ≤ l0CardMaxP) (hKp : K ≤ p)
    {M_lam0 : Rat} (hMl0NN : 0 ≤ M_lam0)
    {fitEx penEx l0Ex fitHi halfFit penHi l0Hi bwenHi pHi : Rat}
    (hfitExNN : 0 ≤ fitEx) (hfitExUb : fitEx ≤ (n : Rat) * ratSq (l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β))
    (hpenExNN : 0 ≤ penEx) (hpenExUb : penEx ≤ (K : Rat) * puPen0 Rg.M_β Rg.M_lam Rg.M_ρ)
    (hl0ExNN : 0 ≤ l0Ex) (hl0ExUb : l0Ex ≤ (K : Rat) * M_lam0)
    (hfitLo : fitEx ≤ fitHi)
    (hfitHi : fitHi ≤ fitEx + (n : Rat) * (puFitRowAct K Rg.M_X Rg.M_y Rg.M_β +
      puFitAddStep n K Rg.M_X Rg.M_y Rg.M_β))
    (hHF1 : (1 / 2) * fitHi ≤ halfFit)
    (hHF2 : halfFit ≤ (1 / 2) * fitHi + 4 * u64 * ((1 / 2) * fitHi) + 4 * eta64)
    (hpenLo : penEx ≤ penHi) (hpenHi : penHi ≤ penEx + (K : Rat) *
      puPenStep K Rg.M_β Rg.M_lam Rg.M_ρ)
    (hl0Lo : l0Ex ≤ l0Hi) (hl0Hi : l0Hi ≤ l0Ex + (K : Rat) * puL0Step K M_lam0)
    (hBwNZ : penHi ≠ 0 → halfFit + penHi ≤ bwenHi ∧
      bwenHi ≤ halfFit + penHi + 4 * u64 * (halfFit + penHi).abs + 4 * eta64)
    (hBwZ : penHi = 0 → bwenHi = halfFit)
    (hPNZ : l0Hi ≠ 0 → bwenHi + l0Hi ≤ pHi ∧
      pHi ≤ bwenHi + l0Hi + 4 * u64 * (bwenHi + l0Hi).abs + 4 * eta64)
    (hPZ : l0Hi = 0 → pHi = bwenHi) :
    pHi ≤ (1 / 2) * fitEx + penEx + l0Ex + l0CardPrimalFpErr Rg M_lam0 := by
  let mr := l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β
  let m0 := puPen0 Rg.M_β Rg.M_lam Rg.M_ρ
  let np1 : Rat := (n : Rat) + (p : Rat) + 1
  let np0 : Rat := (n : Rat) * (p : Rat) + (n : Rat) + 1
  let npp1 : Rat := (n : Rat) * (p : Rat) + (n : Rat) + (p : Rat) + 1
  let mr1 : Rat := (Rg.M_r + 1) * eta64
  let mrr1 : Rat := (Rg.M_r + Rg.M_ρ + 1) * eta64
  let fr : Rat := Rg.M_fit + Rg.M_reg
  have hMrNN := pu_mrK_nonneg K Rg.hMX Rg.hMy Rg.hMβ
  have hm0NN := (pu_pen0_bounds Rg).1
  have hMrLe := pu_mrK_le_Mr Rg hKp
  have hKLeP : (K : Rat) ≤ (p : Rat) := Rat.natCast_le_natCast.mpr hKp
  have hnpLe2m : np1 ≤ 2000000 :=
    r_tr (r_add3 (Rat.natCast_le_natCast.mpr hnMax) (Rat.natCast_le_natCast.mpr hpMax) Rat.le_refl)
      (by change ((1048576 : Nat) : Rat) + ((16384 : Nat) : Rat) + ((1 : Nat) : Rat) ≤
            ((2000000 : Nat) : Rat)
          rw [← Rat.natCast_add, ← Rat.natCast_add]; exact Rat.natCast_le_natCast.mpr (by decide))
  have hKm0_reg : (K : Rat) * m0 ≤ Rg.M_reg :=
    rat_mul_le_mul r_nn hm0NN hKLeP (by
      dsimp only [m0]; unfold puPen0; rw [Rat.mul_assoc]
      exact r_al (r_le_one_mul (r_qle_n 1 2 1 rfl) (r_mn Rg.hMρ (ratSq_nonneg Rg.M_β))))
  have hFitExM : fitEx ≤ Rg.M_fit :=
    r_tr hfitExUb (r_ml (r_sq_mono hMrNN hMrLe) r_nn)
  have hrow := (pu_card_r2_row_bound Rg hnMax hpMax hKp).2
  have hnpAdd1 : (1 : Rat) ≤ np1 := r_le_add_l (r_an r_nn r_nn)
  have hnp1 : (1 : Rat) ≤ np0 := r_le_add_l (r_an (r_mn r_nn r_nn) r_nn)
  have hnp0p1 : (1 : Rat) ≤ npp1 := r_le_add_l (r_an (r_an (r_mn r_nn r_nn) r_nn) r_nn)
  have hnp0NN : 0 ≤ np0 := r_tr (r_nle 0 1 rfl) hnp1
  have hnp1NN : 0 ≤ np1 := r_tr (r_nle 0 1 rfl) hnpAdd1
  have hnpp1NN : 0 ≤ npp1 := r_tr (r_nle 0 1 rfl) hnp0p1
  have hMr1eNN : 0 ≤ mr1 := r_mn (r_an Rg.M_r_nonneg (r_nle 0 1 rfl)) r_e_nn
  have hMrr1eNN : 0 ≤ mrr1 := r_mn (r_an (r_an Rg.M_r_nonneg Rg.hMρ) (r_nle 0 1 rfl)) r_e_nn
  have hfrNN : 0 ≤ fr := r_an Rg.M_fit_nonneg Rg.M_reg_nonneg
  have hHalfNN : 0 ≤ halfFit := r_tr (r_mn (r_qnn 1 2 rfl) (r_tr hfitExNN hfitLo)) hHF1
  have hPenHiNN : 0 ≤ penHi := r_tr hpenExNN hpenLo
  have hL0HiNN : 0 ≤ l0Hi := r_tr hl0ExNN hl0Lo
  have hU1 : 0 ≤ np1 * (u64 * fr) := r_mn hnp1NN (r_mn r_u_nn hfrNN)
  have hE1 : 0 ≤ npp1 * mrr1 := r_mn hnpp1NN hMrr1eNN
  have hBwErr_le_Ep : bwenHi - ((1 / 2) * fitEx + penEx) ≤ Rg.E_primal_hi := by
    have h1 : (n : Rat) * (puFitRowAct K Rg.M_X Rg.M_y Rg.M_β +
        puFitAddStep n K Rg.M_X Rg.M_y Rg.M_β) ≤
        60 * (np1 * (u64 * Rg.M_fit)) + 60 * (np0 * mr1) := by
      refine r_tr (r_ml hrow (r_nn (n := n))) ?_; rw [Rat.mul_add]
      have hA : (n : Rat) * (60 * np1 * u64 * ratSq Rg.M_r) = 60 * (np1 * (u64 * Rg.M_fit)) := by
        unfold BwenBoxRegime.M_fit; ac_rfl
      have hB : (n : Rat) * (60 * ((p : Rat) + 1) * (Rg.M_r + 1) * eta64) ≤ 60 * (np0 * mr1) := by
        rw [show (n : Rat) * (60 * ((p : Rat) + 1) * (Rg.M_r + 1) * eta64) =
            60 * ((n : Rat) * (p : Rat) + (n : Rat)) * mr1 by
            dsimp only [mr1]
            rw [show (n : Rat) * (p : Rat) + (n : Rat) = (n : Rat) * ((p : Rat) + 1) by
              rw [Rat.mul_add, Rat.mul_one]]; ac_rfl,
          ← Rat.mul_assoc 60]
        exact r_mr (r_ml (r_le_add_r (r_nle 0 1 rfl)) (r_nle 0 60 rfl)) hMr1eNN
      rw [hA]; exact r_al hB
    have hHalfE : halfFit - (1 / 2) * fitEx ≤
        64 * (np1 * (u64 * Rg.M_fit)) + 64 * (np0 * mr1) := by
      have hfitLe1 : fitHi ≤ 2 * Rg.M_fit + 100 * (np0 * mr1) := by
        have h60u : 60 * np1 * u64 ≤ 1 := card_cu_le (r_tr (r_ml hnpLe2m (r_nle 0 60 rfl)) (by
          rw [r_nmul 60 2000000 120000000 rfl, Rat.mul_one]; exact r_nle 120000000 6400000000 rfl))
          (r_nle 0 1 rfl)
        have h2' : 60 * (np1 * (u64 * Rg.M_fit)) ≤ Rg.M_fit := by
          rw [show 60 * (np1 * (u64 * Rg.M_fit)) = (60 * np1 * u64) * Rg.M_fit by ac_rfl]
          exact r_le_one_mul h60u Rg.M_fit_nonneg
        have htot := r_tr hfitHi (r_add_le hFitExM (r_tr h1 (r_add_le h2'
          (r_mr (r_nle 60 100 rfl) (r_mn hnp0NN hMr1eNN)))))
        rwa [← Rat.add_assoc, ← r_two_mul Rg.M_fit] at htot
      have h4uEq : 4 * u64 * ((1 / 2) * fitHi) = 2 * u64 * fitHi := by
        rw [show 4 * u64 * ((1 / 2) * fitHi) = (4 * (1 / 2)) * (u64 * fitHi) by ac_rfl,
          r_nmul_q 4 1 2 2 rfl, Rat.mul_assoc]
      rw [h4uEq] at hHF2
      have h2uFit : 2 * u64 * fitHi ≤ 4 * (np1 * (u64 * Rg.M_fit)) + np0 * mr1 := by
        refine r_tr (r_ml hfitLe1 (r_mn (r_nle 0 2 rfl) r_u_nn)) ?_
        rw [Rat.mul_add, show 2 * u64 * (2 * Rg.M_fit) = 4 * (u64 * Rg.M_fit) by
            rw [← r_nmul 2 2 4 rfl]; ac_rfl,
          show 2 * u64 * (100 * (np0 * mr1)) = (200 * u64) * (np0 * mr1) by
            rw [← r_nmul 2 100 200 rfl]; ac_rfl]
        exact r_add_le (r_ml (r_one_le_mul hnpAdd1 (r_mn r_u_nn Rg.M_fit_nonneg)) (r_nle 0 4 rfl))
          (r_le_one_mul (card_cu_nn 200 1 rfl) (r_mn hnp0NN hMr1eNN))
      have h4eLe : 4 * eta64 ≤ 4 * (np0 * mr1) :=
        r_ml (r_tr (r_one_le_mul (r_le_add_l (b := 1) Rg.M_r_nonneg) r_e_nn)
          (r_one_le_mul hnp1 hMr1eNN)) (r_nle 0 4 rfl)
      have hHalfDiff : (1 / 2) * fitHi - (1 / 2) * fitEx ≤
          30 * (np1 * (u64 * Rg.M_fit)) + 30 * (np0 * mr1) := by
        have hm := r_ml (r_sub_le_add_comm (r_tr hfitHi (r_al h1))) (r_qnn 1 2 rfl)
        rwa [r_mul_sub, Rat.mul_add, ← Rat.mul_assoc (1 / 2), ← Rat.mul_assoc (1 / 2),
          r_qmul_n 1 2 60 30 rfl] at hm
      have hsub := r_sub_le hHF2 (Rat.le_refl (a := (1 / 2) * fitEx))
      rw [show (1 / 2) * fitHi + 2 * u64 * fitHi + 4 * eta64 - (1 / 2) * fitEx =
        ((1 / 2) * fitHi - (1 / 2) * fitEx) + 2 * u64 * fitHi + 4 * eta64 by
        simp only [Rat.sub_eq_add_neg]; ac_rfl] at hsub
      refine r_tr hsub (r_tr (r_add3 hHalfDiff h2uFit h4eLe) ?_)
      have hL : 30 * (np1 * (u64 * Rg.M_fit)) + 30 * (np0 * mr1) +
          (4 * (np1 * (u64 * Rg.M_fit)) + np0 * mr1) + 4 * (np0 * mr1) =
          34 * (np1 * (u64 * Rg.M_fit)) + 35 * (np0 * mr1) := by
        rw [show (34 : Rat) * (np1 * (u64 * Rg.M_fit)) = 30 * (np1 * (u64 * Rg.M_fit)) +
            4 * (np1 * (u64 * Rg.M_fit)) by rw [← r_nadd 30 4 34 rfl, Rat.add_mul],
          show (35 : Rat) * (np0 * mr1) = 30 * (np0 * mr1) + np0 * mr1 + 4 * (np0 * mr1) by
            rw [← r_nadd 31 4 35 rfl, ← r_nadd 30 1 31 rfl, Rat.add_mul, Rat.add_mul, Rat.one_mul]]
        ac_rfl
      rw [hL]
      exact r_add_le (r_mr (r_nle 34 64 rfl) (r_mn hnp1NN (r_mn r_u_nn Rg.M_fit_nonneg)))
        (r_mr (r_nle 35 64 rfl) (r_mn hnp0NN hMr1eNN))
    have hPenE : penHi - penEx ≤ 30 * (((p : Rat) + 1) * (u64 * Rg.M_reg)) +
        30 * ((p : Rat) * ((Rg.M_ρ + 1) * eta64)) := by
      have h1' : (K : Rat) * puPenStep K Rg.M_β Rg.M_lam Rg.M_ρ =
          (24 + 5 * (K : Rat)) * u64 * ((K : Rat) * m0) +
          (K : Rat) * (24 + 3 * Rg.M_ρ) * eta64 := by
        unfold puPenStep; dsimp only [m0]; simp only [Rat.mul_add, Rat.add_mul]; ac_rfl
      have h2b : (24 + 5 * (K : Rat)) * u64 ≤ 30 * ((p : Rat) + 1) * u64 := by
        rw [show 30 * ((p : Rat) + 1) = 30 + 30 * (p : Rat) by
          rw [Rat.mul_add, Rat.mul_one]; ac_rfl]
        exact r_mr (r_add_le (r_nle 24 30 rfl)
          (r_tr (r_mr (r_nle 5 30 rfl) r_nn) (r_ml hKLeP (r_nle 0 30 rfl)))) r_u_nn
      have h2 := rat_mul_le_mul (r_mn (r_an (r_nle 0 24 rfl) (r_mn (r_nle 0 5 rfl) r_nn)) r_u_nn)
        (r_mn r_nn hm0NN) h2b hKm0_reg
      have h3 : (K : Rat) * (24 + 3 * Rg.M_ρ) * eta64 ≤
          30 * ((p : Rat) * ((Rg.M_ρ + 1) * eta64)) := by
        have h24 : 24 + 3 * Rg.M_ρ ≤ 30 * (Rg.M_ρ + 1) := by
          rw [Rat.mul_add, Rat.mul_one, Rat.add_comm (30 * Rg.M_ρ)]
          exact r_add_le (r_nle 24 30 rfl) (r_mr (r_nle 3 30 rfl) Rg.hMρ)
        have hm := r_mr (rat_mul_le_mul r_nn (r_an (r_nle 0 24 rfl) (r_mn (r_nle 0 3 rfl) Rg.hMρ))
          hKLeP h24) r_e_nn
        rwa [show (p : Rat) * (30 * (Rg.M_ρ + 1)) * eta64 =
          30 * ((p : Rat) * ((Rg.M_ρ + 1) * eta64)) by ac_rfl] at hm
      rw [show 30 * ((p : Rat) + 1) * u64 * Rg.M_reg =
        30 * (((p : Rat) + 1) * (u64 * Rg.M_reg)) by ac_rfl] at h2
      exact r_tr (r_sub_le_add_comm hpenHi) (h1' ▸ r_add_le h2 h3)
    have hSumE : (halfFit - (1 / 2) * fitEx) + (penHi - penEx) ≤
        100 * (np1 * (u64 * fr)) + 100 * (npp1 * mrr1) := by
      have hA : 64 * (np1 * (u64 * Rg.M_fit)) + 30 * (((p : Rat) + 1) * (u64 * Rg.M_reg)) ≤
          100 * (np1 * (u64 * fr)) := by
        rw [show 100 * (np1 * (u64 * fr)) = 100 * (np1 * (u64 * Rg.M_fit)) +
          100 * (np1 * (u64 * Rg.M_reg)) by dsimp only [fr]; simp only [Rat.mul_add]]
        have hpLe : (p : Rat) + 1 ≤ np1 := by
          rw [show np1 = (n : Rat) + ((p : Rat) + 1) by dsimp only [np1]; ac_rfl]
          exact r_le_add_l r_nn
        exact r_add_le (r_mr (r_nle 64 100 rfl) (r_mn hnp1NN (r_mn r_u_nn Rg.M_fit_nonneg)))
          (rat_mul_le_mul (r_nle 0 30 rfl) (r_mn (r_an r_nn (r_nle 0 1 rfl))
            (r_mn r_u_nn Rg.M_reg_nonneg)) (r_nle 30 100 rfl)
            (r_mr hpLe (r_mn r_u_nn Rg.M_reg_nonneg)))
      have hB : 64 * (np0 * mr1) + 30 * ((p : Rat) * ((Rg.M_ρ + 1) * eta64)) ≤
          100 * (npp1 * mrr1) := by
        have h1a : np0 ≤ npp1 := by
          rw [show npp1 = np0 + (p : Rat) by dsimp only [npp1, np0]; ac_rfl]; exact r_le_add_r r_nn
        have h1b : mr1 ≤ mrr1 := r_mr (by
          rw [show Rg.M_r + Rg.M_ρ + 1 = (Rg.M_r + 1) + Rg.M_ρ by ac_rfl]; exact r_le_add_r Rg.hMρ)
          r_e_nn
        have h2a : (p : Rat) ≤ npp1 := by
          rw [show npp1 = np0 + (p : Rat) by dsimp only [npp1, np0]; ac_rfl]
          exact r_le_add_l hnp0NN
        have h2b : (Rg.M_ρ + 1) * eta64 ≤ mrr1 := r_mr (by
          rw [show Rg.M_r + Rg.M_ρ + 1 = Rg.M_r + (Rg.M_ρ + 1) by ac_rfl]
          exact r_le_add_l Rg.M_r_nonneg) r_e_nn
        have h1' := r_ml (rat_mul_le_mul hnp0NN hMr1eNN h1a h1b) (r_nle 0 64 rfl)
        have h2' := r_ml (rat_mul_le_mul r_nn (r_mn (r_an Rg.hMρ (r_nle 0 1 rfl)) r_e_nn) h2a h2b)
          (r_nle 0 30 rfl)
        have hsum := r_add_le h1' h2'
        rw [← Rat.add_mul, r_nadd 64 30 94 rfl] at hsum
        exact r_tr hsum (r_mr (r_nle 94 100 rfl) hE1)
      have htot := r_add_le hHalfE hPenE
      rw [show 64 * (np1 * (u64 * Rg.M_fit)) + 64 * (np0 * mr1) +
          (30 * (((p : Rat) + 1) * (u64 * Rg.M_reg)) +
            30 * ((p : Rat) * ((Rg.M_ρ + 1) * eta64))) =
          (64 * (np1 * (u64 * Rg.M_fit)) + 30 * (((p : Rat) + 1) * (u64 * Rg.M_reg))) +
          (64 * (np0 * mr1) + 30 * ((p : Rat) * ((Rg.M_ρ + 1) * eta64))) by ac_rfl] at htot
      exact r_tr htot (r_add_le hA hB)
    have hEpEq : Rg.E_primal_hi = 512 * (np1 * (u64 * fr)) + 512 * (npp1 * mrr1) := by
      unfold BwenBoxRegime.E_primal_hi; dsimp only [np1, npp1, mrr1, fr]; ac_rfl
    by_cases hp0 : penHi = 0
    · rw [hBwZ hp0, hEpEq]
      have hsubEq : halfFit - ((1 / 2) * fitEx + penEx) =
          (halfFit - (1 / 2) * fitEx) + (penHi - penEx) := by
        rw [hp0, Rat.le_antisymm (hp0 ▸ hpenLo) hpenExNN, Rat.add_zero, Rat.sub_self, Rat.add_zero]
      rw [hsubEq]
      exact r_tr hSumE (r_add_le (r_mr (r_nle 100 512 rfl) hU1) (r_mr (r_nle 100 512 rfl) hE1))
    · have h2 := (hBwNZ hp0).2; rw [r_abs_nn (r_an hHalfNN hPenHiNN)] at h2
      have hExFit : (1 / 2) * fitEx + penEx ≤ fr :=
        r_add_le (r_tr (r_le_one_mul (r_qle_n 1 2 1 rfl) hfitExNN) hFitExM) (r_tr hpenExUb hKm0_reg)
      have h100u : 100 * np1 * u64 ≤ 1 := card_cu_le (r_tr (r_ml hnpLe2m (r_nle 0 100 rfl)) (by
        rw [r_nmul 100 2000000 200000000 rfl, Rat.mul_one]; exact r_nle 200000000 6400000000 rfl))
        (r_nle 0 1 rfl)
      have hhpUb : halfFit + penHi ≤ 2 * fr + 100 * (npp1 * mrr1) := by
        have hSumE' : halfFit + penHi - ((1 / 2) * fitEx + penEx) ≤
            (100 * np1 * u64) * fr + 100 * (npp1 * mrr1) := by
          rw [show halfFit + penHi - ((1 / 2) * fitEx + penEx) =
              halfFit - (1 / 2) * fitEx + (penHi - penEx) by
              simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl,
            show (100 * np1 * u64) * fr = 100 * (np1 * (u64 * fr)) by ac_rfl]; exact hSumE
        have hsum := r_le_add_comm_of_sub hSumE'; rw [← Rat.add_assoc] at hsum
        have htot := r_tr hsum (r_add3 hExFit (r_le_one_mul h100u hfrNN) Rat.le_refl)
        rwa [← r_two_mul fr] at htot
      have h4u : 4 * u64 * (halfFit + penHi) ≤ 8 * (np1 * (u64 * fr)) + npp1 * mrr1 := by
        refine r_tr (r_ml hhpUb r_4u_nn) ?_
        rw [Rat.mul_add, show 4 * u64 * (2 * fr) = 8 * (u64 * fr) by
            rw [← r_nmul 4 2 8 rfl]; ac_rfl,
          show 4 * u64 * (100 * (npp1 * mrr1)) = (400 * u64) * (npp1 * mrr1) by
            rw [← r_nmul 4 100 400 rfl]; ac_rfl]
        exact r_add_le (r_ml (r_one_le_mul hnpAdd1 (r_mn r_u_nn hfrNN)) (r_nle 0 8 rfl))
          (r_le_one_mul (card_cu_nn 400 1 rfl) hE1)
      have h4e : 4 * eta64 ≤ 4 * (npp1 * mrr1) :=
        r_ml (r_tr (r_one_le_mul (r_le_add_l (b := 1) (r_an Rg.M_r_nonneg Rg.hMρ)) r_e_nn)
          (r_one_le_mul hnp0p1 hMrr1eNN)) (r_nle 0 4 rfl)
      have hsub := r_sub_le h2 (Rat.le_refl (a := (1 / 2) * fitEx + penEx))
      rw [show halfFit + penHi + 4 * u64 * (halfFit + penHi) + 4 * eta64 -
          ((1 / 2) * fitEx + penEx) =
          ((halfFit - (1 / 2) * fitEx) + (penHi - penEx)) + 4 * u64 * (halfFit + penHi) + 4 * eta64
        by simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl] at hsub
      rw [hEpEq]; refine r_tr hsub (r_tr (r_add3 hSumE h4u h4e) ?_)
      rw [show 100 * (np1 * (u64 * fr)) + 100 * (npp1 * mrr1) +
            (8 * (np1 * (u64 * fr)) + npp1 * mrr1) + 4 * (npp1 * mrr1) =
          108 * (np1 * (u64 * fr)) + 105 * (npp1 * mrr1) by
        rw [show (108 : Rat) * (np1 * (u64 * fr)) = 100 * (np1 * (u64 * fr)) +
            8 * (np1 * (u64 * fr)) by rw [← r_nadd 100 8 108 rfl, Rat.add_mul],
          show (105 : Rat) * (npp1 * mrr1) = 100 * (npp1 * mrr1) + npp1 * mrr1 +
            4 * (npp1 * mrr1) by
            rw [← r_nadd 101 4 105 rfl, ← r_nadd 100 1 101 rfl, Rat.add_mul, Rat.add_mul,
              Rat.one_mul]]
        ac_rfl]
      exact r_add_le (r_mr (r_nle 108 512 rfl) hU1) (r_mr (r_nle 105 512 rfl) hE1)
  have hL0Err_le : l0Hi - l0Ex ≤ (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64) := by
    have hStepNN : 0 ≤ puL0Step K M_lam0 :=
      r_an (r_mn (r_mn (r_nle 0 5 rfl) r_u_nn) (r_mn r_nn hMl0NN)) (r_mn (r_nle 0 5 rfl) r_e_nn)
    have hStepLe : puL0Step K M_lam0 ≤ 8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64 := by
      unfold puL0Step
      exact r_add_le (rat_mul_le_mul (r_mn (r_nle 0 5 rfl) r_u_nn) (r_mn r_nn hMl0NN)
        (r_mr (r_nle 5 8 rfl) r_u_nn) (r_mr hKLeP hMl0NN)) (r_mr (r_nle 5 8 rfl) r_e_nn)
    exact r_tr (r_sub_le_add_comm hl0Hi) (rat_mul_le_mul r_nn hStepNN hKLeP hStepLe)
  have hExCard : (1 / 2) * fitEx + penEx + l0Ex ≤ Rg.M_fit + Rg.M_reg + (p : Rat) * M_lam0 :=
    r_add3 (r_tr (r_le_one_mul (r_qle_n 1 2 1 rfl) hfitExNN) hFitExM)
      (r_tr hpenExUb hKm0_reg) (r_tr hl0ExUb (r_mr hKLeP hMl0NN))
  unfold l0CardPrimalFpErr
  let l0Tail : Rat := (p : Rat) * (8 * u64 * ((p : Rat) * M_lam0) + 8 * eta64)
  let MtotC : Rat := Rg.M_fit + Rg.M_reg + Rg.E_primal_hi + (p : Rat) * M_lam0 + l0Tail
  have hl0TailNN : 0 ≤ l0Tail := r_mn r_nn
    (r_an (r_mn (r_mn (r_nle 0 8 rfl) r_u_nn) (r_mn r_nn hMl0NN)) (r_mn (r_nle 0 8 rfl) r_e_nn))
  have hMtotC_nn : 0 ≤ MtotC :=
    r_an (r_an (r_an (r_an Rg.M_fit_nonneg Rg.M_reg_nonneg) Rg.E_primal_hi_nonneg)
      (r_mn r_nn hMl0NN)) hl0TailNN
  have hblBase : bwenHi + l0Hi ≤ (1 / 2) * fitEx + penEx + l0Ex + (Rg.E_primal_hi + l0Tail) := by
    have h1 := r_add_le (r_le_add_comm_of_sub hBwErr_le_Ep) (r_le_add_comm_of_sub hL0Err_le)
    rwa [show (1 / 2) * fitEx + penEx + Rg.E_primal_hi + (l0Ex + l0Tail) =
      (1 / 2) * fitEx + penEx + l0Ex + (Rg.E_primal_hi + l0Tail) by ac_rfl] at h1
  by_cases hl0 : l0Hi = 0
  · rw [hPZ hl0]
    have h1 : bwenHi ≤ (1 / 2) * fitEx + penEx + l0Ex + Rg.E_primal_hi := by
      rw [Rat.le_antisymm (hl0 ▸ hl0Lo) hl0ExNN, Rat.add_zero]
      exact r_le_add_comm_of_sub hBwErr_le_Ep
    have htail : 0 ≤ l0Tail + 4 * u64 * MtotC + 4 * eta64 :=
      r_an (r_an hl0TailNN (r_mn r_4u_nn hMtotC_nn)) (r_mn (r_nle 0 4 rfl) r_e_nn)
    change bwenHi ≤ (1 / 2) * fitEx + penEx + l0Ex +
      (Rg.E_primal_hi + l0Tail + 4 * u64 * MtotC + 4 * eta64)
    rw [show (1 / 2) * fitEx + penEx + l0Ex +
        (Rg.E_primal_hi + l0Tail + 4 * u64 * MtotC + 4 * eta64) =
      ((1 / 2) * fitEx + penEx + l0Ex + Rg.E_primal_hi) +
        (l0Tail + 4 * u64 * MtotC + 4 * eta64) by ac_rfl]
    exact r_tr h1 (r_le_add_r htail)
  · have hBwNN : 0 ≤ bwenHi := by
      by_cases hp0 : penHi = 0
      · rw [hBwZ hp0]; exact hHalfNN
      · exact r_tr (r_an hHalfNN hPenHiNN) (hBwNZ hp0).1
    have h2 := (hPNZ hl0).2; rw [r_abs_nn (r_an hBwNN hL0HiNN)] at h2
    have hblC : bwenHi + l0Hi ≤ MtotC := by
      have h := r_tr hblBase (r_ar hExCard)
      rwa [show Rg.M_fit + Rg.M_reg + (p : Rat) * M_lam0 + (Rg.E_primal_hi + l0Tail) = MtotC by
        dsimp only [MtotC]; ac_rfl] at h
    have htot := r_tr h2 (r_ar (r_add_le hblBase (r_ml hblC r_4u_nn)))
    change pHi ≤ (1 / 2) * fitEx + penEx + l0Ex +
      (Rg.E_primal_hi + l0Tail + 4 * u64 * MtotC + 4 * eta64)
    rwa [show (1 / 2) * fitEx + penEx + l0Ex + (Rg.E_primal_hi + l0Tail) +
        4 * u64 * MtotC + 4 * eta64 =
      (1 / 2) * fitEx + penEx + l0Ex +
        (Rg.E_primal_hi + l0Tail + 4 * u64 * MtotC + 4 * eta64) by ac_rfl] at htot

private theorem pu_combine_slack_both {n p K : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    (hnPos : 1 ≤ n) (hnMax : n ≤ bwenMaxDim) (hpMax : p ≤ l0CardMaxP) (hKp : K ≤ p)
    {M_lam0 : Rat} (hMl0NN : 0 ≤ M_lam0)
    {fitEx penEx l0Ex fitHi halfFit penHi l0Hi bwenHi : Rat}
    (hfitExNN : 0 ≤ fitEx) (hfitLo : fitEx ≤ fitHi)
    (hpenExNN : 0 ≤ penEx) (hpenLo : penEx ≤ penHi)
    (hpenHi : penHi ≤ penEx + (K : Rat) * puPenStep K Rg.M_β Rg.M_lam Rg.M_ρ)
    (hl0Hi : l0Hi ≤ l0Ex + (K : Rat) * puL0Step K M_lam0)
    (hHF1 : (1 / 2) * fitHi ≤ halfFit)
    (hHF_ub : halfFit ≤ (3 / 4) * ((n : Rat) * puR2Max K Rg.M_X Rg.M_y Rg.M_β) +
      10 * (n : Rat) * eta64)
    (hHF_err : halfFit - (1 / 2) * fitEx ≤ (1 / 2) * (n : Rat) *
      (puFitRowAct K Rg.M_X Rg.M_y Rg.M_β + puFitAddStep n K Rg.M_X Rg.M_y Rg.M_β) +
      4 * u64 * ((1 / 2) * ((n : Rat) * puR2Max K Rg.M_X Rg.M_y Rg.M_β +
        ((n : Rat) * (2 * l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β *
            ((K : Rat) * (20 * u64 * l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β + 20 * eta64)) +
          ratSq ((K : Rat) * (20 * u64 * l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β + 20 * eta64)) +
          4 * u64 * puR2Max K Rg.M_X Rg.M_y Rg.M_β + 4 * eta64) +
        (n : Rat) * (8 * u64 * ((n : Rat) * puR2Max K Rg.M_X Rg.M_y Rg.M_β) + 8 * eta64)))) +
      4 * eta64)
    (hPenUb852 : penHi ≤ (5 / 4) * ((K : Rat) * puPen0 Rg.M_β Rg.M_lam Rg.M_ρ) +
      (K : Rat) * ((24 + 3 * Rg.M_ρ) * eta64))
    (hKge1 : 1 ≤ K)
    (hBwHi : bwenHi ≤ halfFit + penHi + 4 * u64 * (halfFit + penHi).abs + 4 * eta64) :
    let mr := l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β
    let dr := (K : Rat) * (20 * u64 * mr + 20 * eta64)
    let r2m := puR2Max K Rg.M_X Rg.M_y Rg.M_β
    let m1 := Rg.M_lam * Rg.M_β + (1 / 2) * Rg.M_ρ * ratSq Rg.M_β + M_lam0
    let fitRowErr := 2 * mr * dr + ratSq dr + 4 * u64 * r2m + 4 * eta64
    let fitSumErr := (n : Rat) * fitRowErr + (n : Rat) * (8 * u64 * ((n : Rat) * r2m) + 8 * eta64)
    let M_fit := (n : Rat) * r2m + fitSumErr
    let halfFitErr := (1 / 2) * fitSumErr + 4 * u64 * ((1 / 2) * M_fit) + 4 * eta64
    let penSumErr := (K : Rat) * (32 * u64 * m1 + (32 + 4 * Rg.M_ρ) * eta64 +
      16 * u64 * ((K : Rat) * m1) + 16 * eta64)
    (bwenHi - (1 / 2) * fitEx - penEx) + (l0Hi - l0Ex) ≤ halfFitErr + penSumErr := by
  intro mr dr r2m m1 fitRowErr fitSumErr M_fit halfFitErr penSumErr
  let dra := (K : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β
  let m0 := puPen0 Rg.M_β Rg.M_lam Rg.M_ρ
  let nr2 := (n : Rat) * r2m
  let km0 := (K : Rat) * m0
  let pAct := puFitRowAct K Rg.M_X Rg.M_y Rg.M_β
  let pAdd := puFitAddStep n K Rg.M_X Rg.M_y Rg.M_β
  let pStep := puPenStep K Rg.M_β Rg.M_lam Rg.M_ρ
  let lStep := puL0Step K M_lam0
  have hMrNN := pu_mrK_nonneg K Rg.hMX Rg.hMy Rg.hMβ
  have hr2mNN : 0 ≤ r2m := ratSq_nonneg _
  have hm0NN := (pu_pen0_bounds Rg).1
  have hm1Eq : m1 = m0 + M_lam0 := rfl
  have hn1 : (1 : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr hnPos
  have hK1R : (1 : Rat) ≤ (K : Rat) := Rat.natCast_le_natCast.mpr hKge1
  have hK16N : K ≤ 16384 := Nat.le_trans hKp hpMax
  have hrmNN : 0 ≤ Rg.M_ρ * eta64 := r_mn Rg.hMρ r_e_nn
  have hnr2NN : 0 ≤ nr2 := r_mn r_nn hr2mNN
  have hdr2 : dr = 2 * dra := by
    dsimp only [dr, dra]; unfold puDeltaRStep; dsimp only [mr]
    rw [Rat.mul_add (K : Rat), Rat.mul_add (K : Rat), Rat.mul_add 2,
      ← r_nmul 2 10 20 rfl]; ac_rfl
  have hdNN : 0 ≤ dra := r_mn r_nn
    (r_an (r_mn (r_mn (r_nle 0 10 rfl) r_u_nn) hMrNN) (r_mn (r_nle 0 10 rfl) r_e_nn))
  have hdrNN : 0 ≤ dr := hdr2 ▸ r_mn (r_nle 0 2 rfl) hdNN
  have hHalfNN : 0 ≤ halfFit := r_tr (r_mn (r_qnn 1 2 rfl) (r_tr hfitExNN hfitLo)) hHF1
  rw [r_abs_nn (r_an hHalfNN (r_tr hpenExNN hpenLo))] at hBwHi
  have hDrGe : 20 * u64 * mr + 20 * eta64 ≤ dr :=
    r_one_le_mul hK1R (r_an (r_mn (r_mn (r_nle 0 20 rfl) r_u_nn) hMrNN)
      (r_mn (r_nle 0 20 rfl) r_e_nn))
  have hRowSlack : 5 * u64 * r2m ≤ fitRowErr - pAct := by
    have hdif : fitRowErr - pAct = mr * dr + (3 / 4) * ratSq dr := by
      dsimp only [fitRowErr, pAct]; unfold puFitRowAct; rw [hdr2]
      have hsq2 : ratSq (2 * dra) = 4 * ratSq dra := by
        unfold ratSq; rw [← r_nmul 2 2 4 rfl]; ac_rfl
      rw [hsq2, show (3 / 4) * (4 * ratSq dra) = 3 * ratSq dra by
          rw [← Rat.mul_assoc, r_qmul_n 3 4 4 3 rfl],
        show 2 * mr * (2 * dra) = 2 * mr * dra + 2 * mr * dra by rw [← r_two_mul]; ac_rfl,
        show 4 * ratSq dra = ratSq dra + 3 * ratSq dra by
          rw [← r_nadd 1 3 4 rfl, Rat.add_mul, Rat.one_mul],
        show mr * (2 * dra) = 2 * mr * dra by ac_rfl]
      simp only [Rat.sub_eq_add_neg, Rat.neg_add]
      have hz := show ∀ a b c d e : Rat,
          a + a + (b + e) + c + d + (-a + -b + -c + -d) = a + e by
        intro a b c d e
        rw [show a + a + (b + e) + c + d + (-a + -b + -c + -d) =
          (a + -a) + (b + -b) + (c + -c) + (d + -d) + (a + e) by ac_rfl,
          Rat.add_neg_cancel, Rat.add_neg_cancel, Rat.add_neg_cancel, Rat.add_neg_cancel,
          Rat.zero_add, Rat.zero_add, Rat.zero_add, Rat.zero_add]
      exact hz (2 * mr * dra) (ratSq dra) (4 * u64 * r2m) (4 * eta64) (3 * ratSq dra)
    have hr2E : r2m = ratSq mr + 2 * mr * dr + ratSq dr := r_sq_add mr dr
    rw [hdif, hr2E, Rat.mul_add, Rat.mul_add,
      show 5 * u64 * (2 * mr * dr) = 10 * u64 * (mr * dr) by rw [← r_nmul 5 2 10 rfl]; ac_rfl]
    have h1 : 5 * u64 * ratSq mr ≤ (1 / 4) * (mr * dr) := by
      have hm2 := r_ml (r_ml (r_tr (r_le_add_r (r_mn (r_nle 0 20 rfl) r_e_nn)) hDrGe) hMrNN)
        (r_qnn 1 4 rfl)
      rwa [show (1 / 4) * (mr * (20 * u64 * mr)) = 5 * u64 * ratSq mr by
        unfold ratSq; rw [show (1 / 4) * (mr * (20 * u64 * mr)) =
          ((1 / 4) * 20) * u64 * (mr * mr) by ac_rfl, r_qmul_n 1 4 20 5 rfl]] at hm2
    have hsum := r_add3 h1 (r_mr (card_cu_n 10 1 4 rfl) (r_mn hMrNN hdrNN))
      (r_mr (card_cu_n 5 3 4 rfl) (ratSq_nonneg dr))
    rw [← Rat.add_mul, r_qadd_q 1 4 1 4 1 2 rfl] at hsum
    exact r_tr hsum (r_ar (r_le_one_mul (r_qle_n 1 2 1 rfl) (r_mn hMrNN hdrNN)))
  have hHFSlack : 4 * u64 * halfFit ≤ halfFitErr - (halfFit - (1 / 2) * fitEx) := by
    have h1 : 4 * u64 * halfFit ≤ 3 * u64 * nr2 + eta64 := by
      refine r_tr (r_ml hHF_ub r_4u_nn) ?_
      rw [Rat.mul_add, show 4 * u64 * ((3 / 4) * nr2) = 3 * u64 * nr2 by
          rw [show 4 * u64 * ((3 / 4) * nr2) = (4 * (3 / 4)) * (u64 * nr2) by ac_rfl,
            r_nmul_q 4 3 4 3 rfl, Rat.mul_assoc],
        show 4 * u64 * (10 * (n : Rat) * eta64) = (40 * (n : Rat) * u64) * eta64 by
          rw [← r_nmul 4 10 40 rfl]; ac_rfl]
      exact r_al (r_le_one_mul (card_mu_nn hnMax 40 1 rfl) r_e_nn)
    have h5 : 5 * u64 * nr2 ≤ (n : Rat) * (fitRowErr - pAct) := by
      have hm := r_ml hRowSlack (r_nn (n := n))
      rwa [show (n : Rat) * (5 * u64 * r2m) = 5 * u64 * nr2 by dsimp only [nr2]; ac_rfl] at hm
    have h6 : (n : Rat) * ((8 * u64 * nr2 + 8 * eta64) - pAdd) =
        (n : Rat) * (3 * u64 * nr2 + 3 * eta64) := by
      congr 1; dsimp only [pAdd]; unfold puFitAddStep; dsimp only [nr2, r2m]
      rw [show (8 : Rat) * u64 * nr2 = 5 * u64 * nr2 + 3 * u64 * nr2 by
          rw [← r_nadd 5 3 8 rfl, Rat.add_mul, Rat.add_mul],
        show (8 : Rat) * eta64 = 5 * eta64 + 3 * eta64 by rw [← r_nadd 5 3 8 rfl, Rat.add_mul]]
      simp only [Rat.sub_eq_add_neg, Rat.neg_add]
      rw [show 5 * u64 * nr2 + 3 * u64 * nr2 + (5 * eta64 + 3 * eta64) +
          (-(5 * u64 * nr2) + -(5 * eta64)) = (5 * u64 * nr2 + -(5 * u64 * nr2)) +
          (5 * eta64 + -(5 * eta64)) + (3 * u64 * nr2 + 3 * eta64) by ac_rfl,
        Rat.add_neg_cancel, Rat.add_neg_cancel, Rat.zero_add, Rat.zero_add]
    have h7 : 3 * u64 * nr2 + 3 * eta64 ≤ (n : Rat) * (3 * u64 * nr2 + 3 * eta64) :=
      r_one_le_mul hn1 (r_an (r_mn (r_mn (r_nle 0 3 rfl) r_u_nn) hnr2NN)
        (r_mn (r_nle 0 3 rfl) r_e_nn))
    have hdif : fitSumErr - (n : Rat) * (pAct + pAdd) =
        (n : Rat) * (fitRowErr - pAct) + (n : Rat) * ((8 * u64 * nr2 + 8 * eta64) - pAdd) := by
      dsimp only [fitSumErr, nr2]; simp only [Rat.mul_add, Rat.sub_eq_add_neg, Rat.neg_add,
        Rat.mul_neg]; ac_rfl
    have h8 : 3 * u64 * nr2 + eta64 ≤ (1 / 2) * (fitSumErr - (n : Rat) * (pAct + pAdd)) := by
      rw [hdif, h6]
      have hsum := r_add_le h5 h7
      rw [show 5 * u64 * nr2 + (3 * u64 * nr2 + 3 * eta64) = 8 * (u64 * nr2) + 3 * eta64 by
        rw [← r_nadd 5 3 8 rfl, Rat.add_mul]; ac_rfl] at hsum
      have hm := r_ml hsum (r_qnn 1 2 rfl)
      rw [Rat.mul_add, show (1 / 2) * (8 * (u64 * nr2)) = 4 * (u64 * nr2) by
          rw [← Rat.mul_assoc, r_qmul_n 1 2 8 4 rfl],
        show (1 / 2) * (3 * eta64) = (3 / 2) * eta64 by
          rw [← Rat.mul_assoc, r_qmul_n_q 1 2 3 3 2 rfl]] at hm
      have hlow : 3 * u64 * nr2 + eta64 ≤ 4 * (u64 * nr2) + (3 / 2) * eta64 := by
        rw [Rat.mul_assoc]
        exact r_add_le (r_mr (r_nle 3 4 rfl) (r_mn r_u_nn hnr2NN))
          (r_one_le_mul (by rw [← r_qeq_n 2 2 1 rfl]; exact r_qle 2 2 3 2 rfl) r_e_nn)
      exact r_tr hlow hm
    have h9 : (1 / 2) * (fitSumErr - (n : Rat) * (pAct + pAdd)) ≤
        halfFitErr - (halfFit - (1 / 2) * fitEx) := by
      have hsub := r_sub_le (Rat.le_refl (a := halfFitErr)) hHF_err
      have heq : halfFitErr - ((1 / 2) * (n : Rat) * (pAct + pAdd) +
            4 * u64 * ((1 / 2) * M_fit) + 4 * eta64) =
          (1 / 2) * (fitSumErr - (n : Rat) * (pAct + pAdd)) := by
        dsimp only [halfFitErr]; rw [r_mul_sub (1 / 2), Rat.mul_assoc (1 / 2)]
        simp only [Rat.sub_eq_add_neg, Rat.neg_add]
        have hz := show ∀ a b c d : Rat, a + b + c + (-d + -b + -c) = a + -d by
          intro a b c d
          rw [show a + b + c + (-d + -b + -c) = (b + -b) + (c + -c) + (a + -d) by ac_rfl,
            Rat.add_neg_cancel, Rat.add_neg_cancel, Rat.zero_add, Rat.zero_add]
        exact hz ((1 / 2) * fitSumErr) (4 * u64 * ((1 / 2) * M_fit)) (4 * eta64)
          ((1 / 2) * ((n : Rat) * (pAct + pAdd)))
      exact heq ▸ hsub
    exact r_tr h1 (r_tr h8 h9)
  have hPenSlack : 4 * u64 * penHi + 4 * eta64 ≤
      penSumErr - ((K : Rat) * pStep + (K : Rat) * lStep) := by
    have h4p : 4 * u64 * penHi ≤ 5 * u64 * km0 + (1 / 2) * Rg.M_ρ * eta64 + eta64 := by
      refine r_tr (r_ml hPenUb852 r_4u_nn) ?_
      rw [Rat.mul_add, Rat.add_mul (24 : Rat), Rat.mul_add (K : Rat), Rat.mul_add,
        show 4 * u64 * ((5 / 4) * km0) = 5 * u64 * km0 by
          rw [show 4 * u64 * ((5 / 4) * km0) = (4 * (5 / 4)) * (u64 * km0) by ac_rfl,
            r_nmul_q 4 5 4 5 rfl, Rat.mul_assoc],
        show 4 * u64 * ((K : Rat) * (24 * eta64)) = (96 * (K : Rat) * u64) * eta64 by
          rw [← r_nmul 4 24 96 rfl]; ac_rfl,
        show 4 * u64 * ((K : Rat) * (3 * Rg.M_ρ * eta64)) =
          (12 * (K : Rat) * u64) * (Rg.M_ρ * eta64) by rw [← r_nmul 4 3 12 rfl]; ac_rfl,
        show 5 * u64 * km0 + (1 / 2) * Rg.M_ρ * eta64 + eta64 =
          5 * u64 * km0 + (eta64 + (1 / 2) * (Rg.M_ρ * eta64)) by ac_rfl]
      exact r_al (r_add_le (r_le_one_mul (card_mu_nn hK16N 96 1 rfl) r_e_nn)
        (r_mr (card_mu_q hK16N 12 1 2 rfl) hrmNN))
    have hstep : pStep + lStep + (5 * u64 * km0 + (5 + Rg.M_ρ) * eta64) ≤
        32 * u64 * m1 + (32 + 4 * Rg.M_ρ) * eta64 + 16 * u64 * ((K : Rat) * m1) + 16 * eta64 := by
      dsimp only [pStep, lStep]; unfold puPenStep puL0Step; rw [hm1Eq]
      have hL : 24 * u64 * m0 + 5 * u64 * km0 + (24 + 3 * Rg.M_ρ) * eta64 +
          (5 * u64 * ((K : Rat) * M_lam0) + 5 * eta64) + (5 * u64 * km0 + (5 + Rg.M_ρ) * eta64) =
          24 * (u64 * m0) + 10 * (u64 * km0) + 5 * (u64 * ((K : Rat) * M_lam0)) +
          34 * eta64 + 4 * (Rg.M_ρ * eta64) := by
        simp only [Rat.add_mul]
        rw [show (10 : Rat) * (u64 * km0) = 5 * u64 * km0 + 5 * u64 * km0 by
            rw [← r_nadd 5 5 10 rfl, Rat.add_mul]; ac_rfl,
          show (34 : Rat) * eta64 = 24 * eta64 + 5 * eta64 + 5 * eta64 by
            rw [← r_nadd 29 5 34 rfl, ← r_nadd 24 5 29 rfl, Rat.add_mul, Rat.add_mul],
          show (4 : Rat) * (Rg.M_ρ * eta64) = 3 * Rg.M_ρ * eta64 + Rg.M_ρ * eta64 by
            rw [← r_nadd 3 1 4 rfl, Rat.add_mul, Rat.one_mul]; ac_rfl]; ac_rfl
      have hR : 32 * u64 * (m0 + M_lam0) + (32 + 4 * Rg.M_ρ) * eta64 +
          16 * u64 * ((K : Rat) * (m0 + M_lam0)) + 16 * eta64 =
          (32 * (u64 * m0) + 16 * (u64 * km0) + 16 * (u64 * ((K : Rat) * M_lam0)) +
            48 * eta64 + 4 * (Rg.M_ρ * eta64)) + 32 * (u64 * M_lam0) := by
        dsimp only [km0]; simp only [Rat.mul_add, Rat.add_mul]
        rw [show (48 : Rat) * eta64 = 32 * eta64 + 16 * eta64 by
          rw [← r_nadd 32 16 48 rfl, Rat.add_mul]]; ac_rfl
      rw [hL, hR]
      exact r_tr (r_add_le (r_add4 (r_mr (r_nle 24 32 rfl) (r_mn r_u_nn hm0NN))
          (r_mr (r_nle 10 16 rfl) (r_mn r_u_nn (r_mn r_nn hm0NN)))
          (r_mr (r_nle 5 16 rfl) (r_mn r_u_nn (r_mn r_nn hMl0NN)))
          (r_mr (r_nle 34 48 rfl) r_e_nn)) Rat.le_refl)
        (r_le_add_r (r_mn (r_nle 0 32 rfl) (r_mn r_u_nn hMl0NN)))
    have h4p2 : 4 * u64 * penHi + 4 * eta64 ≤ 5 * u64 * km0 + (5 + Rg.M_ρ) * eta64 := by
      have h1 := r_ar (c := 4 * eta64) h4p
      rw [show 5 * u64 * km0 + (1 / 2) * Rg.M_ρ * eta64 + eta64 + 4 * eta64 =
          5 * u64 * km0 + (5 * eta64 + (1 / 2) * (Rg.M_ρ * eta64)) by
          rw [show (5 : Rat) * eta64 = eta64 + 4 * eta64 by
            rw [← r_nadd 1 4 5 rfl, Rat.add_mul, Rat.one_mul]]; ac_rfl] at h1
      rw [Rat.add_mul]; exact r_tr h1 (r_al (r_al (r_le_one_mul (r_qle_n 1 2 1 rfl) hrmNN)))
    have hge1 : 5 * u64 * km0 + (5 + Rg.M_ρ) * eta64 ≤
        (K : Rat) * (5 * u64 * km0 + (5 + Rg.M_ρ) * eta64) :=
      r_one_le_mul hK1R (r_an (r_mn (r_mn (r_nle 0 5 rfl) r_u_nn) (r_mn (r_nn (n := K)) hm0NN))
        (r_mn (r_an (r_nle 0 5 rfl) Rg.hMρ) r_e_nn))
    have hmK := r_ml hstep (r_nn (n := K))
    rw [Rat.mul_add (K : Rat), Rat.mul_add (K : Rat)] at hmK
    exact r_tr h4p2 (r_tr hge1 (r_le_sub_of_add_le hmK))
  have hbw : bwenHi - (1 / 2) * fitEx - penEx + (l0Hi - l0Ex) ≤
      ((halfFit - (1 / 2) * fitEx) + ((penHi - penEx) + (l0Hi - l0Ex))) +
      (4 * u64 * halfFit + (4 * u64 * penHi + 4 * eta64)) := by
    have hsub := r_ar (c := l0Hi - l0Ex)
      (r_sub_le (r_sub_le hBwHi (Rat.le_refl (a := (1 / 2) * fitEx))) (Rat.le_refl (a := penEx)))
    rwa [Rat.mul_add (4 * u64), show halfFit + penHi + (4 * u64 * halfFit + 4 * u64 * penHi) +
          4 * eta64 - (1 / 2) * fitEx - penEx + (l0Hi - l0Ex) =
        ((halfFit - (1 / 2) * fitEx) + ((penHi - penEx) + (l0Hi - l0Ex))) +
        (4 * u64 * halfFit + (4 * u64 * penHi + 4 * eta64)) by
      simp only [Rat.sub_eq_add_neg]; ac_rfl] at hsub
  have h2 := r_add_le (r_add_le (Rat.le_refl (a := halfFit - (1 / 2) * fitEx))
    (r_add_le (r_sub_le_add_comm hpenHi) (r_sub_le_add_comm hl0Hi))) (r_add_le hHFSlack hPenSlack)
  have hcancel : ∀ a b c d : Rat, a + b + (c - a + (d - b)) = c + d := fun a b c d => by
    simp only [Rat.sub_eq_add_neg]
    rw [show a + b + (c + -a + (d + -b)) = (a + -a) + (b + -b) + (c + d) by ac_rfl,
      Rat.add_neg_cancel, Rat.add_neg_cancel, Rat.zero_add, Rat.zero_add]
  rw [hcancel] at h2; exact r_tr hbw h2

theorem pu_final_combine_math {n p K : Nat} {B : BwenProblem n p} (Rg : BwenBoxRegime B)
    (hnPos : 1 ≤ n) (hnMax : n ≤ bwenMaxDim) (hpMax : p ≤ l0CardMaxP) (hKp : K ≤ p)
    {M_lam0 : Rat} (hMl0NN : 0 ≤ M_lam0) (hMl0200 : M_lam0 ≤ pow2Z 200)
    {fitEx penEx l0Ex fitHi halfFit penHi l0Hi bwenHi pHi : Rat}
    (hfitExNN : 0 ≤ fitEx)
    (hfitExUb : fitEx ≤ (n : Rat) * ratSq (l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β))
    (hpenExNN : 0 ≤ penEx) (hpenExUb : penEx ≤ (K : Rat) * puPen0 Rg.M_β Rg.M_lam Rg.M_ρ)
    (hl0ExNN : 0 ≤ l0Ex) (hl0ExUb : l0Ex ≤ (K : Rat) * M_lam0)
    (hfitLo : fitEx ≤ fitHi)
    (hfitHi : fitHi ≤ fitEx + (n : Rat) * (puFitRowAct K Rg.M_X Rg.M_y Rg.M_β +
      puFitAddStep n K Rg.M_X Rg.M_y Rg.M_β))
    (hpenLo : penEx ≤ penHi) (hpenHi : penHi ≤ penEx + (K : Rat) *
      puPenStep K Rg.M_β Rg.M_lam Rg.M_ρ)
    (hl0Lo : l0Ex ≤ l0Hi) (hl0Hi : l0Hi ≤ l0Ex + (K : Rat) * puL0Step K M_lam0)
    (hpenNZ : penHi ≠ 0 → 1 ≤ K) :
    ((1 / 2) * fitHi).abs ≤ pow2Z 950 ∧
    ((1 / 2) * fitHi ≤ halfFit →
      halfFit ≤ (1 / 2) * fitHi + 4 * u64 * ((1 / 2) * fitHi).abs + 4 * eta64 →
      (penHi ≠ 0 → (halfFit + penHi).abs ≤ pow2Z 950) ∧
      ((penHi ≠ 0 → halfFit + penHi ≤ bwenHi ∧
          bwenHi ≤ halfFit + penHi + 4 * u64 * (halfFit + penHi).abs + 4 * eta64) →
        (penHi = 0 → bwenHi = halfFit) →
        (l0Hi ≠ 0 → (bwenHi + l0Hi).abs ≤ pow2Z 950) ∧
        ((l0Hi ≠ 0 → bwenHi + l0Hi ≤ pHi ∧
            pHi ≤ bwenHi + l0Hi + 4 * u64 * (bwenHi + l0Hi).abs + 4 * eta64) →
          (l0Hi = 0 → pHi = bwenHi) →
          (1 / 2) * fitEx + penEx + l0Ex ≤ pHi ∧ pHi ≤ pow2Z 890 ∧
          pHi ≤ (1 / 2) * fitEx + penEx + l0Ex +
            l0LeafPrimalFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 ∧
          pHi ≤ (1 / 2) * fitEx + penEx + l0Ex + l0CardPrimalFpErr Rg M_lam0))) := by
  let mr := l0LeafMrK K Rg.M_y Rg.M_X Rg.M_β
  let dr := (K : Rat) * (20 * u64 * mr + 20 * eta64)
  let dra := (K : Rat) * puDeltaRStep K Rg.M_X Rg.M_y Rg.M_β
  let r2m := puR2Max K Rg.M_X Rg.M_y Rg.M_β
  let m0 := puPen0 Rg.M_β Rg.M_lam Rg.M_ρ
  let m1 := Rg.M_lam * Rg.M_β + (1 / 2) * Rg.M_ρ * ratSq Rg.M_β + M_lam0
  let fitRowErr := 2 * mr * dr + ratSq dr + 4 * u64 * r2m + 4 * eta64
  let fitSumErr := (n : Rat) * fitRowErr + (n : Rat) * (8 * u64 * ((n : Rat) * r2m) + 8 * eta64)
  let M_fit := (n : Rat) * r2m + fitSumErr
  let halfFitErr := (1 / 2) * fitSumErr + 4 * u64 * ((1 / 2) * M_fit) + 4 * eta64
  let penSumErr := (K : Rat) * (32 * u64 * m1 + (32 + 4 * Rg.M_ρ) * eta64 +
    16 * u64 * ((K : Rat) * m1) + 16 * eta64)
  let M_tot := (1 / 2) * M_fit + (K : Rat) * m1 + halfFitErr + penSumErr
  let nr2 := (n : Rat) * r2m
  let p852 := pow2Z 852
  let base := (1 / 2) * fitEx + penEx + l0Ex
  have hMrNN := pu_mrK_nonneg K Rg.hMX Rg.hMy Rg.hMβ
  have hr2mNN : 0 ≤ r2m := ratSq_nonneg _
  have hr2m832 : r2m ≤ pow2Z 832 := pu_r2Max_le_pow832 Rg hpMax hKp
  have ⟨hm0NN, hm0_602, _⟩ := pu_pen0_bounds Rg
  have hm1Eq : m1 = m0 + M_lam0 := rfl
  have hm1NN : 0 ≤ m1 := hm1Eq ▸ r_an hm0NN hMl0NN
  have hn1 : (1 : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr hnPos
  have hn20N : n ≤ 1048576 := hnMax
  have hK16N : K ≤ 16384 := Nat.le_trans hKp hpMax
  have hK16 : (K : Rat) ≤ 16384 := Rat.natCast_le_natCast.mpr hK16N
  have hnr2NN : 0 ≤ nr2 := r_mn r_nn hr2mNN
  have hKm0NN : 0 ≤ (K : Rat) * m0 := r_mn r_nn hm0NN
  have hKMl0NN : 0 ≤ (K : Rat) * M_lam0 := r_mn r_nn hMl0NN
  have hrmNN : 0 ≤ Rg.M_ρ * eta64 := r_mn Rg.hMρ r_e_nn
  have hp852NN : 0 ≤ p852 := Rat.le_of_lt (pow2Z_pos 852)
  have h5nu : 4 * u64 + 5 * (n : Rat) * u64 ≤ 1 / 4 := by
    have h := r_add_le (card_cu_n 4 1 8 rfl) (card_mu_q hn20N 5 1 8 rfl)
    rwa [r_qadd_q 1 8 1 8 1 4 rfl] at h
  have hdr2 : dr = 2 * dra := by
    dsimp only [dr, dra]; unfold puDeltaRStep; dsimp only [mr]
    rw [Rat.mul_add (K : Rat), Rat.mul_add (K : Rat), Rat.mul_add 2,
      ← r_nmul 2 10 20 rfl]; ac_rfl
  have hdNN : 0 ≤ dra := r_mn r_nn
    (r_an (r_mn (r_mn (r_nle 0 10 rfl) r_u_nn) hMrNN) (r_mn (r_nle 0 10 rfl) r_e_nn))
  have hdrNN : 0 ≤ dr := hdr2 ▸ r_mn (r_nle 0 2 rfl) hdNN
  have hMrSqR2 : ratSq mr + 2 * mr * dra + ratSq dra ≤ r2m := card_mr_dra_sq K Rg
  have hRowLe : puFitRowAct K Rg.M_X Rg.M_y Rg.M_β ≤ fitRowErr := by
    unfold puFitRowAct; dsimp only [fitRowErr]; rw [hdr2]
    have hsq2 : ratSq (2 * dra) = 4 * ratSq dra := by unfold ratSq; rw [← r_nmul 2 2 4 rfl]; ac_rfl
    rw [hsq2, show 2 * mr * (2 * dra) = 4 * (mr * dra) by rw [← r_nmul 2 2 4 rfl]; ac_rfl,
      show 2 * mr * dra = 2 * (mr * dra) by ac_rfl]
    exact r_add4 (r_mr (r_nle 2 4 rfl) (r_mn hMrNN hdNN))
      (r_one_le_mul (r_nle 1 4 rfl) (ratSq_nonneg dra)) Rat.le_refl Rat.le_refl
  have hAddLe : puFitAddStep n K Rg.M_X Rg.M_y Rg.M_β ≤ 8 * u64 * nr2 + 8 * eta64 := by
    unfold puFitAddStep; rw [Rat.mul_assoc 5, Rat.mul_assoc 8]
    exact r_add_le (r_mr (r_nle 5 8 rfl) (r_mn r_u_nn hnr2NN)) (r_mr (r_nle 5 8 rfl) r_e_nn)
  have hFitLeMFit : fitHi ≤ M_fit := by
    have h3 : ratSq mr ≤ r2m :=
      r_tr (r_le_add_r (r_an (r_mn (r_mn (r_nle 0 2 rfl) hMrNN) hdNN) (ratSq_nonneg dra)))
        (by rw [← Rat.add_assoc]; exact hMrSqR2)
    have hsum := r_tr hfitHi (r_add_le (r_tr hfitExUb (r_ml h3 r_nn))
      (r_ml (r_add_le hRowLe hAddLe) r_nn))
    rwa [Rat.mul_add (n : Rat)] at hsum
  have hnr852 : nr2 ≤ p852 := by
    have h20 : (n : Rat) ≤ pow2Z ((20 : Nat) : Int) := by
      rw [pow2Z_ofNat_eq 20]; exact Rat.natCast_le_natCast.mpr hn20N
    have hm := rat_mul_le_mul r_nn hr2mNN h20 hr2m832; rwa [← pow2Z_add] at hm
  have h9ne : 9 * (n : Rat) * eta64 ≤ 1 := card_me_nn hn20N 9 1 rfl
  have hFit854 : fitHi ≤ (5 / 4) * nr2 + 9 * (n : Rat) * eta64 := by
    have h1 := r_tr hfitHi (r_ar hfitExUb)
    unfold puFitRowAct puFitAddStep at h1; dsimp only [mr, nr2, r2m, dra] at h1 ⊢
    rw [show (n : Rat) * ratSq mr + (n : Rat) * (2 * mr * dra + ratSq dra + 4 * u64 * r2m +
          4 * eta64 + (5 * u64 * ((n : Rat) * r2m) + 5 * eta64)) =
        (n : Rat) * (ratSq mr + 2 * mr * dra + ratSq dra) +
        (4 * u64 + 5 * (n : Rat) * u64) * ((n : Rat) * r2m) + 9 * (n : Rat) * eta64 by
        rw [show (9 : Rat) * (n : Rat) * eta64 =
          (n : Rat) * (4 * eta64) + (n : Rat) * (5 * eta64) by
          rw [← r_nadd 4 5 9 rfl, Rat.add_mul, Rat.add_mul]; ac_rfl]
        simp only [Rat.mul_add, Rat.add_mul]; ac_rfl] at h1
    have h2 := r_add3 (r_ml hMrSqR2 (r_nn (n := n))) (r_mr h5nu hnr2NN)
      (Rat.le_refl (a := 9 * (n : Rat) * eta64))
    rw [r_add_q4] at h2; exact r_tr h1 h2
  have hHalfFitAbs : ((1 / 2) * fitHi).abs = (1 / 2) * fitHi :=
    r_abs_nn (r_mn (r_qnn 1 2 rfl) (r_tr hfitExNN hfitLo))
  have hHalfFit950 : ((1 / 2) * fitHi).abs ≤ pow2Z 950 := by
    rw [hHalfFitAbs]
    have h2 : (5 / 4) * nr2 + 9 * (n : Rat) * eta64 ≤ 4 * p852 := by
      have ha := r_tr (r_ml hnr852 (r_qnn 5 4 rfl)) (r_mr (r_qle_n 5 4 3 rfl) hp852NN)
      have hsum := r_add_le ha (r_tr h9ne (pow2Z_one_le (k := 852) (by decide)))
      rwa [show 3 * p852 + p852 = 4 * p852 by rw [← r_nadd 3 1 4 rfl, Rat.add_mul, Rat.one_mul]]
        at hsum
    exact r_tr (r_le_one_mul (r_qle_n 1 2 1 rfl) (r_tr hfitExNN hfitLo))
      (r_tr hFit854 (r_tr h2 (pow2Z_mul4_le Rat.le_refl (by decide))))
  have hPenUb852 : penHi ≤ (5 / 4) * ((K : Rat) * m0) +
      (K : Rat) * ((24 + 3 * Rg.M_ρ) * eta64) := by
    have h2 : 5 * u64 * ((K : Rat) * m0) ≤ (1 / 8) * m0 := by
      rw [show 5 * u64 * ((K : Rat) * m0) = (5 * (K : Rat) * u64) * m0 by ac_rfl]
      exact r_mr (card_mu_q hK16N 5 1 8 rfl) hm0NN
    have hm := r_ml (r_add_le (r_mr (card_cu_n 24 1 8 rfl) hm0NN) h2) (r_nn (n := K))
    rw [← Rat.add_mul, r_qadd_q 1 8 1 8 1 4 rfl, show (K : Rat) * ((1 / 4) * m0) =
      (1 / 4) * ((K : Rat) * m0) by ac_rfl] at hm
    unfold puPenStep at hpenHi; dsimp only [m0] at hpenExUb hpenHi ⊢
    rw [Rat.mul_add (K : Rat), ← Rat.add_assoc] at hpenHi
    have hsum := r_tr hpenHi (r_ar (r_add_le hpenExUb hm)); rwa [r_add_q4] at hsum
  have hL0Ub852 : l0Hi ≤ (5 / 4) * ((K : Rat) * M_lam0) + 5 * (K : Rat) * eta64 := by
    unfold puL0Step at hl0Hi
    rw [Rat.mul_add (K : Rat), ← Rat.add_assoc, show (K : Rat) * (5 * u64 * ((K : Rat) * M_lam0)) =
        (5 * (K : Rat) * u64) * ((K : Rat) * M_lam0) by ac_rfl,
      show (K : Rat) * (5 * eta64) = 5 * (K : Rat) * eta64 by ac_rfl] at hl0Hi
    have hsum := r_tr hl0Hi (r_ar (r_add_le hl0ExUb (r_mr (card_mu_q hK16N 5 1 4 rfl) hKMl0NN)))
    rwa [r_add_q4] at hsum
  have hKm0_616 : (K : Rat) * m0 ≤ pow2Z 616 := by
    have h14 : (K : Rat) ≤ pow2Z ((14 : Nat) : Int) := by rw [pow2Z_ofNat_eq 14]; exact hK16
    have hm := rat_mul_le_mul r_nn hm0NN h14 hm0_602; rwa [← pow2Z_add] at hm
  have hKl0_214 : (K : Rat) * M_lam0 ≤ pow2Z 214 := by
    have h14 : (K : Rat) ≤ pow2Z ((14 : Nat) : Int) := by rw [pow2Z_ofNat_eq 14]; exact hK16
    have hm := rat_mul_le_mul r_nn hMl0NN h14 hMl0200; rwa [← pow2Z_add] at hm
  have hPenSmallE : (K : Rat) * ((24 + 3 * Rg.M_ρ) * eta64) ≤ 100000 := by
    rw [Rat.add_mul, Rat.mul_add (K : Rat),
      show (K : Rat) * (24 * eta64) = 24 * (K : Rat) * eta64 by ac_rfl,
      show (K : Rat) * (3 * Rg.M_ρ * eta64) = (3 * (K : Rat)) * (Rg.M_ρ * eta64) by ac_rfl]
    have h2 : (3 * (K : Rat)) * (Rg.M_ρ * eta64) ≤ 50000 :=
      r_tr (r_mr (r_tr (r_ml hK16 (r_nle 0 3 rfl)) (by
        rw [r_nmul 3 16384 49152 rfl]; exact r_nle 49152 50000 rfl)) hrmNN)
        (by have h := r_ml (card_MrE_le Rg) (r_nle 0 50000 rfl); rwa [Rat.mul_one] at h)
    exact r_tr (r_add_le (card_me_nn hK16N 24 1 rfl) h2)
      (by rw [r_nadd 1 50000 50001 rfl]; exact r_nle 50001 100000 rfl)
  have hL0SmallE : 5 * (K : Rat) * eta64 ≤ 1 := card_me_nn hK16N 5 1 rfl
  refine ⟨hHalfFit950, fun hHF1 hHF2 => ?_⟩
  rw [hHalfFitAbs] at hHF2
  have hHalfNN : 0 ≤ halfFit := r_tr (r_mn (r_qnn 1 2 rfl) (r_tr hfitExNN hfitLo)) hHF1
  have hPenHiNN : 0 ≤ penHi := r_tr hpenExNN hpenLo
  have hL0HiNN : 0 ≤ l0Hi := r_tr hl0ExNN hl0Lo
  have h4uHalfEq : 4 * u64 * ((1 / 2) * fitHi) = 2 * u64 * fitHi := by
    rw [show 4 * u64 * ((1 / 2) * fitHi) = (4 * (1 / 2)) * (u64 * fitHi) by ac_rfl,
      r_nmul_q 4 1 2 2 rfl, Rat.mul_assoc]
  have hHF_ub : halfFit ≤ (3 / 4) * nr2 + 10 * (n : Rat) * eta64 := by
    have hHF2' : halfFit ≤ (1 / 2) * fitHi + 2 * u64 * fitHi + 4 * eta64 := h4uHalfEq ▸ hHF2
    refine r_tr hHF2' (r_tr (r_ar (r_add_le (r_ml hFit854 (r_qnn 1 2 rfl))
      (r_ml hFit854 (r_mn (r_nle 0 2 rfl) r_u_nn)))) ?_)
    rw [Rat.mul_add (1 / 2), Rat.mul_add (2 * u64),
      show (1 / 2) * ((5 / 4) * nr2) = (5 / 8) * nr2 by
        rw [← Rat.mul_assoc, r_qmul_q 1 2 5 4 5 8 rfl],
      show (1 / 2) * (9 * (n : Rat) * eta64) = (9 / 2) * ((n : Rat) * eta64) by
        rw [← r_qmul_n_q 1 2 9 9 2 rfl]; ac_rfl,
      show 2 * u64 * ((5 / 4) * nr2) = ((5 / 2) * u64) * nr2 by
        rw [← r_nmul_q_q 2 5 4 5 2 rfl]; ac_rfl,
      show 2 * u64 * (9 * (n : Rat) * eta64) = (18 * (n : Rat) * u64) * eta64 by
        rw [← r_nmul 2 9 18 rfl]; ac_rfl]
    have hA : (5 / 8) * nr2 + ((5 / 2) * u64) * nr2 ≤ (3 / 4) * nr2 := by
      have h := r_al (c := (5 / 8) * nr2) (r_mr (card_cu_q 5 2 1 8 rfl) hnr2NN)
      rwa [show (5 / 8 : Rat) * nr2 + (1 / 8) * nr2 = (3 / 4) * nr2 by
        rw [← Rat.add_mul, r_qadd_q 5 8 1 8 3 4 rfl]] at h
    have hB : (9 / 2) * ((n : Rat) * eta64) + (18 * (n : Rat) * u64) * eta64 + 4 * eta64 ≤
        10 * (n : Rat) * eta64 := by
      have h2 := r_tr (r_add_le (r_le_one_mul (card_mu_nn hn20N 18 1 rfl) r_e_nn)
        (Rat.le_refl (a := 4 * eta64))) (by
        rw [show eta64 + 4 * eta64 = 5 * eta64 by
          rw [← r_nadd 1 4 5 rfl, Rat.add_mul, Rat.one_mul]]
        exact r_one_le_mul hn1 (r_mn (r_nle 0 5 rfl) r_e_nn))
      have h3 := r_add_le (Rat.le_refl (a := (9 / 2) * ((n : Rat) * eta64))) h2
      rw [show (n : Rat) * (5 * eta64) = 5 * ((n : Rat) * eta64) by ac_rfl,
        show (9 / 2 : Rat) * ((n : Rat) * eta64) + 5 * ((n : Rat) * eta64) =
          (19 / 2) * ((n : Rat) * eta64) by rw [← Rat.add_mul, r_qadd_n 9 2 5 19 rfl]] at h3
      rw [Rat.add_assoc, show 10 * (n : Rat) * eta64 = 10 * ((n : Rat) * eta64) by ac_rfl]
      exact r_tr h3 (r_mr (r_qle_n 19 2 10 rfl) (r_mn r_nn r_e_nn))
    rw [show (5 / 8) * nr2 + (9 / 2) * ((n : Rat) * eta64) +
        (((5 / 2) * u64) * nr2 + (18 * (n : Rat) * u64) * eta64) + 4 * eta64 =
        ((5 / 8) * nr2 + ((5 / 2) * u64) * nr2) +
        ((9 / 2) * ((n : Rat) * eta64) + (18 * (n : Rat) * u64) * eta64 + 4 * eta64) by ac_rfl]
    exact r_add_le hA hB
  have hHF_err : halfFit - (1 / 2) * fitEx ≤ (1 / 2) * (n : Rat) *
      (puFitRowAct K Rg.M_X Rg.M_y Rg.M_β + puFitAddStep n K Rg.M_X Rg.M_y Rg.M_β) +
      4 * u64 * ((1 / 2) * M_fit) + 4 * eta64 := by
    have h1 := r_ml (r_sub_le_add_comm hfitHi) (r_qnn 1 2 rfl)
    rw [r_mul_sub, ← Rat.mul_assoc] at h1
    have hsub := r_sub_le hHF2 (Rat.le_refl (a := (1 / 2) * fitEx))
    rw [show (1 / 2) * fitHi + 4 * u64 * ((1 / 2) * fitHi) + 4 * eta64 - (1 / 2) * fitEx =
      ((1 / 2) * fitHi - (1 / 2) * fitEx) + 4 * u64 * ((1 / 2) * fitHi) + 4 * eta64 by
      simp only [Rat.sub_eq_add_neg]; ac_rfl] at hsub
    exact r_tr hsub (r_add3 h1 (r_ml (r_ml hFitLeMFit (r_qnn 1 2 rfl)) r_4u_nn) Rat.le_refl)
  have hHF_le_err : halfFit - (1 / 2) * fitEx ≤ halfFitErr := by
    have hm := r_ml (r_add_le hRowLe hAddLe) (r_mn (r_qnn 1 2 rfl) (r_nn (n := n)))
    rw [show (1 / 2) * (n : Rat) * (fitRowErr + (8 * u64 * nr2 + 8 * eta64)) = (1 / 2) * fitSumErr
      by dsimp only [fitSumErr, nr2]; rw [Rat.mul_assoc (1 / 2), Rat.mul_add (n : Rat)]] at hm
    exact r_tr hHF_err (r_ar (r_ar hm))
  have h100k2_852 : (100002 : Rat) ≤ p852 :=
    r_tr (by rw [pow2Z_ofNat_eq 17]; exact r_nle 100002 (2 ^ 17) rfl) (pow2Z_le_of_le (by decide))
  have hhpUb : halfFit + penHi ≤ 3 * p852 := by
    have h2 : 10 * (n : Rat) * eta64 + (K : Rat) * ((24 + 3 * Rg.M_ρ) * eta64) ≤ p852 :=
      r_tr (r_add_le (card_me_nn hn20N 10 2 rfl) hPenSmallE)
        (by rw [r_nadd 2 100000 100002 rfl]; exact h100k2_852)
    have htot := r_add_le hHF_ub hPenUb852
    rw [show (3 / 4) * nr2 + 10 * (n : Rat) * eta64 +
        ((5 / 4) * ((K : Rat) * m0) + (K : Rat) * ((24 + 3 * Rg.M_ρ) * eta64)) =
        ((3 / 4) * nr2 + (5 / 4) * ((K : Rat) * m0)) +
        (10 * (n : Rat) * eta64 + (K : Rat) * ((24 + 3 * Rg.M_ρ) * eta64)) by ac_rfl] at htot
    have h34 : (3 / 4) * nr2 + (5 / 4) * ((K : Rat) * m0) ≤ 2 * p852 := by
      have hs := r_add_le (r_ml hnr852 (r_qnn 3 4 rfl))
        (r_ml (r_tr hKm0_616 (pow2Z_le_of_le (by decide : (616 : Int) ≤ 852))) (r_qnn 5 4 rfl))
      rwa [← Rat.add_mul, r_qadd_q 3 4 5 4 2 1 rfl, r_qeq_n 2 1 2 rfl] at hs
    have hsum := r_tr htot (r_add_le h34 h2)
    rwa [show 2 * p852 + p852 = 3 * p852 by rw [← r_nadd 2 1 3 rfl, Rat.add_mul, Rat.one_mul]]
      at hsum
  have hPenPlusHF_950 : (halfFit + penHi).abs ≤ pow2Z 950 := by
    rw [r_abs_nn (r_an hHalfNN hPenHiNN)]
    exact r_tr hhpUb (r_tr (r_mr (r_nle 3 4 rfl) hp852NN) (pow2Z_mul4_le Rat.le_refl (by decide)))
  refine ⟨fun _ => hPenPlusHF_950, fun hBwNZ hBwZ => ?_⟩
  have hBwGe : (1 / 2) * fitEx + penEx ≤ bwenHi := by
    by_cases hp0 : penHi = 0
    · rw [hBwZ hp0, Rat.le_antisymm (hp0 ▸ hpenLo) hpenExNN, Rat.add_zero]
      exact r_tr (r_ml hfitLo (r_qnn 1 2 rfl)) hHF1
    · exact r_tr (r_add_le (r_tr (r_ml hfitLo (r_qnn 1 2 rfl)) hHF1) hpenLo) (hBwNZ hp0).1
  have hBwNN : 0 ≤ bwenHi := r_tr (r_an (r_mn (r_qnn 1 2 rfl) hfitExNN) hpenExNN) hBwGe
  have h4e852 : 4 * eta64 ≤ (1 / 4) * p852 :=
    r_tr (card_ce_le (by rw [r_nmul_q 5120000000 1 4 1280000000 rfl]; exact r_nle 4 1280000000 rfl)
      (r_qnn 1 4 rfl))
      (by have h := r_ml (pow2Z_one_le (k := 852) (by decide)) (r_qnn 1 4 rfl)
          rwa [Rat.mul_one] at h)
  have hBwUb860 : bwenHi ≤ 4 * p852 := by
    by_cases hp0 : penHi = 0
    · rw [hBwZ hp0]
      exact r_tr (r_le_add_r hPenHiNN) (r_tr hhpUb (r_mr (r_nle 3 4 rfl) hp852NN))
    · have h2 := (hBwNZ hp0).2; rw [r_abs_nn (r_an hHalfNN hPenHiNN)] at h2
      have h4u := r_tr (r_mr (card_cu_n 4 1 4 rfl) (r_an hHalfNN hPenHiNN))
        (r_ml hhpUb (r_qnn 1 4 rfl))
      have htot := r_tr h2 (r_add3 hhpUb h4u h4e852)
      rwa [show 3 * p852 + (1 / 4) * (3 * p852) + (1 / 4) * p852 = 4 * p852 by
        rw [← Rat.mul_assoc, r_qmul_n_q 1 4 3 3 4 rfl, ← Rat.add_mul, ← Rat.add_mul,
          r_nadd_q 3 3 4 15 rfl, r_qadd_q 15 4 1 4 4 1 rfl, r_qeq_n 4 1 4 rfl]] at htot
  have hblUb : bwenHi + l0Hi ≤ 7 * p852 := by
    have hl03 : l0Hi ≤ 3 * p852 := by
      have ha := r_tr (r_ml (r_tr hKl0_214 (pow2Z_le_of_le (by decide))) (r_qnn 5 4 rfl))
        (r_mr (r_qle_n 5 4 2 rfl) hp852NN)
      have hs := r_tr hL0Ub852 (r_add_le ha (r_tr hL0SmallE (pow2Z_one_le (k := 852) (by decide))))
      rwa [show 2 * p852 + p852 = 3 * p852 by rw [← r_nadd 2 1 3 rfl, Rat.add_mul, Rat.one_mul]]
        at hs
    have hsum := r_add_le hBwUb860 hl03; rwa [← Rat.add_mul, r_nadd 4 3 7 rfl] at hsum
  have h16_890 : 16 * p852 ≤ pow2Z 890 := by
    have h1 := pow2Z_mul4_le (x := p852) (k := 852) (c := 854) Rat.le_refl (by decide)
    have h2 := pow2Z_mul4_le (x := 4 * p852) (k := 854) (c := 890) h1 (by decide)
    rwa [← Rat.mul_assoc, r_nmul 4 4 16 rfl] at h2
  have hBwPlusL0_950 : (bwenHi + l0Hi).abs ≤ pow2Z 950 := by
    rw [r_abs_nn (r_an hBwNN hL0HiNN)]
    exact r_tr hblUb (r_tr (r_mr (r_nle 7 16 rfl) hp852NN)
      (r_tr h16_890 (pow2Z_le_of_le (by decide))))
  refine ⟨fun _ => hBwPlusL0_950, fun hPNZ hPZ => ?_⟩
  have hPGe : base ≤ pHi := by
    by_cases hl0 : l0Hi = 0
    · rw [hPZ hl0]; dsimp only [base]; rw [Rat.le_antisymm (hl0 ▸ hl0Lo) hl0ExNN, Rat.add_zero]
      exact hBwGe
    · exact r_tr (r_add_le hBwGe hl0Lo) (hPNZ hl0).1
  have hP890 : pHi ≤ pow2Z 890 := by
    by_cases hl0 : l0Hi = 0
    · rw [hPZ hl0]; exact r_tr hBwUb860 (r_tr (r_mr (r_nle 4 16 rfl) hp852NN) h16_890)
    · have h2 := (hPNZ hl0).2; rw [r_abs_nn (r_an hBwNN hL0HiNN)] at h2
      have htot := r_tr h2 (r_add3 hblUb
        (r_tr (r_le_one_mul (card_cu_nn 4 1 rfl) (r_an hBwNN hL0HiNN)) hblUb)
        (r_tr h4e852 (r_le_one_mul (r_qle_n 1 4 1 rfl) hp852NN)))
      rw [show 7 * p852 + 7 * p852 + p852 = 15 * p852 by
        rw [← r_nadd 14 1 15 rfl, ← r_nadd 7 7 14 rfl, Rat.add_mul, Rat.add_mul, Rat.one_mul]]
        at htot
      exact r_tr htot (r_tr (r_mr (r_nle 15 16 rfl) hp852NN) h16_890)
  have hErrK : pHi ≤ base + l0LeafPrimalFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 := by
    have hGoalEq : l0LeafPrimalFpErrK n K Rg.M_X Rg.M_y Rg.M_β Rg.M_lam Rg.M_ρ M_lam0 =
        halfFitErr + penSumErr + 4 * u64 * M_tot + 4 * eta64 := rfl
    rw [hGoalEq]
    have hfitRowNN : 0 ≤ fitRowErr := r_an (r_an (r_an (r_mn (r_mn (r_nle 0 2 rfl) hMrNN) hdrNN)
      (ratSq_nonneg dr)) (r_mn r_4u_nn hr2mNN)) (r_mn (r_nle 0 4 rfl) r_e_nn)
    have hfitSumNN : 0 ≤ fitSumErr := r_an (r_mn r_nn hfitRowNN)
      (r_mn r_nn (r_an (r_mn (r_mn (r_nle 0 8 rfl) r_u_nn) hnr2NN) (r_mn (r_nle 0 8 rfl) r_e_nn)))
    have hMFitNN : 0 ≤ M_fit := r_an hnr2NN hfitSumNN
    have hHFErrNN : 0 ≤ halfFitErr := r_an (r_an (r_mn (r_qnn 1 2 rfl) hfitSumNN)
      (r_mn r_4u_nn (r_mn (r_qnn 1 2 rfl) hMFitNN))) (r_mn (r_nle 0 4 rfl) r_e_nn)
    have hPenSumNN : 0 ≤ penSumErr := r_mn r_nn (r_an (r_an (r_an
      (r_mn (r_mn (r_nle 0 32 rfl) r_u_nn) hm1NN)
      (r_mn (r_an (r_nle 0 32 rfl) (r_mn (r_nle 0 4 rfl) Rg.hMρ)) r_e_nn))
      (r_mn (r_mn (r_nle 0 16 rfl) r_u_nn) (r_mn r_nn hm1NN))) (r_mn (r_nle 0 16 rfl) r_e_nn))
    have hMtotNN : 0 ≤ M_tot :=
      r_an (r_an (r_an (r_mn (r_qnn 1 2 rfl) hMFitNN) (r_mn r_nn hm1NN)) hHFErrNN) hPenSumNN
    have hBwPlusL0_err : (bwenHi - (1 / 2) * fitEx - penEx) + (l0Hi - l0Ex) ≤
        halfFitErr + penSumErr := by
      by_cases hp0 : penHi = 0
      · rw [hBwZ hp0, Rat.le_antisymm (hp0 ▸ hpenLo) hpenExNN, Rat.sub_eq_add_neg, Rat.neg_zero,
          Rat.add_zero]
        have h1 : puL0Step K M_lam0 ≤ 32 * u64 * m1 + (32 + 4 * Rg.M_ρ) * eta64 +
            16 * u64 * ((K : Rat) * m1) + 16 * eta64 := by
          unfold puL0Step; rw [hm1Eq]
          have h516 : 5 * u64 * ((K : Rat) * M_lam0) ≤ 16 * u64 * ((K : Rat) * (m0 + M_lam0)) := by
            rw [Rat.mul_add (K : Rat), Rat.mul_add (16 * u64), Rat.mul_assoc 5, Rat.mul_assoc 16,
              Rat.mul_assoc 16]
            exact r_tr (r_mr (r_nle 5 16 rfl) (r_mn r_u_nn hKMl0NN))
              (r_le_add_l (r_mn (r_nle 0 16 rfl) (r_mn r_u_nn hKm0NN)))
          have hsum := r_add_le h516 (r_mr (r_nle 5 16 rfl) r_e_nn)
          rw [show 32 * u64 * (m0 + M_lam0) + (32 + 4 * Rg.M_ρ) * eta64 +
              16 * u64 * ((K : Rat) * (m0 + M_lam0)) + 16 * eta64 =
              (32 * u64 * (m0 + M_lam0) + (32 + 4 * Rg.M_ρ) * eta64) +
              (16 * u64 * ((K : Rat) * (m0 + M_lam0)) + 16 * eta64) by ac_rfl]
          exact r_tr hsum (r_le_add_l (r_an (r_mn (r_mn (r_nle 0 32 rfl) r_u_nn)
            (r_an hm0NN hMl0NN))
            (r_mn (r_an (r_nle 0 32 rfl) (r_mn (r_nle 0 4 rfl) Rg.hMρ)) r_e_nn)))
        exact r_add_le hHF_le_err (r_tr (r_sub_le_add_comm hl0Hi) (r_ml h1 r_nn))
      · exact pu_combine_slack_both Rg hnPos hnMax hpMax hKp hMl0NN hfitExNN hfitLo hpenExNN hpenLo
          hpenHi hl0Hi hHF1 hHF_ub hHF_err hPenUb852 (hpenNZ hp0) (hBwNZ hp0).2
    have hblBase : bwenHi + l0Hi ≤ base + (halfFitErr + penSumErr) := r_le_add_comm_of_sub (by
      rwa [show bwenHi - (1 / 2) * fitEx - penEx + (l0Hi - l0Ex) = bwenHi + l0Hi - base by
        dsimp only [base]; simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl] at hBwPlusL0_err)
    have hBL_le_Mtot : bwenHi + l0Hi ≤ M_tot := by
      have h1 := r_ml (r_tr hfitLo hFitLeMFit) (r_qnn 1 2 rfl)
      have h2 : penEx + l0Ex ≤ (K : Rat) * m1 := by
        rw [hm1Eq, Rat.mul_add]; exact r_add_le hpenExUb hl0ExUb
      have h3 := r_tr hblBase (r_ar (by
        dsimp only [base]; rw [Rat.add_assoc]; exact r_add_le h1 h2))
      rwa [show (1 / 2) * M_fit + (K : Rat) * m1 + (halfFitErr + penSumErr) = M_tot by
        dsimp only [M_tot]; ac_rfl] at h3
    by_cases hl0 : l0Hi = 0
    · rw [hPZ hl0]
      have hb : bwenHi ≤ base + (halfFitErr + penSumErr) := by rwa [hl0, Rat.add_zero] at hblBase
      rw [show base + (halfFitErr + penSumErr + 4 * u64 * M_tot + 4 * eta64) =
        (base + (halfFitErr + penSumErr)) + (4 * u64 * M_tot + 4 * eta64) by ac_rfl]
      exact r_tr hb (r_le_add_r (r_an (r_mn r_4u_nn hMtotNN) (r_mn (r_nle 0 4 rfl) r_e_nn)))
    · have h2 := (hPNZ hl0).2; rw [r_abs_nn (r_an hBwNN hL0HiNN)] at h2
      have htot := r_tr h2 (r_ar (r_add_le hblBase (r_ml hBL_le_Mtot r_4u_nn)))
      rwa [show base + (halfFitErr + penSumErr) + 4 * u64 * M_tot + 4 * eta64 =
        base + (halfFitErr + penSumErr + 4 * u64 * M_tot + 4 * eta64) by ac_rfl] at htot
  exact ⟨hPGe, hP890, hErrK, pu_final_card_bound Rg hnMax hpMax hKp hMl0NN hfitExNN hfitExUb
    hpenExNN hpenExUb hl0ExNN hl0ExUb hfitLo hfitHi hHF1 hHF2
    hpenLo hpenHi hl0Lo hl0Hi hBwNZ hBwZ hPNZ hPZ⟩

#assert_std3 pu_col_step_math
#assert_std3 pu_pen_coord_math
#assert_std3 pu_pen_acc_math
#assert_std3 pu_fit_step_math
#assert_std3 pu_final_combine_math

end
end LeanQbe.T.Examples.NumOpt.Proofs.L0Card.LeafPrimalKMath
