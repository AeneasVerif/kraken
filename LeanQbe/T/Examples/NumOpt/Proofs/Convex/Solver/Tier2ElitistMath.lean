/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Convex.Solver.Tier2RateHelpers
import LeanQbe.T.FlatLemmas
import Init.Data.Rat.Lemmas

/-!
# `NumOpt.Proofs.Solver.Tier2ElitistMath`: Pure IEEE-754 Discharge Kit for Elitist / BWEN Blocks

Pure zero-FrameCalc math lemmas (`<= std3`) discharged outside `sym =>` by `Tier2ElitistRate`:
1. `sgDriftBound R sz k` & Loop-1 `s_g = ∑ |β_j|` accuracy (`elitist_loop1_step_pure`).
2. `elitist_s_other_pure` & `elitist_sg_update_pure` for `s_other = max(0, s_g - |old_b|)` and
   `s_g' = s_other + |new_b|`.
3. `elitist_coord_step_pure`: discharges `a_j`, `c_j`, `add_l1`, `lam_pos + add_l1`,
   `lam_neg + add_l1`, `ProxInputsOptGood`, `vsolvScalarProxStep` accuracy `≤ R.ε_elit ≤ R.ε_blk`,
   exact sublevel headroom preservation, quadratic descent, subgradient inequality, and
   `diff`/`axpy` drift propagation!
4. `elitist_loop2_finish_pure`: closes the completed Loop-2 invariant into `Tier2GroupStepOk`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2ElitistMath

open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Proofs.SolverSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.SolverHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2FpKit
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2PreNormRate
open LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2RateHelpers
open Float.Model

/-! ## 0. Private Pure-Kernel `Rat` / `Nat` Micro-Kit -/

private local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
private local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩
private local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
private local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩

private theorem r_tr {a b c : Rat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := Rat.le_trans h1 h2
private theorem r_lt_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h1 (r_tr h2 h)
private theorem r_le_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Rat.not_le.mp fun h => Rat.not_le.mpr h2 (r_tr h h1)
private theorem r_le_of_not_lt {a b : Rat} (h : ¬(b < a)) : a ≤ b := Rat.not_lt.mp h
private theorem r_not_le_of_lt {a b : Rat} (h : a < b) : ¬(b ≤ a) := Rat.not_le.mpr h
private theorem r_mn {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := Rat.mul_nonneg ha hb
private theorem r_an {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := Rat.add_nonneg ha hb
private theorem r_nn {n : Nat} : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
private theorem r_ml {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b :=
  Rat.mul_le_mul_of_nonneg_left h hc
private theorem r_mr {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c :=
  Rat.mul_le_mul_of_nonneg_right h hc
private theorem r_al {a b c : Rat} (h : a ≤ b) : c + a ≤ c + b := Rat.add_le_add_left.mpr h
private theorem r_ar {a b c : Rat} (h : a ≤ b) : a + c ≤ b + c := Rat.add_le_add_right.mpr h
private theorem r_add_le {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  r_tr (r_ar h1) (r_al h2)
private theorem r_sub_le {a b c d : Rat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]; exact r_add_le h1 (Rat.neg_le_neg h2)
private theorem r_le_add_r {a b : Rat} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := r_al (c := a) hb; rwa [Rat.add_zero] at h
private theorem r_le_add_l {a b : Rat} (ha : 0 ≤ a) : b ≤ a + b := by
  have h := r_ar (c := b) ha; rwa [Rat.zero_add] at h
private theorem r_sub_nn {a b : Rat} (h : b ≤ a) : 0 ≤ a - b := by
  have h1 := r_sub_le h (Rat.le_refl (a := b)); rwa [Rat.sub_self] at h1
private theorem r_le_of_sub_nn {a b : Rat} (h : 0 ≤ a - b) : b ≤ a := by
  have h1 := r_ar (c := b) h; rwa [Rat.zero_add, Rat.sub_add_cancel] at h1
private theorem r_neg_nn {a : Rat} (h : a ≤ 0) : 0 ≤ -a := by
  have h1 := Rat.neg_le_neg h; rwa [Rat.neg_zero] at h1
private theorem r_neg_le_zero {a : Rat} (h : 0 ≤ a) : -a ≤ 0 := by
  have h1 := Rat.neg_le_neg h; rwa [Rat.neg_zero] at h1
private theorem r_neg_sub (a b : Rat) : -(a - b) = b - a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg]
private theorem r_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
private theorem r_zero_sub (a : Rat) : 0 - a = -a := by
  rw [Rat.sub_eq_add_neg, Rat.zero_add]
private theorem r_sub_add (a b c : Rat) : (a - b) + (b - c) = a - c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
    show a + -b + (b + -c) = a + (-b + b) + -c by ac_rfl, Rat.neg_add_cancel, Rat.add_zero]
private theorem r_add_sub_cancel (a b : Rat) : a + b - b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
private theorem r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
private theorem r_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]
private theorem r_add_div (a b c : Rat) : (a + b) / c = a / c + b / c := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.add_mul]
private theorem r_div_mul_cancel {d : Rat} (hd : d ≠ 0) (x : Rat) : x / d * d = x := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel d hd, Rat.mul_one]
private theorem r_div_eq_of_mul {a b c : Rat} (hb : b ≠ 0) (h : a * b = c) : a = c / b :=
  (Rat.mul_div_cancel (a := a) hb).symm.trans (congrArg (· / b) h)
private theorem r_mul_one_div (a b : Rat) : a * (1 / b) = a / b := by
  rw [Rat.div_def, Rat.div_def, Rat.one_mul]
private theorem r_ofNat_add {a b c : Nat} (h : a + b = c) : (a : Rat) + (b : Rat) = (c : Rat) := by
  rw [← Rat.natCast_add, h]
private theorem r_natCast_succ (n : Nat) : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 :=
  Rat.natCast_add n 1
private theorem r_four_eq : (4 : Rat) = 2 * 2 := Rat.natCast_mul 2 2
private theorem r_le_of_abs_le {a b d : Rat} (h : (a - b).abs ≤ d) : a ≤ b + d := by
  have h1 := r_ar (c := b) (rat_abs_le_iff.mp h).2
  rwa [Rat.sub_add_cancel, Rat.add_comm] at h1
private theorem r_ge_of_abs_le {a b d : Rat} (h : (a - b).abs ≤ d) : b - d ≤ a := by
  have h1 := r_ar (c := b) (rat_abs_le_iff.mp h).1
  rwa [Rat.sub_add_cancel, Rat.add_comm (-d) b, ← Rat.sub_eq_add_neg] at h1
private theorem r_abs_tri {a b c : Rat} : (a - c).abs ≤ (a - b).abs + (b - c).abs := by
  have h := rat_abs_add_le (a - b) (b - c); rwa [r_sub_add] at h
private theorem r_abs_le_of_diff {a b : Rat} : a.abs ≤ (a - b).abs + b.abs := by
  have h := rat_abs_add_le (a - b) b; rwa [Rat.sub_add_cancel] at h
private theorem r_tri_add_r (y a b aEx : Rat) : (y - (a + b)) + (a - aEx) = y - (aEx + b) := by
  simp only [Rat.sub_eq_add_neg, Rat.neg_add]
  rw [show y + (-a + -b) + (a + -aEx) = y + (-aEx + -b) + (-a + a) by ac_rfl,
    Rat.neg_add_cancel, Rat.add_zero]
private theorem r_tri_sub_r (y a b aEx : Rat) : (y - (a - b)) + (a - aEx) = y - (aEx - b) := by
  simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
  rw [show y + (-a + b) + (a + -aEx) = y + (-aEx + b) + (-a + a) by ac_rfl,
    Rat.neg_add_cancel, Rat.add_zero]
private theorem r_add_sub_add (a aEx b bEx : Rat) :
    (a - aEx) + (b - bEx) = (a + b) - (aEx + bEx) := by
  simp only [Rat.sub_eq_add_neg, Rat.neg_add]; ac_rfl
private theorem r_u64_le_one : u64 ≤ 1 := by
  unfold u64; rw [← pow2Z_zero]; exact pow2Z_le_of_le (by decide)
private theorem r_one_sub_u64_nn : 0 ≤ 1 - u64 := r_sub_nn r_u64_le_one
private theorem r_one_add_u64_le_two : 1 + u64 ≤ 2 := by
  have h : (1 : Rat) + u64 ≤ 1 + 1 := r_al r_u64_le_one
  rwa [show (1 : Rat) + 1 = 2 from r_ofNat_add (a := 1) (b := 1) (c := 2) rfl] at h
private theorem r_nn_of_relErr_u64 {y S : Rat} (hS : 0 ≤ S)
    (hrel : (y - S).abs ≤ u64 * S) : 0 ≤ y := by
  have h1 := r_ge_of_abs_le hrel
  have h2 : u64 * S ≤ S := by have := r_mr r_u64_le_one hS; rwa [Rat.one_mul] at this
  exact r_tr (r_sub_nn h2) h1
private theorem r_lo_of_relErr_u64 {y S L : Rat} (hL : L ≤ S)
    (hrel : (y - S).abs ≤ u64 * S) : (1 - u64) * L ≤ y := by
  have h1 := r_ge_of_abs_le hrel
  have h2 : (1 - u64) * S = S - u64 * S := by rw [r_sub_mul, Rat.one_mul]
  exact r_tr (r_ml hL r_one_sub_u64_nn) (h2 ▸ h1)
private theorem r_half_le_one_sub_u64_sq : (1 / 2 : Rat) ≤ (1 - u64) * (1 - u64) := by
  have hu14 : u64 ≤ 1 / 4 := by
    unfold u64; have h := pow2Z_le_of_le (show (-53 : Int) ≤ -2 by decide)
    have hq : pow2Z (-2) = 1 / 4 := pow2Z_neg_nat_eq 2 (by decide)
    rwa [hq] at h
  have h2u : 2 * u64 ≤ 1 / 2 := by
    have h := r_ml hu14 (by decide : (0 : Rat) ≤ 2)
    have heq : (2 : Rat) * (1 / 4) = 1 / 2 :=
      r_div_eq_of_mul (by decide : (2 : Rat) ≠ 0) (by
        rw [show (2 : Rat) * (1 / 4) * 2 = 1 / 4 * (2 * 2) by ac_rfl,
          show (2 : Rat) * 2 = 4 from (Rat.natCast_mul 2 2).symm,
          r_div_mul_cancel (by decide : (4 : Rat) ≠ 0)])
    rwa [heq] at h
  have hexp : (1 - u64) * (1 - u64) = (1 - 2 * u64) + u64 * u64 := by
    rw [r_sub_mul, r_mul_sub, r_mul_sub, Rat.one_mul, Rat.mul_one]
    have h2 : (2 : Rat) = 1 + 1 := (r_ofNat_add (a := 1) (b := 1) (c := 2) rfl).symm
    rw [h2, Rat.add_mul, Rat.one_mul]
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]; ac_rfl
  have hhalf : (1 / 2 : Rat) = 1 - 1 / 2 := by
    have hsum : (1 / 2 : Rat) + 1 / 2 = 1 := by
      rw [← r_add_div, show (1 : Rat) + 1 = 2 from r_ofNat_add (a := 1) (b := 1) (c := 2) rfl,
        Rat.div_def, Rat.mul_inv_cancel 2 (by decide : (2 : Rat) ≠ 0)]
    exact (r_add_sub_cancel (1 / 2) (1 / 2)).symm.trans (congrArg (· - 1 / 2) hsum)
  rw [hexp, hhalf]
  exact r_tr (r_sub_le Rat.le_refl h2u)
    (r_le_add_r (r_mn (Rat.le_of_lt u64_pos) (Rat.le_of_lt u64_pos)))
private theorem nat_sub_eq_succ_sub_succ {a b : Nat} (h : b < a) :
    a - b = (a - (b + 1)) + 1 := by
  rw [Nat.sub_add_eq, Nat.sub_add_cancel (Nat.sub_pos_of_lt h)]

/-! ## 1. `s_g` Drift Bounds & Loop-1 L1 Sum Discharge -/

/-- Linear drift envelope for `s_g` across `k` coordinate updates in a block of size `sz`. -/
@[expose] public def sgDriftBound {P : UnifiedProb} (R : Tier2BlockRegime P)
    (sz k : Nat) : Rat :=
  (2 * (sz : Rat) * (sz : Rat) + 12 * (sz : Rat) * (k : Rat)) * u64 * R.M_β +
  (2 * (sz : Rat) + 4 * (k : Rat)) * eta64

public theorem sgDriftBound_nonneg {P : UnifiedProb} (R : Tier2BlockRegime P) (sz k : Nat) :
    0 ≤ sgDriftBound R sz k := by
  unfold sgDriftBound
  exact r_an
    (r_mn (r_mn
      (r_an (r_mn (r_mn (by decide) r_nn) r_nn) (r_mn (r_mn (by decide) r_nn) r_nn))
      (Rat.le_of_lt u64_pos)) R.hMβ)
    (r_mn (r_an (r_mn (by decide) r_nn) (r_mn (by decide) r_nn)) (Rat.le_of_lt eta64_pos))

public theorem sgDriftBound_mono {P : UnifiedProb} (R : Tier2BlockRegime P)
    {sz k1 k2 : Nat} (hk : k1 ≤ k2) :
    sgDriftBound R sz k1 ≤ sgDriftBound R sz k2 := by
  unfold sgDriftBound
  have hkR : (k1 : Rat) ≤ (k2 : Rat) := Rat.natCast_le_natCast.mpr hk
  have h1 := r_ml hkR (r_mn (by decide : (0 : Rat) ≤ 12) (r_nn (n := sz)))
  exact r_add_le
    (r_mr (r_mr (r_al h1) (Rat.le_of_lt u64_pos)) R.hMβ)
    (r_mr (r_al (r_ml hkR (by decide : (0 : Rat) ≤ 4))) (Rat.le_of_lt eta64_pos))

public theorem sgDriftBound_le_δ_sg {P : UnifiedProb} (R : Tier2BlockRegime P)
    {sz k : Nat} (hsz : sz ≤ P.p) (hk : k ≤ sz) :
    sgDriftBound R sz k ≤ R.δ_sg := by
  unfold sgDriftBound Tier2BlockRegime.δ_sg
  have hszP : (sz : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr hsz
  have hkP : (k : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr (Nat.le_trans hk hsz)
  have h1 := rat_mul_le_mul_nn r_nn r_nn hszP hszP
  have h2 := rat_mul_le_mul_nn r_nn r_nn hszP hkP
  have hppNN := r_mn (r_nn (n := P.p)) (r_nn (n := P.p))
  have hc1 : 2 * (sz : Rat) * (sz : Rat) + 12 * (sz : Rat) * (k : Rat) ≤
      16 * (P.p : Rat) * (P.p : Rat) := by
    have ha := r_ml h1 (by decide : (0 : Rat) ≤ 2)
    have hb := r_ml h2 (by decide : (0 : Rat) ≤ 12)
    have hsum := r_add_le ha hb
    rw [← Rat.mul_assoc, ← Rat.mul_assoc, ← Rat.add_mul,
      show (2 : Rat) + 12 = 14 from r_ofNat_add (a := 2) (b := 12) (c := 14) rfl] at hsum
    have h1416 : 14 * ((P.p : Rat) * (P.p : Rat)) ≤ 16 * (P.p : Rat) * (P.p : Rat) := by
      rw [Rat.mul_assoc 16]; exact r_mr (by decide : (14 : Rat) ≤ 16) hppNN
    exact r_tr hsum h1416
  have hc2 : 2 * (sz : Rat) + 4 * (k : Rat) ≤ 8 * (P.p : Rat) := by
    have hsum := r_add_le (r_ml hszP (by decide : (0 : Rat) ≤ 2))
      (r_ml hkP (by decide : (0 : Rat) ≤ 4))
    rw [← Rat.add_mul,
      show (2 : Rat) + 4 = 6 from r_ofNat_add (a := 2) (b := 4) (c := 6) rfl] at hsum
    exact r_tr hsum (r_mr (by decide : (6 : Rat) ≤ 8) r_nn)
  have h3 := r_mr (r_mr hc1 (Rat.le_of_lt u64_pos)) R.hMβ
  have h4 := r_mr hc2 (Rat.le_of_lt eta64_pos)
  exact r_add_le h3 h4

private theorem sgDriftBound_succ_eq {P : UnifiedProb} (R : Tier2BlockRegime P) (sz k : Nat) :
    sgDriftBound R sz (k + 1) =
      sgDriftBound R sz k + 12 * (sz : Rat) * u64 * R.M_β + 4 * eta64 := by
  unfold sgDriftBound
  rw [r_natCast_succ, Rat.mul_add (12 * (sz : Rat)), Rat.mul_one, ← Rat.add_assoc,
    Rat.add_mul _ (12 * (sz : Rat)) u64, Rat.add_mul _ _ R.M_β,
    Rat.mul_add 4, Rat.mul_one, ← Rat.add_assoc, Rat.add_mul _ 4 eta64]
  ac_rfl

/-- One step of Elitist Loop 1 (`s_g = s_g + iv_abs(beta[j])`). -/
public theorem elitist_loop1_step_pure {P : UnifiedProb} (R : Tier2BlockRegime P)
    {g0 j k : Nat} {β : RVec P.p} {sG bJ : BitVec 64}
    (hk : k < P.p) (hj : j < P.p) (hgk : g0 + k = j)
    (hβBd : ∀ c : Fin P.p, (β c).abs ≤ R.M_β)
    (hsGF : f64IsFinite sG = true) (_hsGNN : 0 ≤ f64ValRat sG)
    (hsGErr : (f64ValRat sG - rangeSum g0 j (fun c => (β c).abs)).abs ≤
      (ratPow (1 + u64) k - 1) * ((k : Rat) * R.M_β))
    (hbJF : f64IsFinite bJ = true) (hbJV : f64ValRat bJ = β ⟨j, hj⟩) :
    let abJ := bJ &&& 0x7FFFFFFFFFFFFFFF#64
    let sG' := f64Add sG abJ
    (UnpackedFloat.add .binary64 (unpackFloat .d sG) (unpackFloat .d abJ)).isNaN = false ∧
    f64IsFinite sG' = true ∧ 0 ≤ f64ValRat sG' ∧
    (f64ValRat sG' - rangeSum g0 (j + 1) (fun c => (β c).abs)).abs ≤
      (ratPow (1 + u64) (k + 1) - 1) * (((k + 1 : Nat) : Rat) * R.M_β) := by
  intro abJ sG'
  have ⟨_, _, hMβb, _, _, _, _, _, _, _⟩ := R.hNoOverflow
  have hp20 := dim_le_pow2Z20_z P.hp.2
  have habF : f64IsFinite abJ = true := f64IsFinite_abs_word hbJF
  have habV : f64ValRat abJ = (β ⟨j, hj⟩).abs := by rw [f64ValRat_abs_word, hbJV]
  have habNN : 0 ≤ f64ValRat abJ := by rw [habV]; exact rat_abs_nonneg _
  have habBd : f64ValRat abJ ≤ R.M_β := by rw [habV]; exact hβBd ⟨j, hj⟩
  have hsumRange : rangeSum g0 j (fun c => (β c).abs) ≤ (k : Rat) * R.M_β := by
    have h1 : rangeSum g0 j (fun c => (β c).abs) ≤
        rangeSum g0 j (fun _ => R.M_β) :=
      rangeSum_le fun c _ _ => hβBd c
    have h2 : rangeSum g0 j (fun _ : Fin P.p => R.M_β) = (k : Rat) * R.M_β := by
      unfold rangeSum
      have hcnt : finSum (fun c : Fin P.p => if g0 ≤ c.val ∧ c.val < j then (1 : Rat) else 0) =
          (k : Rat) := by
        have aux : ∀ d : Nat, g0 + d ≤ P.p →
            finSum (fun c : Fin P.p => if g0 ≤ c.val ∧ c.val < g0 + d then (1 : Rat) else 0) =
              (d : Rat) := by
          intro d; induction d with
          | zero =>
            intro _
            rw [finSum_congr (g := fun _ => (0 : Rat)) (fun c => by
              rw [Nat.add_zero]; exact ite_eq_right fun h => Nat.not_le.mpr h.2 h.1), finSum_zero]
            rfl
          | succ d ih =>
            intro hd
            have hltP : g0 + d < P.p := Nat.lt_of_lt_of_le (Nat.lt_succ_self (g0 + d)) hd
            have hc : finSum (fun c : Fin P.p =>
                if g0 ≤ c.val ∧ c.val < g0 + (d + 1) then (1 : Rat) else 0) =
              finSum (fun c : Fin P.p =>
                (if g0 ≤ c.val ∧ c.val < g0 + d then (1 : Rat) else 0) +
                (if c = ⟨g0 + d, hltP⟩ then (1 : Rat) else 0)) :=
              finSum_congr fun c => by
                by_cases he : c = ⟨g0 + d, hltP⟩
                · subst he
                  have ha : g0 ≤ g0 + d ∧ g0 + d < g0 + (d + 1) :=
                    ⟨Nat.le_add_right g0 d, Nat.lt_succ_self (g0 + d)⟩
                  have hna : ¬(g0 ≤ g0 + d ∧ g0 + d < g0 + d) := fun h => Nat.lt_irrefl _ h.2
                  rw [ite_eq_left ha, ite_eq_right hna, ite_eq_left rfl]
                  exact (Rat.zero_add 1).symm
                · have hne : c.val ≠ g0 + d := fun h => he (Fin.ext h)
                  by_cases hr : g0 ≤ c.val ∧ c.val < g0 + d
                  · have hr' : g0 ≤ c.val ∧ c.val < g0 + (d + 1) := ⟨hr.1, Nat.lt_succ_of_lt hr.2⟩
                    simp only [hr, hr', he, ↓reduceIte]; exact (Rat.add_zero 1).symm
                  · have hr' : ¬(g0 ≤ c.val ∧ c.val < g0 + (d + 1)) := fun ⟨h1, h2⟩ =>
                      hr ⟨h1, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h2) hne⟩
                    simp only [hr, hr', he, ↓reduceIte]; exact (Rat.add_zero 0).symm
            rw [hc, finSum_add, finSum_ite_eq, ih (Nat.le_trans (Nat.le_succ (g0 + d)) hd),
              r_natCast_succ]
        rw [← hgk]; exact aux k (Nat.le_of_lt (hgk.symm ▸ hj))
      have hmul : finSum (fun c : Fin P.p => if g0 ≤ c.val ∧ c.val < j then R.M_β else 0) =
          R.M_β * finSum (fun c : Fin P.p => if g0 ≤ c.val ∧ c.val < j then (1 : Rat) else 0) := by
        have h := finSum_mul_left R.M_β
          (fun c : Fin P.p => if g0 ≤ c.val ∧ c.val < j then (1 : Rat) else 0)
        rw [← h]
        exact finSum_congr fun c => by
          split
          · exact (Rat.mul_one _).symm
          · exact (Rat.mul_zero _).symm
      rw [hmul, hcnt, Rat.mul_comm]
    exact r_tr h1 (h2 ▸ Rat.le_refl)
  have hk21 : k ≤ 2 ^ 21 :=
    Nat.le_trans (Nat.le_of_lt hk) (Nat.le_trans P.hp.2 (by decide : bwenMaxDim ≤ 2 ^ 21))
  have hpow2 : ratPow (1 + u64) k ≤ 2 := ratPow_one_add_u64_le_two hk21
  have hpow1 : 1 ≤ ratPow (1 + u64) k := by
    have := ratPow_mono_of_ge_one (r_le_add_r (Rat.le_of_lt u64_pos)) (Nat.zero_le k)
    rwa [ratPow_zero] at this
  have hsGLe : f64ValRat sG ≤ ratPow (1 + u64) k * ((k : Rat) * R.M_β) := by
    have h1 := r_tr (r_le_of_abs_le hsGErr) (r_ar hsumRange)
    have h2 : (k : Rat) * R.M_β + (ratPow (1 + u64) k - 1) * ((k : Rat) * R.M_β) =
        ratPow (1 + u64) k * ((k : Rat) * R.M_β) := by
      rw [r_sub_mul, Rat.one_mul, Rat.add_comm, Rat.sub_add_cancel]
    exact h2 ▸ h1
  have hsumNN : 0 ≤ f64ValRat sG + f64ValRat abJ := r_an _hsGNN habNN
  have ⟨haddNN, haddNO⟩ := fadd_nearestOrOverflow hsGF habF
  have hsG'F : f64IsFinite sG' = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt haddNO ?_
    rw [rat_abs_of_nn hsumNN]
    have hk20 : (k : Rat) ≤ pow2Z 20 :=
      r_tr (Rat.natCast_le_natCast.mpr (Nat.le_of_lt hk)) hp20
    have h1 := pow2Z_mul_le_z r_nn R.hMβ hk20 hMβb (c := 120) (by decide)
    have h2 := r_mr hpow2 (r_mn (r_nn (n := k)) R.hMβ)
    have h3 := pow2Z_two_mul_le_z h1 (c := 121) (by decide)
    have h4 := pow2Z_sum_le_z (r_tr hsGLe (r_tr h2 h3)) (r_tr habBd hMβb)
      (k := 121) (c := 122) (by decide) (by decide) (by decide)
    exact pow2Z_le_lt_maxFinP_z h4 (by decide)
  have hrel := fadd_exact_subnormal_relErr hsGF habF hsG'F
  rw [rat_abs_of_nn hsumNN] at hrel
  have hsG'NN : 0 ≤ f64ValRat sG' := r_nn_of_relErr_u64 hsumNN hrel
  have hstepSum : rangeSum g0 (j + 1) (fun c => (β c).abs) =
      rangeSum g0 j (fun c => (β c).abs) + f64ValRat abJ := by
    rw [habV]; unfold rangeSum
    have hc : finSum (fun c : Fin P.p => if g0 ≤ c.val ∧ c.val < j + 1 then (β c).abs else 0) =
        finSum (fun c : Fin P.p =>
          (if g0 ≤ c.val ∧ c.val < j then (β c).abs else 0) +
          (if c = ⟨j, hj⟩ then (β ⟨j, hj⟩).abs else 0)) :=
      finSum_congr fun c => by
        by_cases he : c = ⟨j, hj⟩
        · subst he
          have ha : g0 ≤ j ∧ j < j + 1 := ⟨hgk ▸ Nat.le_add_right g0 k, Nat.lt_succ_self j⟩
          have hna : ¬(g0 ≤ j ∧ j < j) := fun h => Nat.lt_irrefl _ h.2
          rw [ite_eq_left ha, ite_eq_right hna, ite_eq_left rfl]; exact (Rat.zero_add _).symm
        · have hne : c.val ≠ j := fun h => he (Fin.ext h)
          by_cases hr : g0 ≤ c.val ∧ c.val < j
          · have hr' : g0 ≤ c.val ∧ c.val < j + 1 := ⟨hr.1, Nat.lt_succ_of_lt hr.2⟩
            simp only [hr, hr', he, ↓reduceIte]; exact (Rat.add_zero _).symm
          · have hr' : ¬(g0 ≤ c.val ∧ c.val < j + 1) := fun ⟨h1, h2⟩ =>
              hr ⟨h1, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h2) hne⟩
            simp only [hr, hr', he, ↓reduceIte]; exact (Rat.add_zero _).symm
    rw [hc, finSum_add, finSum_ite_eq]
  refine ⟨haddNN, hsG'F, hsG'NN, ?_⟩
  rw [hstepSum]
  have htri := rat_abs_add_le (f64ValRat sG' - (f64ValRat sG + f64ValRat abJ))
    (f64ValRat sG - rangeSum g0 j (fun c => (β c).abs))
  rw [r_tri_add_r] at htri
  have hsumBound : f64ValRat sG + f64ValRat abJ ≤
      ratPow (1 + u64) k * (((k + 1 : Nat) : Rat) * R.M_β) := by
    rw [r_natCast_succ, Rat.add_mul, Rat.one_mul, Rat.mul_add]
    have h1 := r_mr hpow1 R.hMβ
    rw [Rat.one_mul] at h1
    exact r_add_le hsGLe (r_tr habBd h1)
  have huBound := r_ml hsumBound (Rat.le_of_lt u64_pos)
  have hprev : (ratPow (1 + u64) k - 1) * ((k : Rat) * R.M_β) ≤
      (ratPow (1 + u64) k - 1) * (((k + 1 : Nat) : Rat) * R.M_β) := by
    rw [r_natCast_succ]
    exact r_ml (r_mr (r_le_add_r (by decide : (0 : Rat) ≤ 1)) R.hMβ) (r_sub_nn hpow1)
  rw [ratPow_succ]
  have heq : ((1 + u64) * ratPow (1 + u64) k - 1) * (((k + 1 : Nat) : Rat) * R.M_β) =
      u64 * (ratPow (1 + u64) k * (((k + 1 : Nat) : Rat) * R.M_β)) +
      (ratPow (1 + u64) k - 1) * (((k + 1 : Nat) : Rat) * R.M_β) := by
    rw [Rat.add_mul, Rat.one_mul,
      show ratPow (1 + u64) k + u64 * ratPow (1 + u64) k - 1 =
        u64 * ratPow (1 + u64) k + (ratPow (1 + u64) k - 1) by
        simp only [Rat.sub_eq_add_neg]; ac_rfl,
      Rat.add_mul, Rat.mul_assoc]
  rw [heq]
  exact r_tr htri (r_add_le (r_tr hrel huBound) (r_tr hsGErr hprev))

public theorem elitist_loop1_to_sgDrift {P : UnifiedProb} (R : Tier2BlockRegime P)
    {sz : Nat} (hsz : sz ≤ P.p) :
    (ratPow (1 + u64) sz - 1) * ((sz : Rat) * R.M_β) ≤ sgDriftBound R sz 0 := by
  have hsz21 : sz ≤ 2 ^ 21 :=
    Nat.le_trans hsz (Nat.le_trans P.hp.2 (by decide : bwenMaxDim ≤ 2 ^ 21))
  have hgam := ratPow_one_add_u64_sub_one_le hsz21
  have hm := r_mr hgam (r_mn (r_nn (n := sz)) R.hMβ)
  unfold sgDriftBound
  have h2 : 0 ≤ (2 * (sz : Rat) + 4 * ((0 : Nat) : Rat)) * eta64 :=
    r_mn (r_an (r_mn (by decide) r_nn) (r_mn (by decide) r_nn)) (Rat.le_of_lt eta64_pos)
  have heq : 2 * (sz : Rat) * u64 * ((sz : Rat) * R.M_β) =
      (2 * (sz : Rat) * (sz : Rat) + 12 * (sz : Rat) * ((0 : Nat) : Rat)) * u64 * R.M_β := by
    change 2 * (sz : Rat) * u64 * ((sz : Rat) * R.M_β) =
      (2 * (sz : Rat) * (sz : Rat) + 12 * (sz : Rat) * 0) * u64 * R.M_β
    rw [Rat.mul_zero, Rat.add_zero]; ac_rfl
  exact r_tr (heq ▸ hm) (r_le_add_r h2)

/-! ## 2. Per-Coordinate `s_other`, `a_j`, `c_j`, `lam`, Prox, Descent & `s_g` Update -/

private theorem blockL1_eq_other_add (P : UnifiedProb) (gF : Fin P.effNg) (β : RVec P.p)
    {jF : Fin P.p} (hj0 : P.g0 gF ≤ jF.val) (hj1 : jF.val < P.g1 gF) :
    P.blockL1 gF β = P.elitistOtherL1 gF β jF + (β jF).abs := by
  unfold UnifiedProb.blockL1 UnifiedProb.elitistOtherL1 rangeSum
  have hc : finSum (fun c : Fin P.p => if P.g0 gF ≤ c.val ∧ c.val < P.g1 gF then (β c).abs else 0) =
      finSum (fun c : Fin P.p =>
        (if P.g0 gF ≤ c.val ∧ c.val < P.g1 gF then (if c = jF then 0 else (β c).abs) else 0) +
        (if c = jF then (β jF).abs else 0)) :=
    finSum_congr fun c => by
      by_cases he : c = jF
      · subst he; simp only [hj0, hj1, and_self, ↓reduceIte]; exact (Rat.zero_add _).symm
      · simp only [he, ↓reduceIte]; exact (Rat.add_zero _).symm
  rw [hc, finSum_add, finSum_ite_eq]

private theorem u64_mul_δ_sg_le {P : UnifiedProb} (R : Tier2BlockRegime P)
    {sz : Nat} (hszPos : 1 ≤ sz) :
    u64 * R.δ_sg ≤ (sz : Rat) * u64 * R.M_β + eta64 := by
  unfold Tier2BlockRegime.δ_sg
  have hp20 := dim_le_pow2Z20_z P.hp.2
  have h16 : (16 : Rat) = pow2Z 4 := (pow2Z_nat_eq 4).symm
  have h8 : (8 : Rat) = pow2Z 3 := (pow2Z_nat_eq 3).symm
  have hp2 := pow2Z_mul_le_z r_nn r_nn hp20 hp20 (c := 40) (by decide)
  have h16p2u : 16 * (P.p : Rat) * (P.p : Rat) * u64 ≤ 1 := by
    have ha : 16 * (P.p : Rat) * (P.p : Rat) ≤ pow2Z 44 := by
      have h := pow2Z_mul_le_z (by decide : (0 : Rat) ≤ 16) (r_mn r_nn r_nn)
        (by rw [h16]; exact Rat.le_refl) hp2 (c := 44) (by decide)
      rwa [← Rat.mul_assoc] at h
    have hb := pow2Z_mul_le_z (r_mn (r_mn (by decide) r_nn) r_nn) (Rat.le_of_lt u64_pos)
      ha u64_le_pow2Z_z (c := -9) (by decide)
    exact r_tr hb (by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by decide))
  have h8pu : 8 * (P.p : Rat) * u64 ≤ 1 := by
    have ha := pow2Z_mul_le_z (by decide : (0 : Rat) ≤ 8) r_nn
      (by rw [h8]; exact Rat.le_refl) hp20 (c := 23) (by decide)
    have hb := pow2Z_mul_le_z (r_mn (by decide) r_nn) (Rat.le_of_lt u64_pos)
      ha u64_le_pow2Z_z (c := -30) (by decide)
    exact r_tr hb (by rw [← pow2Z_zero]; exact pow2Z_le_of_le (by decide))
  have hsz1 : (1 : Rat) ≤ (sz : Rat) := Rat.natCast_le_natCast.mpr hszPos
  have hm1 := r_mr (r_tr h16p2u hsz1) (r_mn (Rat.le_of_lt u64_pos) R.hMβ)
  have hm2 := r_mr h8pu (Rat.le_of_lt eta64_pos)
  rw [Rat.one_mul] at hm2
  rw [Rat.mul_add,
    show u64 * (16 * (P.p : Rat) * (P.p : Rat) * u64 * R.M_β) =
      16 * (P.p : Rat) * (P.p : Rat) * u64 * (u64 * R.M_β) by ac_rfl,
    show u64 * (8 * (P.p : Rat) * eta64) = 8 * (P.p : Rat) * u64 * eta64 by ac_rfl,
    show (sz : Rat) * u64 * R.M_β = (sz : Rat) * (u64 * R.M_β) by ac_rfl]
  exact r_add_le hm1 hm2

public theorem elitist_s_other_pure {P : UnifiedProb} (R : Tier2BlockRegime P) (gF : Fin P.effNg)
    {β : RVec P.p} {jF : Fin P.p} {k : Nat} {sG oldB : BitVec 64}
    (hj0 : P.g0 gF ≤ jF.val) (hj1 : jF.val < P.g1 gF) (hk : k < P.g1 gF - P.g0 gF)
    (hβBd : ∀ c : Fin P.p, (β c).abs ≤ R.M_β)
    (hsGF : f64IsFinite sG = true) (_hsGNN : 0 ≤ f64ValRat sG)
    (hsGErr : (f64ValRat sG - P.blockL1 gF β).abs ≤ sgDriftBound R (P.g1 gF - P.g0 gF) k)
    (holdF : f64IsFinite oldB = true) (holdV : f64ValRat oldB = β jF) :
    let abOld := oldB &&& 0x7FFFFFFFFFFFFFFF#64
    let raw := f64Sub sG abOld
    let sOther := if fcmpLeaf .lt .d raw 0#64 then 0#64 else raw
    let sz := P.g1 gF - P.g0 gF
    (UnpackedFloat.sub .binary64 (unpackFloat .d sG) (unpackFloat .d abOld)).isNaN = false ∧
    f64IsFinite raw = true ∧
    f64IsFinite sOther = true ∧ 0 ≤ f64ValRat sOther ∧
    (f64ValRat sOther - P.elitistOtherL1 gF β jF).abs ≤
      sgDriftBound R sz k + 2 * (sz : Rat) * u64 * R.M_β + eta64 ∧
    (f64ValRat sOther - P.elitistOtherL1 gF β jF).abs ≤ R.δ_sg := by
  intro abOld raw sOther sz
  have ⟨_, _, hMβb, _, _, _, _, _, _, _⟩ := R.hNoOverflow
  have hpow := tier2_pow2_bounds R
  have hp20 := dim_le_pow2Z20_z P.hp.2
  have hszLe : sz ≤ P.p := P.blockSize_le_p gF
  have hszPos : 1 ≤ sz := Nat.lt_of_le_of_lt (Nat.zero_le k) hk
  have habF : f64IsFinite abOld = true := f64IsFinite_abs_word holdF
  have habV : f64ValRat abOld = (β jF).abs := by rw [f64ValRat_abs_word, holdV]
  have hblkId : P.blockL1 gF β - (β jF).abs = P.elitistOtherL1 gF β jF := by
    rw [blockL1_eq_other_add P gF β hj0 hj1, r_add_sub_cancel]
  have hothNN : 0 ≤ P.elitistOtherL1 gF β jF :=
    rangeSum_nonneg fun c _ _ => by
      split
      · decide
      · exact rat_abs_nonneg _
  have hothLe : P.elitistOtherL1 gF β jF ≤ (sz : Rat) * R.M_β := by
    have h1 : P.elitistOtherL1 gF β jF ≤ P.blockL1 gF β := by
      rw [blockL1_eq_other_add P gF β hj0 hj1]; exact r_le_add_r (rat_abs_nonneg _)
    have h2 : P.blockL1 gF β ≤ (sz : Rat) * R.M_β := by
      have h3 : P.blockL1 gF β ≤ rangeSum (P.g0 gF) (P.g1 gF) (fun _ => R.M_β) :=
        rangeSum_le fun c _ _ => hβBd c
      rwa [P.rangeSum_const_eq_size gF] at h3
    exact r_tr h1 h2
  have hδsgLe : sgDriftBound R sz k ≤ R.δ_sg := sgDriftBound_le_δ_sg R hszLe (Nat.le_of_lt hk)
  have hdiffAbs : (f64ValRat sG - f64ValRat abOld).abs ≤ (sz : Rat) * R.M_β + R.δ_sg := by
    have heq : f64ValRat sG - f64ValRat abOld =
        (f64ValRat sG - P.blockL1 gF β) + P.elitistOtherL1 gF β jF := by
      rw [habV, ← hblkId]; simp only [Rat.sub_eq_add_neg]
      rw [show f64ValRat sG + -P.blockL1 gF β + (P.blockL1 gF β + -(β jF).abs) =
        f64ValRat sG + -(β jF).abs + (-P.blockL1 gF β + P.blockL1 gF β) by ac_rfl,
        Rat.neg_add_cancel, Rat.add_zero]
    rw [heq]
    have htri := rat_abs_add_le (f64ValRat sG - P.blockL1 gF β) (P.elitistOtherL1 gF β jF)
    rw [rat_abs_of_nn hothNN] at htri
    exact r_tr htri (by
      rw [Rat.add_comm ((sz : Rat) * R.M_β)]
      exact r_add_le (r_tr hsGErr hδsgLe) hothLe)
  have ⟨hsubNN, hsubNO⟩ := fsub_nearestOrOverflow hsGF habF
  have hrawF : f64IsFinite raw = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt hsubNO ?_
    have h1 := pow2Z_mul_le_z r_nn R.hMβ
      (r_tr (Rat.natCast_le_natCast.mpr hszLe) hp20) hMβb (c := 120) (by decide)
    have h2 := pow2Z_sum_le_z h1 hpow.2.2.2.2.2.2.2.2.2.2.2.1 (k := 120) (c := 121)
      (by decide) (by decide) (by decide)
    exact pow2Z_le_lt_maxFinP_z (r_tr hdiffAbs h2) (by decide)
  have hrel := fsub_exact_subnormal_relErr hsGF habF hrawF
  have huδ : u64 * R.δ_sg ≤ (sz : Rat) * u64 * R.M_β + eta64 := u64_mul_δ_sg_le R hszPos
  have hrawErr : (f64ValRat raw - P.elitistOtherL1 gF β jF).abs ≤
      sgDriftBound R sz k + 2 * (sz : Rat) * u64 * R.M_β + eta64 := by
    have htri := rat_abs_add_le (f64ValRat raw - (f64ValRat sG - f64ValRat abOld))
      (f64ValRat sG - P.blockL1 gF β)
    rw [show f64ValRat raw - (f64ValRat sG - f64ValRat abOld) + (f64ValRat sG - P.blockL1 gF β) =
        f64ValRat raw - P.elitistOtherL1 gF β jF by rw [r_tri_sub_r, habV, hblkId]] at htri
    have hm := r_ml hdiffAbs (Rat.le_of_lt u64_pos)
    rw [Rat.mul_add u64 ((sz : Rat) * R.M_β)] at hm
    have h2sz : (sz : Rat) * u64 * R.M_β + (sz : Rat) * u64 * R.M_β =
        2 * (sz : Rat) * u64 * R.M_β := by
      rw [show (2 : Rat) = 1 + 1 from (r_ofNat_add (a := 1) (b := 1) (c := 2) rfl).symm,
        Rat.add_mul, Rat.one_mul, Rat.add_mul, Rat.add_mul]
    have h1 := r_add_le (r_tr hrel (r_tr hm (r_al huδ))) hsGErr
    have heq : u64 * ((sz : Rat) * R.M_β) + ((sz : Rat) * u64 * R.M_β + eta64) +
        sgDriftBound R sz k = sgDriftBound R sz k + 2 * (sz : Rat) * u64 * R.M_β + eta64 := by
      rw [show u64 * ((sz : Rat) * R.M_β) = (sz : Rat) * u64 * R.M_β by ac_rfl, ← h2sz]
      ac_rfl
    exact r_tr htri (heq ▸ h1)
  have hsOF : f64IsFinite sOther = true := by
    dsimp only [sOther]; split
    · exact f64IsFinite_zero
    · exact hrawF
  have hsONN : 0 ≤ f64ValRat sOther := by
    dsimp only [sOther]
    by_cases hlt : fcmpLeaf .lt .d raw 0#64 = true
    · simp only [hlt, ↓reduceIte, f64ValRat_zero]; decide
    · simp only [hlt]
      by_cases hneg : f64ValRat raw < 0
      · exact absurd ((fcmpLeaf_lt_zero_iff hrawF).mpr hneg) hlt
      · exact r_le_of_not_lt hneg
  have hsOErr : (f64ValRat sOther - P.elitistOtherL1 gF β jF).abs ≤
      sgDriftBound R sz k + 2 * (sz : Rat) * u64 * R.M_β + eta64 := by
    dsimp only [sOther]
    by_cases hlt : fcmpLeaf .lt .d raw 0#64 = true
    · simp only [hlt, ↓reduceIte, f64ValRat_zero]
      have hrawNeg : f64ValRat raw < 0 := (fcmpLeaf_lt_zero_iff hrawF).mp hlt
      have h1 : (0 - P.elitistOtherL1 gF β jF).abs ≤
          (f64ValRat raw - P.elitistOtherL1 gF β jF).abs := by
        rw [r_zero_sub, rat_abs_neg, rat_abs_of_nn hothNN]
        have hpos : P.elitistOtherL1 gF β jF ≤
            P.elitistOtherL1 gF β jF + -f64ValRat raw :=
          r_le_add_r (r_neg_nn (Rat.le_of_lt hrawNeg))
        rw [← Rat.sub_eq_add_neg, ← r_neg_sub] at hpos
        exact r_tr hpos (rat_neg_le_abs _)
      exact r_tr h1 hrawErr
    · simp only [hlt]; exact hrawErr
  have hsOδ : sgDriftBound R sz k + 2 * (sz : Rat) * u64 * R.M_β + eta64 ≤ R.δ_sg := by
    have h1 : sgDriftBound R sz k + 2 * (sz : Rat) * u64 * R.M_β + eta64 ≤
        sgDriftBound R sz (k + 1) := by
      rw [sgDriftBound_succ_eq]
      have hszu : 0 ≤ (sz : Rat) * u64 * R.M_β := r_mn (r_mn r_nn (Rat.le_of_lt u64_pos)) R.hMβ
      have ha : 2 * (sz : Rat) * u64 * R.M_β ≤ 12 * (sz : Rat) * u64 * R.M_β := by
        have h := r_mr (by decide : (2 : Rat) ≤ 12) hszu
        rwa [← Rat.mul_assoc, ← Rat.mul_assoc, ← Rat.mul_assoc, ← Rat.mul_assoc] at h
      have hb : eta64 ≤ 4 * eta64 := by
        have h := r_mr (by decide : (1 : Rat) ≤ 4) (Rat.le_of_lt eta64_pos)
        rwa [Rat.one_mul] at h
      exact r_add_le (r_al ha) hb
    exact r_tr h1 (sgDriftBound_le_δ_sg R hszLe hk)
  exact ⟨hsubNN, hrawF, hsOF, hsONN, hsOErr, r_tr hsOErr hsOδ⟩

public theorem elitist_sg_update_pure {P : UnifiedProb} (R : Tier2BlockRegime P) (gF : Fin P.effNg)
    {β : RVec P.p} {jF : Fin P.p} {k : Nat} {sOther newB : BitVec 64}
    (hj0 : P.g0 gF ≤ jF.val) (hj1 : jF.val < P.g1 gF) (hk : k < P.g1 gF - P.g0 gF)
    (hβBd : ∀ c : Fin P.p, (β c).abs ≤ R.M_β)
    (hsOF : f64IsFinite sOther = true) (hsONN : 0 ≤ f64ValRat sOther)
    (hsOErr : (f64ValRat sOther - P.elitistOtherL1 gF β jF).abs ≤
      sgDriftBound R (P.g1 gF - P.g0 gF) k + 2 * ((P.g1 gF - P.g0 gF : Nat) : Rat) * u64 * R.M_β +
      eta64)
    (hsOδ : (f64ValRat sOther - P.elitistOtherL1 gF β jF).abs ≤ R.δ_sg)
    (hnewF : f64IsFinite newB = true) (hnewBd : (f64ValRat newB).abs ≤ R.M_β) :
    let abNew := newB &&& 0x7FFFFFFFFFFFFFFF#64
    let sG' := f64Add sOther abNew
    let β' := setCoord β jF (f64ValRat newB)
    (UnpackedFloat.add .binary64 (unpackFloat .d sOther) (unpackFloat .d abNew)).isNaN = false ∧
    f64IsFinite sG' = true ∧ 0 ≤ f64ValRat sG' ∧
    (f64ValRat sG' - P.blockL1 gF β').abs ≤ sgDriftBound R (P.g1 gF - P.g0 gF) (k + 1) := by
  intro abNew sG' β'
  let sz := P.g1 gF - P.g0 gF
  have ⟨_, _, hMβb, _, _, _, _, _, _, _⟩ := R.hNoOverflow
  have hpow := tier2_pow2_bounds R
  have hp20 := dim_le_pow2Z20_z P.hp.2
  have hszLe : sz ≤ P.p := P.blockSize_le_p gF
  have hszPos : 1 ≤ sz := Nat.lt_of_le_of_lt (Nat.zero_le k) hk
  have habF : f64IsFinite abNew = true := f64IsFinite_abs_word hnewF
  have habV : f64ValRat abNew = (f64ValRat newB).abs := f64ValRat_abs_word newB
  have hothEq : P.elitistOtherL1 gF β' jF = P.elitistOtherL1 gF β jF := by
    unfold UnifiedProb.elitistOtherL1
    exact rangeSum_congr fun c _ _ => by
      by_cases hcj : c = jF
      · simp only [hcj, ↓reduceIte]
      · simp only [hcj, ↓reduceIte, β', setCoord]
  have hblk' : P.blockL1 gF β' = P.elitistOtherL1 gF β jF + (f64ValRat newB).abs := by
    have h1 := blockL1_eq_other_add P gF β' hj0 hj1
    rw [hothEq, show β' jF = f64ValRat newB by simp only [β', setCoord, ↓reduceIte]] at h1
    exact h1
  have hblk'Le : P.blockL1 gF β' ≤ (sz : Rat) * R.M_β := by
    have hβ'Bd : ∀ c : Fin P.p, (β' c).abs ≤ R.M_β := fun c => by
      dsimp only [β']; unfold setCoord; split
      · exact hnewBd
      · exact hβBd c
    have h3 : P.blockL1 gF β' ≤ rangeSum (P.g0 gF) (P.g1 gF) (fun _ => R.M_β) :=
      rangeSum_le fun c _ _ => hβ'Bd c
    rwa [P.rangeSum_const_eq_size gF] at h3
  have hsumNN : 0 ≤ f64ValRat sOther + f64ValRat abNew := by
    rw [habV]; exact r_an hsONN (rat_abs_nonneg _)
  have hsumLe : f64ValRat sOther + f64ValRat abNew ≤ (sz : Rat) * R.M_β + R.δ_sg := by
    rw [habV]
    have h1 := r_ar (c := (f64ValRat newB).abs) (r_le_of_abs_le hsOδ)
    rw [show P.elitistOtherL1 gF β jF + R.δ_sg + (f64ValRat newB).abs =
      (P.elitistOtherL1 gF β jF + (f64ValRat newB).abs) + R.δ_sg by ac_rfl, ← hblk'] at h1
    exact r_tr h1 (r_ar hblk'Le)
  have ⟨haddNN, haddNO⟩ := fadd_nearestOrOverflow hsOF habF
  have hsG'F : f64IsFinite sG' = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt haddNO ?_
    rw [rat_abs_of_nn hsumNN]
    have h1 := pow2Z_mul_le_z r_nn R.hMβ
      (r_tr (Rat.natCast_le_natCast.mpr hszLe) hp20) hMβb (c := 120) (by decide)
    have h2 := pow2Z_sum_le_z h1 hpow.2.2.2.2.2.2.2.2.2.2.2.1 (k := 120) (c := 121)
      (by decide) (by decide) (by decide)
    exact pow2Z_le_lt_maxFinP_z (r_tr hsumLe h2) (by decide)
  have hrel := fadd_exact_subnormal_relErr hsOF habF hsG'F
  rw [rat_abs_of_nn hsumNN] at hrel
  have hsG'NN : 0 ≤ f64ValRat sG' := r_nn_of_relErr_u64 hsumNN hrel
  have huδ : u64 * R.δ_sg ≤ (sz : Rat) * u64 * R.M_β + eta64 := u64_mul_δ_sg_le R hszPos
  refine ⟨haddNN, hsG'F, hsG'NN, ?_⟩
  have htri := rat_abs_add_le (f64ValRat sG' - (f64ValRat sOther + f64ValRat abNew))
    (f64ValRat sOther - P.elitistOtherL1 gF β jF)
  rw [show f64ValRat sG' - (f64ValRat sOther + f64ValRat abNew) +
      (f64ValRat sOther - P.elitistOtherL1 gF β jF) =
      f64ValRat sG' - P.blockL1 gF β' by rw [r_tri_add_r, habV, ← hblk']] at htri
  have hm := r_ml hsumLe (Rat.le_of_lt u64_pos)
  rw [Rat.mul_add u64 ((sz : Rat) * R.M_β)] at hm
  have hsum1 := r_add_le (r_tr hrel (r_tr hm (r_al huδ))) hsOErr
  rw [sgDriftBound_succ_eq]
  have hszu : 0 ≤ (sz : Rat) * u64 * R.M_β := r_mn (r_mn r_nn (Rat.le_of_lt u64_pos)) R.hMβ
  have h4sz : u64 * ((sz : Rat) * R.M_β) + (sz : Rat) * u64 * R.M_β +
      2 * (sz : Rat) * u64 * R.M_β = 4 * (sz : Rat) * u64 * R.M_β := by
    rw [show u64 * ((sz : Rat) * R.M_β) = (sz : Rat) * u64 * R.M_β by ac_rfl,
      show 2 * (sz : Rat) * u64 * R.M_β = 2 * ((sz : Rat) * u64 * R.M_β) by ac_rfl,
      show 4 * (sz : Rat) * u64 * R.M_β = 4 * ((sz : Rat) * u64 * R.M_β) by ac_rfl,
      show (4 : Rat) = 1 + 1 + 2 from by
        rw [show (1 : Rat) + 1 = 2 from r_ofNat_add (a := 1) (b := 1) (c := 2) rfl]
        exact (r_ofNat_add (a := 2) (b := 2) (c := 4) rfl).symm,
      Rat.add_mul, Rat.add_mul, Rat.one_mul]
  have h2e : eta64 + eta64 = 2 * eta64 := by
    rw [show (2 : Rat) = 1 + 1 from (r_ofNat_add (a := 1) (b := 1) (c := 2) rfl).symm,
      Rat.add_mul, Rat.one_mul]
  have heq : u64 * ((sz : Rat) * R.M_β) + ((sz : Rat) * u64 * R.M_β + eta64) +
      (sgDriftBound R sz k + 2 * (sz : Rat) * u64 * R.M_β + eta64) =
      sgDriftBound R sz k + 4 * (sz : Rat) * u64 * R.M_β + 2 * eta64 := by
    rw [← h4sz, ← h2e]; ac_rfl
  have h412 : 4 * (sz : Rat) * u64 * R.M_β ≤ 12 * (sz : Rat) * u64 * R.M_β := by
    have h := r_mr (by decide : (4 : Rat) ≤ 12) hszu
    rwa [← Rat.mul_assoc, ← Rat.mul_assoc, ← Rat.mul_assoc, ← Rat.mul_assoc] at h
  have h24 : 2 * eta64 ≤ 4 * eta64 := r_mr (by decide : (2 : Rat) ≤ 4) (Rat.le_of_lt eta64_pos)
  exact r_tr htri (r_tr (heq ▸ hsum1) (r_add_le (r_al h412) h24))

private theorem colSq_le_n_MX2 {P : UnifiedProb} (R : Tier2BlockRegime P) (jF : Fin P.p) :
    P.colSq jF ≤ (P.n : Rat) * ratSq R.M_X := by
  unfold UnifiedProb.colSq normSq UnifiedProb.col
  rw [← finSum_const (n := P.n)]
  refine finSum_le fun i => rat_sq_le_sq_of_abs_le ?_
  rw [rat_abs_of_nn R.hMX]; exact R.hX i jF

private theorem lj2_err_le_δ_col {P : UnifiedProb} (R : Tier2BlockRegime P)
    {cn2Ws : List (BitVec 64)} (jF : Fin P.p) (hcn2 : ColNorm2Tier2Ok P cn2Ws) :
    (f64ValRat (cn2Ws.getD jF.val 0#64) - P.colSq jF).abs ≤ R.δ_col := by
  have ⟨_, _, hlj2Err0⟩ := hcn2.2 jF
  unfold Tier2BlockRegime.δ_col
  have hm := r_ml (colSq_le_n_MX2 R jF)
    (r_mn (r_mn (by decide : (0 : Rat) ≤ 2) (r_nn (n := P.n))) (Rat.le_of_lt u64_pos))
  rw [show 2 * (P.n : Rat) * u64 * ((P.n : Rat) * ratSq R.M_X) =
      2 * (P.n : Rat) * (P.n : Rat) * u64 * ratSq R.M_X by ac_rfl] at hm
  exact r_tr hlj2Err0 (r_ar hm)

private theorem elitist_coord_aJ_pure {P : UnifiedProb} (R : Tier2BlockRegime P)
    (gF : Fin P.effNg) {cn2Ws : List (BitVec 64)} {effGw rhoJ : BitVec 64} (jF : Fin P.p)
    (hcn2 : ColNorm2Tier2Ok P cn2Ws)
    (heffF : f64IsFinite effGw = true) (heffV : f64ValRat effGw = P.elitistEffWeight gF)
    (hrhoF : f64IsFinite rhoJ = true) (hrhoV : f64ValRat rhoJ = P.rho jF) :
    let lj2 := cn2Ws.getD jF.val 0#64
    let a1 := f64Add lj2 rhoJ
    let aJ := f64Add a1 effGw
    (UnpackedFloat.add .binary64 (unpackFloat .d lj2) (unpackFloat .d rhoJ)).isNaN = false ∧
    f64IsFinite a1 = true ∧
    (UnpackedFloat.add .binary64 (unpackFloat .d a1) (unpackFloat .d effGw)).isNaN = false ∧
    f64IsFinite aJ = true ∧ R.ρMin / 2 ≤ f64ValRat aJ ∧
    (f64ValRat aJ - (P.colSq jF + P.rho jF + P.elitistEffWeight gF)).abs ≤ R.δ_a_elit := by
  intro lj2 a1 aJ
  have hpow := tier2_pow2_bounds R
  have hgwNN : 0 ≤ P.elitistEffWeight gF := P.elitistEffWeight_nonneg gF
  have hgwLe : P.elitistEffWeight gF ≤ R.M_w := by
    unfold UnifiedProb.elitistEffWeight; split
    · exact R.hMw
    · exact R.hgwHi gF
  have hcolLe := colSq_le_n_MX2 R jF
  have ⟨hlj2F, hlj2NN, _⟩ := hcn2.2 jF
  have hlj2Err : (f64ValRat lj2 - P.colSq jF).abs ≤ R.δ_col := lj2_err_le_δ_col R jF hcn2
  have hρjLo := R.hrhoLo jF; have hρjHi := R.hrhoHi jF
  have hdEx : P.colSq jF + P.rho jF + P.elitistEffWeight gF ≤ R.c_max := by
    unfold Tier2BlockRegime.c_max; exact r_add_le (r_add_le hcolLe hρjHi) hgwLe
  have ⟨ha1NN, ha1NO⟩ := fadd_nearestOrOverflow hlj2F hrhoF
  have ha1SumLe : f64ValRat lj2 + f64ValRat rhoJ ≤ R.c_max + R.δ_col := by
    rw [hrhoV]
    have h1 := r_ar (c := P.rho jF) (r_le_of_abs_le hlj2Err)
    rw [show P.colSq jF + R.δ_col + P.rho jF = (P.colSq jF + P.rho jF) + R.δ_col by ac_rfl] at h1
    exact r_tr h1 (r_ar (r_tr (r_le_add_r hgwNN) hdEx))
  have ha1SumNN : 0 ≤ f64ValRat lj2 + f64ValRat rhoJ := by
    rw [hrhoV]; exact r_an hlj2NN (r_tr (Rat.le_of_lt R.hρMinPos) hρjLo)
  have ha1F : f64IsFinite a1 = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt ha1NO ?_
    rw [rat_abs_of_nn ha1SumNN]
    have hsum := pow2Z_sum_le_z hpow.2.2.2.1 hpow.2.2.2.2.2.2.1 (k := 222) (c := 223)
      (by decide) (by decide) (by decide)
    exact pow2Z_le_lt_maxFinP_z (r_tr ha1SumLe hsum) (by decide)
  have ha1Rel := fadd_exact_subnormal_relErr hlj2F hrhoF ha1F
  rw [rat_abs_of_nn ha1SumNN] at ha1Rel
  have ha1Lo : (1 - u64) * R.ρMin ≤ f64ValRat a1 :=
    r_lo_of_relErr_u64 (by rw [hrhoV]; exact r_tr hρjLo (r_le_add_l hlj2NN)) ha1Rel
  have ha1Err : (f64ValRat a1 - (P.colSq jF + P.rho jF)).abs ≤
      (1 + u64) * R.δ_col + u64 * R.c_max := by
    have htri := rat_abs_add_le (f64ValRat a1 - (f64ValRat lj2 + f64ValRat rhoJ))
      (f64ValRat lj2 - P.colSq jF)
    rw [show f64ValRat a1 - (f64ValRat lj2 + f64ValRat rhoJ) + (f64ValRat lj2 - P.colSq jF) =
        f64ValRat a1 - (P.colSq jF + P.rho jF) by rw [r_tri_add_r, hrhoV]] at htri
    have hm := r_ml ha1SumLe (Rat.le_of_lt u64_pos)
    have h1 := r_add_le (r_tr ha1Rel hm) hlj2Err
    rw [Rat.mul_add, show u64 * R.c_max + u64 * R.δ_col + R.δ_col =
        (1 + u64) * R.δ_col + u64 * R.c_max by
        rw [Rat.add_mul, Rat.one_mul]; ac_rfl] at h1
    exact r_tr htri h1
  have ⟨haJNN, haJNO⟩ := fadd_nearestOrOverflow ha1F heffF
  have ha1NN2 : 0 ≤ f64ValRat a1 :=
    r_tr (r_mn r_one_sub_u64_nn (Rat.le_of_lt R.hρMinPos)) ha1Lo
  have haJSumNN : 0 ≤ f64ValRat a1 + f64ValRat effGw := by rw [heffV]; exact r_an ha1NN2 hgwNN
  have haJSumLe2 : f64ValRat a1 + f64ValRat effGw ≤
      R.c_max + ((1 + u64) * R.δ_col + u64 * R.c_max) := by
    rw [heffV]
    have h1 := r_ar (c := P.elitistEffWeight gF) (r_le_of_abs_le ha1Err)
    rw [show P.colSq jF + P.rho jF + ((1 + u64) * R.δ_col + u64 * R.c_max) +
        P.elitistEffWeight gF = (P.colSq jF + P.rho jF + P.elitistEffWeight gF) +
        ((1 + u64) * R.δ_col + u64 * R.c_max) by ac_rfl] at h1
    exact r_tr h1 (r_ar hdEx)
  have haJSumLe : f64ValRat a1 + f64ValRat effGw ≤ R.c_max + R.δ_col +
      ((1 + u64) * R.δ_col + u64 * R.c_max) :=
    r_tr haJSumLe2 (r_ar (r_le_add_r R.δ_col_nonneg))
  have haJF : f64IsFinite aJ = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt haJNO ?_
    rw [rat_abs_of_nn haJSumNN]
    have h1 := pow2Z_sum_le_z hpow.2.2.2.1 hpow.2.2.2.2.2.2.1 (k := 222) (c := 223)
      (by decide) (by decide) (by decide)
    have h2 : (1 + u64) * R.δ_col + u64 * R.c_max ≤ pow2Z 223 := by
      have ha := r_mr r_one_add_u64_le_two R.δ_col_nonneg
      have hb : u64 * R.c_max ≤ R.c_max := by
        have := r_mr r_u64_le_one R.c_max_nonneg; rwa [Rat.one_mul] at this
      have hc := pow2Z_two_mul_le_z hpow.2.2.2.2.2.2.1 (c := 191) (by decide)
      exact pow2Z_sum_le_z (r_tr ha hc) (r_tr hb hpow.2.2.2.1)
        (k := 222) (c := 223) (by decide) (by decide) (by decide)
    exact pow2Z_le_lt_maxFinP_z
      (r_tr haJSumLe (pow2Z_sum_le_z h1 h2 (k := 223) (c := 224) (by decide) (by decide)
        (by decide))) (by decide)
  have haJRel := fadd_exact_subnormal_relErr ha1F heffF haJF
  rw [rat_abs_of_nn haJSumNN] at haJRel
  have haJLo : R.ρMin / 2 ≤ f64ValRat aJ := by
    have h1 : (1 - u64) * R.ρMin ≤ f64ValRat a1 + f64ValRat effGw := by
      rw [heffV]; exact r_tr ha1Lo (r_le_add_r hgwNN)
    have h2 := r_lo_of_relErr_u64 h1 haJRel
    have h4 := r_mr r_half_le_one_sub_u64_sq (Rat.le_of_lt R.hρMinPos)
    have hdiv : R.ρMin / 2 = (1 / 2) * R.ρMin := by
      rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]
    rw [Rat.mul_assoc] at h4
    exact r_tr (hdiv ▸ h4) h2
  have haJErr : (f64ValRat aJ - (P.colSq jF + P.rho jF + P.elitistEffWeight gF)).abs ≤
      R.δ_a_elit := by
    have htri := rat_abs_add_le (f64ValRat aJ - (f64ValRat a1 + f64ValRat effGw))
      (f64ValRat a1 - (P.colSq jF + P.rho jF))
    rw [show f64ValRat aJ - (f64ValRat a1 + f64ValRat effGw) +
        (f64ValRat a1 - (P.colSq jF + P.rho jF)) =
        f64ValRat aJ - (P.colSq jF + P.rho jF + P.elitistEffWeight gF) by
        rw [r_tri_add_r, heffV]] at htri
    have hm := r_ml haJSumLe2 (Rat.le_of_lt u64_pos)
    have h1 := r_add_le (r_tr haJRel hm) ha1Err
    unfold Tier2BlockRegime.δ_a_elit
    have heq : u64 * (R.c_max + ((1 + u64) * R.δ_col + u64 * R.c_max)) +
        ((1 + u64) * R.δ_col + u64 * R.c_max) =
        (1 + u64) * ((1 + u64) * R.δ_col + u64 * R.c_max) + u64 * R.c_max := by
      rw [Rat.mul_add u64 R.c_max,
        Rat.add_mul 1 u64 ((1 + u64) * R.δ_col + u64 * R.c_max), Rat.one_mul]; ac_rfl
    rw [heq] at h1
    exact r_tr htri (r_tr h1
      (r_al (r_ml (r_le_add_r R.δ_col_nonneg) (Rat.le_of_lt u64_pos))))
  exact ⟨ha1NN, ha1F, haJNN, haJF, haJLo, haJErr⟩

private theorem elitist_coord_cJ_pure {P : UnifiedProb} (R : Tier2BlockRegime P)
    {cn2Ws betaWs rWs : List (BitVec 64)} {dotJ : BitVec 64} (jF : Fin P.p)
    (hcn2 : ColNorm2Tier2Ok P cn2Ws)
    (hβFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true)
    (hβBd : ∀ c : Fin P.p, (f64ValRat (betaWs.getD c.val 0#64)).abs ≤ R.M_β)
    (hrDrift : ∀ i : Fin P.n,
      (f64ValRat (rWs.getD i.val 0#64) -
        P.res (fun c => f64ValRat (betaWs.getD c.val 0#64)) i).abs ≤ tier2DriftBound R jF.val)
    (hdotF : f64IsFinite dotJ = true)
    (hdotErr :
      (f64ValRat dotJ - dot (P.col jF) (fun i => f64ValRat (rWs.getD i.val 0#64))).abs ≤
        2 * (P.n : Rat) * u64 * finSum (fun i : Fin P.n =>
          (P.X i jF * f64ValRat (rWs.getD i.val 0#64)).abs) + 2 * (P.n : Rat) * eta64) :
    let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
    let oldB := betaWs.getD jF.val 0#64
    let lj2 := cn2Ws.getD jF.val 0#64
    let lj2b := f64Mul lj2 oldB
    let cJ := f64Add dotJ lj2b
    let gEx : Rat := P.corr β jF + P.colSq jF * β jF
    (UnpackedFloat.mul .binary64 (unpackFloat .d lj2) (unpackFloat .d oldB)).isNaN = false ∧
    f64IsFinite lj2b = true ∧
    (UnpackedFloat.add .binary64 (unpackFloat .d dotJ) (unpackFloat .d lj2b)).isNaN = false ∧
    f64IsFinite cJ = true ∧ gEx.abs ≤ R.M_g ∧ (f64ValRat cJ - gEx).abs ≤ R.δ_c ∧
    (f64ValRat cJ).abs ≤ R.M_g + R.δ_c := by
  intro β oldB lj2 lj2b cJ gEx
  have ⟨hMXb, _, hMβb, _, _, _, _, _, _, _⟩ := R.hNoOverflow
  have hpow := tier2_pow2_bounds R
  have hn20 := dim_le_pow2Z20_z P.hn.2
  have hcolLe := colSq_le_n_MX2 R jF
  have ⟨hlj2F, hlj2NN, _⟩ := hcn2.2 jF
  have hlj2Err : (f64ValRat lj2 - P.colSq jF).abs ≤ R.δ_col := lj2_err_le_δ_col R jF hcn2
  have holdF : f64IsFinite oldB = true := hβFin jF
  have holdBd : (f64ValRat oldB).abs ≤ R.M_β := hβBd jF
  have ⟨hlj2bNN, hlj2bNO⟩ := fmul_nearestOrOverflow hlj2F holdF
  have hlj2Le : f64ValRat lj2 ≤ (P.n : Rat) * ratSq R.M_X + R.δ_col :=
    r_tr (r_le_of_abs_le hlj2Err) (r_ar hcolLe)
  have hlj2bF : f64IsFinite lj2b = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt hlj2bNO ?_
    rw [rat_abs_mul, rat_abs_of_nn hlj2NN]
    have hMX2 := pow2Z_mul_le_z R.hMX R.hMX hMXb hMXb (c := 200) (by decide)
    have hnMX2 := pow2Z_mul_le_z r_nn (ratSq_nonneg R.M_X) hn20 hMX2 (c := 220) (by decide)
    have h1 := pow2Z_sum_le_z hnMX2 hpow.2.2.2.2.2.2.1 (k := 220) (c := 221)
      (by decide) (by decide) (by decide)
    have h2 := pow2Z_mul_le_z hlj2NN (rat_abs_nonneg _) (r_tr hlj2Le h1)
      (r_tr holdBd hMβb) (c := 321) (by decide)
    exact pow2Z_le_lt_maxFinP_z h2 (by decide)
  have hlj2bMix := fmul_mixedRnErr hlj2F holdF hlj2bF
  unfold MixedRnErr at hlj2bMix
  have hdiagErr : (f64ValRat lj2b - P.colSq jF * β jF).abs ≤ R.δ_diag := by
    have htri := rat_abs_add_le (f64ValRat lj2b - f64ValRat lj2 * f64ValRat oldB)
      ((f64ValRat lj2 - P.colSq jF) * β jF)
    rw [show f64ValRat lj2b - f64ValRat lj2 * f64ValRat oldB +
        (f64ValRat lj2 - P.colSq jF) * β jF = f64ValRat lj2b - P.colSq jF * β jF by
        rw [r_sub_mul]; exact r_sub_add _ _ _] at htri
    rw [rat_abs_mul] at htri hlj2bMix
    rw [rat_abs_of_nn hlj2NN] at hlj2bMix
    have h1 := rat_mul_le_mul_nn (rat_abs_nonneg _) (rat_abs_nonneg _) hlj2Err (hβBd jF)
    have h2 := rat_mul_le_mul_nn hlj2NN (rat_abs_nonneg _) hlj2Le holdBd
    have h3 := r_ml h2 (Rat.le_of_lt u64_pos)
    have h4 := r_add_le (r_tr hlj2bMix (r_ar h3)) h1
    unfold Tier2BlockRegime.δ_diag
    have heq : u64 * (((P.n : Rat) * ratSq R.M_X + R.δ_col) * R.M_β) + eta64 + R.δ_col * R.M_β =
        (1 + u64) * R.δ_col * R.M_β + u64 * (P.n : Rat) * ratSq R.M_X * R.M_β + eta64 := by
      rw [Rat.add_mul, Rat.mul_add, Rat.add_mul 1 u64, Rat.one_mul, Rat.add_mul]
      rw [show u64 * ((P.n : Rat) * ratSq R.M_X * R.M_β) =
          u64 * (P.n : Rat) * ratSq R.M_X * R.M_β by ac_rfl,
        show u64 * (R.δ_col * R.M_β) = u64 * R.δ_col * R.M_β by ac_rfl]
      ac_rfl
    exact r_tr htri (heq ▸ h4)
  have hdotInfo := tier2_dot_precond_corr R (j := jF) (Nat.le_of_lt jF.isLt) hβBd hrDrift
  have hdotDrift : (f64ValRat dotJ - P.corr β jF).abs ≤ R.δ_dot + R.δ_drift :=
    r_tr r_abs_tri (r_add_le (r_tr hdotErr hdotInfo.2.2.2) hdotInfo.2.2.1)
  have hgExAbs : gEx.abs ≤ R.M_g := by
    have htri := rat_abs_add_le (P.corr β jF) (P.colSq jF * β jF)
    have hcorrAbs : (P.corr β jF).abs ≤ (P.n : Rat) * R.M_X * R.M_r := by
      unfold UnifiedProb.corr UnifiedProb.col dot
      have h1 := finSum_abs_le_z (fun i : Fin P.n => P.X i jF * P.res β i)
      have h2 : finSum (fun i : Fin P.n => (P.X i jF * P.res β i).abs) ≤
          finSum (fun _ : Fin P.n => R.M_X * R.M_r) :=
        finSum_le fun i => by
          rw [rat_abs_mul]
          exact rat_mul_le_mul_nn (rat_abs_nonneg _) (rat_abs_nonneg _)
            (R.hX i jF) (tier2_res_abs_le R hβBd i).2
      rw [finSum_const, ← Rat.mul_assoc] at h2; exact r_tr h1 h2
    have hcolAbs : (P.colSq jF * β jF).abs ≤ (P.n : Rat) * ratSq R.M_X * R.M_β := by
      have hcolNN : 0 ≤ P.colSq jF := normSq_nonneg (P.col jF)
      rw [rat_abs_mul, rat_abs_of_nn hcolNN]
      exact rat_mul_le_mul_nn hcolNN (rat_abs_nonneg _) hcolLe (hβBd jF)
    unfold Tier2BlockRegime.M_g; dsimp only [gEx]
    exact r_tr htri (by
      rw [Rat.add_comm ((P.n : Rat) * ratSq R.M_X * R.M_β)]
      exact r_add_le hcorrAbs hcolAbs)
  have hsumCErr : (f64ValRat dotJ + f64ValRat lj2b - gEx).abs ≤
      R.δ_dot + R.δ_drift + R.δ_diag := by
    have htri := rat_abs_add_le (f64ValRat dotJ - P.corr β jF) (f64ValRat lj2b - P.colSq jF * β jF)
    rw [r_add_sub_add] at htri
    exact r_tr htri (r_add_le hdotDrift hdiagErr)
  have hsumCAbs : (f64ValRat dotJ + f64ValRat lj2b).abs ≤
      R.M_g + R.δ_dot + R.δ_drift + R.δ_diag := by
    have h1 := r_tr r_abs_le_of_diff (r_add_le hsumCErr hgExAbs)
    rwa [show R.δ_dot + R.δ_drift + R.δ_diag + R.M_g =
      R.M_g + R.δ_dot + R.δ_drift + R.δ_diag by ac_rfl] at h1
  have ⟨hcJNN, hcJNO⟩ := fadd_nearestOrOverflow hdotF hlj2bF
  have hcJF : f64IsFinite cJ = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt hcJNO ?_
    have h1 := pow2Z_sum_le_z hpow.2.2.2.2.1 hpow.2.2.2.2.2.2.2.1 (k := 344) (c := 345)
      (by decide) (by decide) (by decide)
    have h2 := pow2Z_sum_le_z hpow.2.2.2.2.2.2.2.2.1 hpow.2.2.2.2.2.2.2.2.2.1 (k := 314) (c := 315)
      (by decide) (by decide) (by decide)
    have h3 := pow2Z_sum_le_z h1 h2 (k := 345) (c := 346) (by decide) (by decide) (by decide)
    have hsumLe : (f64ValRat dotJ + f64ValRat lj2b).abs ≤ pow2Z 346 :=
      r_tr hsumCAbs (by
        rw [show R.M_g + R.δ_dot + R.δ_drift + R.δ_diag =
          (R.M_g + R.δ_dot) + (R.δ_drift + R.δ_diag) by ac_rfl]
        exact h3)
    exact pow2Z_le_lt_maxFinP_z (a := 346) hsumLe (by decide)
  have hcJRel := fadd_exact_subnormal_relErr hdotF hlj2bF hcJF
  have hcJErr : (f64ValRat cJ - gEx).abs ≤ R.δ_c := by
    have hm := r_ml hsumCAbs (Rat.le_of_lt u64_pos)
    have h1 := r_add_le (r_tr hcJRel hm) hsumCErr
    unfold Tier2BlockRegime.δ_c
    have heq : u64 * (R.M_g + R.δ_dot + R.δ_drift + R.δ_diag) +
        (R.δ_dot + R.δ_drift + R.δ_diag) =
        (1 + u64) * (R.δ_dot + R.δ_drift + R.δ_diag) + u64 * R.M_g := by
      rw [show R.M_g + R.δ_dot + R.δ_drift + R.δ_diag =
          R.M_g + (R.δ_dot + R.δ_drift + R.δ_diag) by ac_rfl,
        Rat.mul_add, Rat.add_mul 1 u64, Rat.one_mul]; ac_rfl
    exact r_tr r_abs_tri (heq ▸ h1)
  have hcJAbs : (f64ValRat cJ).abs ≤ R.M_g + R.δ_c := by
    have h1 := r_tr r_abs_le_of_diff (r_add_le hcJErr hgExAbs)
    rwa [Rat.add_comm] at h1
  exact ⟨hlj2bNN, hlj2bF, hcJNN, hcJF, hgExAbs, hcJErr, hcJAbs⟩

private theorem elitist_coord_lam_pure {P : UnifiedProb} (R : Tier2BlockRegime P)
    (gF : Fin P.effNg) {betaWs : List (BitVec 64)}
    {effGw sOther lpJ lnJ : BitVec 64} (jF : Fin P.p)
    (hβBd : ∀ c : Fin P.p, (f64ValRat (betaWs.getD c.val 0#64)).abs ≤ R.M_β)
    (heffF : f64IsFinite effGw = true) (heffV : f64ValRat effGw = P.elitistEffWeight gF)
    (hsOF : f64IsFinite sOther = true) (hsONN : 0 ≤ f64ValRat sOther)
    (hsOErr : 0 < P.elitistEffWeight gF →
      (f64ValRat sOther -
        P.elitistOtherL1 gF (fun c => f64ValRat (betaWs.getD c.val 0#64)) jF).abs ≤ R.δ_sg)
    (hlpF : f64IsFinite lpJ = true) (hlpV : f64ValRat lpJ = P.lamPos jF)
    (hlnF : f64IsFinite lnJ = true) (hlnV : f64ValRat lnJ = P.lamNeg jF) :
    let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
    let addL1 := f64Mul effGw sOther
    let lpEff := f64Add lpJ addL1
    let lnEff := f64Add lnJ addL1
    let othEx : Rat := P.elitistOtherL1 gF β jF
    (UnpackedFloat.mul .binary64 (unpackFloat .d effGw) (unpackFloat .d sOther)).isNaN = false ∧
    f64IsFinite addL1 = true ∧
    (UnpackedFloat.add .binary64 (unpackFloat .d lpJ) (unpackFloat .d addL1)).isNaN = false ∧
    (UnpackedFloat.add .binary64 (unpackFloat .d lnJ) (unpackFloat .d addL1)).isNaN = false ∧
    (f64IsFinite lpEff = true ∧ 0 ≤ f64ValRat lpEff ∧
      (f64ValRat lpEff - (P.lamPos jF + P.elitistEffWeight gF * othEx)).abs ≤ R.δ_lam_elit) ∧
    (f64IsFinite lnEff = true ∧ 0 ≤ f64ValRat lnEff ∧
      (f64ValRat lnEff - (P.lamNeg jF + P.elitistEffWeight gF * othEx)).abs ≤ R.δ_lam_elit) := by
  intro β addL1 lpEff lnEff othEx
  have ⟨_, _, hMβb, hMlamb, _, hMwb, _, _, _, _⟩ := R.hNoOverflow
  have hpow := tier2_pow2_bounds R
  have hp20 := dim_le_pow2Z20_z P.hp.2
  have hgwNN : 0 ≤ P.elitistEffWeight gF := P.elitistEffWeight_nonneg gF
  have hgwLe : P.elitistEffWeight gF ≤ R.M_w := by
    unfold UnifiedProb.elitistEffWeight; split
    · exact R.hMw
    · exact R.hgwHi gF
  have hothNN : 0 ≤ othEx :=
    rangeSum_nonneg fun c _ _ => by
      split
      · decide
      · exact rat_abs_nonneg _
  have hothLe : othEx ≤ (P.p : Rat) * R.M_β := by
    have h1 : othEx ≤ rangeSum (P.g0 gF) (P.g1 gF) (fun _ => R.M_β) :=
      rangeSum_le fun c _ _ => by
        split
        · exact R.hMβ
        · exact hβBd c
    rw [P.rangeSum_const_eq_size gF] at h1
    exact r_tr h1 (r_mr (Rat.natCast_le_natCast.mpr (P.blockSize_le_p gF)) R.hMβ)
  have ⟨haddL1NN, haddL1NO⟩ := fmul_nearestOrOverflow heffF hsOF
  have hsOAbs : f64ValRat sOther ≤ (P.p : Rat) * R.M_β + R.δ_sg ∨ P.elitistEffWeight gF = 0 := by
    by_cases hpos : 0 < P.elitistEffWeight gF
    · exact Or.inl (r_tr (r_le_of_abs_le (hsOErr hpos)) (r_ar hothLe))
    · exact Or.inr (Rat.le_antisymm (r_le_of_not_lt hpos) hgwNN)
  have hpMbδNN : 0 ≤ (P.p : Rat) * R.M_β + R.δ_sg := r_an (r_mn r_nn R.hMβ) R.δ_sg_nonneg
  have hprodL1 : f64ValRat effGw * f64ValRat sOther ≤ R.M_w * ((P.p : Rat) * R.M_β + R.δ_sg) := by
    rw [heffV]
    rcases hsOAbs with hle | h0
    · exact rat_mul_le_mul_nn hgwNN hsONN hgwLe hle
    · rw [h0, Rat.zero_mul]; exact r_mn R.hMw hpMbδNN
  have hprodL1NN : 0 ≤ f64ValRat effGw * f64ValRat sOther := by
    rw [heffV]; exact r_mn hgwNN hsONN
  have haddL1F : f64IsFinite addL1 = true := by
    refine f64IsFinite_of_nearestOrOverflow_lt haddL1NO ?_
    rw [rat_abs_of_nn hprodL1NN]
    have hpMb := pow2Z_mul_le_z r_nn R.hMβ hp20 hMβb (c := 120) (by decide)
    have h1 := pow2Z_sum_le_z hpMb hpow.2.2.2.2.2.2.2.2.2.2.2.1 (k := 120) (c := 121)
      (by decide) (by decide) (by decide)
    have h2 := pow2Z_mul_le_z R.hMw hpMbδNN hMwb h1 (c := 221) (by decide)
    exact pow2Z_le_lt_maxFinP_z (r_tr hprodL1 h2) (by decide)
  have haddL1Mix := fmul_mixedRnErr heffF hsOF haddL1F
  unfold MixedRnErr at haddL1Mix
  rw [rat_abs_of_nn hprodL1NN] at haddL1Mix
  have haddL1NN2 : 0 ≤ f64ValRat addL1 := by
    have hnear := fmul_isNearestF64 heffF hsOF haddL1F
    have hle := hnear.2 0#64 f64IsFinite_zero
    rw [f64ValRat_zero, r_zero_sub, rat_abs_neg, rat_abs_of_nn hprodL1NN] at hle
    have h1 : f64ValRat effGw * f64ValRat sOther - f64ValRat addL1 ≤
        (f64ValRat addL1 - f64ValRat effGw * f64ValRat sOther).abs := by
      rw [← r_neg_sub]; exact rat_neg_le_abs _
    have h2 := r_ar (c := f64ValRat addL1) (r_tr h1 hle)
    rw [Rat.sub_add_cancel] at h2
    have h3 := r_al (c := -(f64ValRat effGw * f64ValRat sOther)) h2
    rwa [Rat.neg_add_cancel, ← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add] at h3
  have haddL1Err : (f64ValRat addL1 - P.elitistEffWeight gF * othEx).abs ≤
      R.M_w * R.δ_sg + u64 * R.M_w * ((P.p : Rat) * R.M_β + R.δ_sg) + eta64 := by
    have htri := rat_abs_add_le (f64ValRat addL1 - f64ValRat effGw * f64ValRat sOther)
      (P.elitistEffWeight gF * (f64ValRat sOther - othEx))
    rw [show f64ValRat addL1 - f64ValRat effGw * f64ValRat sOther +
        P.elitistEffWeight gF * (f64ValRat sOther - othEx) =
        f64ValRat addL1 - P.elitistEffWeight gF * othEx by
        rw [heffV, r_mul_sub, r_sub_add]] at htri
    have h2 : (P.elitistEffWeight gF * (f64ValRat sOther - othEx)).abs ≤ R.M_w * R.δ_sg := by
      by_cases hpos : 0 < P.elitistEffWeight gF
      · rw [rat_abs_mul, rat_abs_of_nn hgwNN]
        exact rat_mul_le_mul_nn hgwNN (rat_abs_nonneg _) hgwLe (hsOErr hpos)
      · have h0 : P.elitistEffWeight gF = 0 := Rat.le_antisymm (r_le_of_not_lt hpos) hgwNN
        rw [h0, Rat.zero_mul, rat_abs_of_nn Rat.le_refl]
        exact r_mn R.hMw R.δ_sg_nonneg
    have h3 := r_ml hprodL1 (Rat.le_of_lt u64_pos)
    rw [← Rat.mul_assoc u64 R.M_w] at h3
    have h4 := r_add_le (r_tr haddL1Mix (r_ar h3)) h2
    rw [show u64 * R.M_w * ((P.p : Rat) * R.M_β + R.δ_sg) + eta64 + R.M_w * R.δ_sg =
        R.M_w * R.δ_sg + u64 * R.M_w * ((P.p : Rat) * R.M_β + R.δ_sg) + eta64 by ac_rfl] at h4
    exact r_tr htri h4
  have hlamAdd : ∀ (lamJ : BitVec 64) (lamEx : Rat),
      f64IsFinite lamJ = true → f64ValRat lamJ = lamEx → 0 ≤ lamEx → lamEx ≤ R.M_lam →
      let lamEff := f64Add lamJ addL1
      (UnpackedFloat.add .binary64 (unpackFloat .d lamJ) (unpackFloat .d addL1)).isNaN = false ∧
      f64IsFinite lamEff = true ∧ 0 ≤ f64ValRat lamEff ∧
      (f64ValRat lamEff - (lamEx + P.elitistEffWeight gF * othEx)).abs ≤ R.δ_lam_elit := by
    intro lamJ lamEx hlamF hlamV hlamNN hlamHi lamEff
    have ⟨hn, hno⟩ := fadd_nearestOrOverflow hlamF haddL1F
    have hsumNN : 0 ≤ f64ValRat lamJ + f64ValRat addL1 := by rw [hlamV]; exact r_an hlamNN haddL1NN2
    have haddErr : (f64ValRat lamJ + f64ValRat addL1 -
        (lamEx + P.elitistEffWeight gF * othEx)).abs ≤
        R.M_w * R.δ_sg + u64 * R.M_w * ((P.p : Rat) * R.M_β + R.δ_sg) + eta64 := by
      have heq : f64ValRat lamJ + f64ValRat addL1 - (lamEx + P.elitistEffWeight gF * othEx) =
          f64ValRat addL1 - P.elitistEffWeight gF * othEx := by
        rw [hlamV]; simp only [Rat.sub_eq_add_neg, Rat.neg_add]
        rw [show lamEx + f64ValRat addL1 + (-lamEx + -(P.elitistEffWeight gF * othEx)) =
            (lamEx + -lamEx) + (f64ValRat addL1 + -(P.elitistEffWeight gF * othEx)) by ac_rfl,
          Rat.add_neg_cancel, Rat.zero_add]
      rw [heq]; exact haddL1Err
    have hexLe : lamEx + P.elitistEffWeight gF * othEx ≤
        R.M_lam + R.M_w * (P.p : Rat) * R.M_β := by
      have hm := rat_mul_le_mul_nn hgwNN hothNN hgwLe hothLe
      rw [← Rat.mul_assoc] at hm; exact r_add_le hlamHi hm
    have hsumLe : f64ValRat lamJ + f64ValRat addL1 ≤
        (R.M_lam + R.M_w * (P.p : Rat) * R.M_β) +
        (R.M_w * R.δ_sg + u64 * R.M_w * ((P.p : Rat) * R.M_β + R.δ_sg) + eta64) :=
      r_tr (r_le_of_abs_le haddErr) (r_ar hexLe)
    have hF : f64IsFinite lamEff = true := by
      refine f64IsFinite_of_nearestOrOverflow_lt hno ?_
      rw [rat_abs_of_nn hsumNN]
      have hpMb := pow2Z_mul_le_z r_nn R.hMβ hp20 hMβb (c := 120) (by decide)
      have h1 : R.M_w * (P.p : Rat) * R.M_β ≤ pow2Z 220 := by
        rw [Rat.mul_assoc]
        exact pow2Z_mul_le_z R.hMw (r_mn r_nn R.hMβ) hMwb hpMb (c := 220) (by decide)
      have h2 := pow2Z_sum_le_z hMlamb h1 (k := 220) (c := 221) (by decide) (by decide) (by decide)
      have h3 : R.M_w * R.δ_sg + u64 * R.M_w * ((P.p : Rat) * R.M_β + R.δ_sg) + eta64 ≤
          R.δ_lam_elit := by
        unfold Tier2BlockRegime.δ_lam_elit
        have ha : 0 ≤ R.M_w * R.δ_sg + u64 * R.M_w * ((P.p : Rat) * R.M_β + R.δ_sg) + eta64 :=
          r_an (r_an (r_mn R.hMw R.δ_sg_nonneg)
            (r_mn (r_mn (Rat.le_of_lt u64_pos) R.hMw) hpMbδNN)) (Rat.le_of_lt eta64_pos)
        have hb := r_mn (Rat.le_of_lt u64_pos) ha
        have hc := r_mn (Rat.le_of_lt u64_pos)
          (r_an R.hMlam (r_mn (r_mn R.hMw (r_nn (n := P.p))) R.hMβ))
        rw [Rat.add_mul 1 u64, Rat.one_mul]
        exact r_tr (r_le_add_r hb) (r_le_add_r hc)
      have h4 := pow2Z_sum_le_z h2 (r_tr h3 hpow.2.2.2.2.2.2.2.2.2.2.2.2.1)
        (k := 221) (c := 222) (by decide) (by decide) (by decide)
      exact pow2Z_le_lt_maxFinP_z (r_tr hsumLe h4) (by decide)
    have hrel := fadd_exact_subnormal_relErr hlamF haddL1F hF
    rw [rat_abs_of_nn hsumNN] at hrel
    have hNN : 0 ≤ f64ValRat lamEff := r_nn_of_relErr_u64 hsumNN hrel
    have hErr : (f64ValRat lamEff - (lamEx + P.elitistEffWeight gF * othEx)).abs ≤
        R.δ_lam_elit := by
      have hm := r_ml hsumLe (Rat.le_of_lt u64_pos)
      have h1 := r_add_le (r_tr hrel hm) haddErr
      unfold Tier2BlockRegime.δ_lam_elit
      rw [Rat.mul_add u64 (R.M_lam + R.M_w * (P.p : Rat) * R.M_β)] at h1
      rw [Rat.add_mul 1 u64, Rat.one_mul]
      have heq : u64 * (R.M_lam + R.M_w * (P.p : Rat) * R.M_β) +
          u64 * (R.M_w * R.δ_sg + u64 * R.M_w * ((P.p : Rat) * R.M_β + R.δ_sg) + eta64) +
          (R.M_w * R.δ_sg + u64 * R.M_w * ((P.p : Rat) * R.M_β + R.δ_sg) + eta64) =
          (R.M_w * R.δ_sg + u64 * R.M_w * ((P.p : Rat) * R.M_β + R.δ_sg) + eta64) +
          u64 * (R.M_w * R.δ_sg + u64 * R.M_w * ((P.p : Rat) * R.M_β + R.δ_sg) + eta64) +
          u64 * (R.M_lam + R.M_w * (P.p : Rat) * R.M_β) := by ac_rfl
      exact r_tr r_abs_tri (heq ▸ h1)
    exact ⟨hn, hF, hNN, hErr⟩
  have ⟨hlpEffNN, hlpEffF, hlpEffNNv, hlpEffErr⟩ :=
    hlamAdd lpJ (P.lamPos jF) hlpF hlpV (P.hlamPos jF) (R.hlam jF).1
  have ⟨hlnEffNN, hlnEffF, hlnEffNNv, hlnEffErr⟩ :=
    hlamAdd lnJ (P.lamNeg jF) hlnF hlnV (P.hlamNeg jF) (R.hlam jF).2
  exact ⟨haddL1NN, haddL1F, hlpEffNN, hlnEffNN,
    ⟨hlpEffF, hlpEffNNv, hlpEffErr⟩, ⟨hlnEffF, hlnEffNNv, hlnEffErr⟩⟩

private theorem ε_elit_le_ε_blk {P : UnifiedProb} (R : Tier2BlockRegime P) :
    R.ε_elit ≤ R.ε_blk := by
  unfold Tier2BlockRegime.ε_blk Tier2BlockRegime.ε_sgl
  have h2b : 0 ≤ R.T0_sgl + R.M_w / R.ρMin :=
    r_an (Rat.le_of_lt R.T0_sgl_pos) (rat_div_nonneg R.hMw R.hρMinPos)
  have h2a : 0 ≤ (6 * u64 * R.T0_sgl + 4 * eta64) + R.T0_sgl / pow2Nat 100 +
      (R.T0_sgl + R.M_w / R.ρMin) * R.γ_sgl_rel :=
    r_an (r_an (r_an (r_mn (r_mn (by decide) (Rat.le_of_lt u64_pos)) (Rat.le_of_lt R.T0_sgl_pos))
      (r_mn (by decide) (Rat.le_of_lt eta64_pos)))
      (rat_div_nonneg (Rat.le_of_lt R.T0_sgl_pos) (pow2Nat_pos 100)))
      (r_mn h2b R.γ_sgl_rel_nonneg)
  have h2 := r_mn (rat_div_nonneg R.M_z_nonneg R.hwMinPos) h2a
  have h3 := r_mn (Rat.le_of_lt R.T0_sgl_pos) R.γ_sgl_rel_nonneg
  have h4a : 0 ≤ R.δ_z + 16 * u64 * (R.M_z + R.δ_z) :=
    r_an R.δ_z_nonneg
      (r_mn (r_mn (by decide) (Rat.le_of_lt u64_pos)) (r_an R.M_z_nonneg R.δ_z_nonneg))
  have h4 := rat_div_nonneg h4a R.hρMinPos
  exact r_tr (r_tr (r_tr (r_le_add_r h2) (r_le_add_r h3)) (r_le_add_r h4))
    (r_le_add_r (Rat.le_of_lt (pow2Z_pos (-330))))

/-- Master single-coordinate Elitist/BWEN IEEE-754 + optimization discharge (`<= std3`). -/
public theorem elitist_coord_step_pure {P : UnifiedProb} (R : Tier2BlockRegime P) (gF : Fin P.effNg)
    (hkind : P.gKind gF = .bwen ∨ P.gKind gF = .elitist ∨ P.gWeight gF = 0)
    {cn2Ws betaWs rWs : List (BitVec 64)} {s : Fin P.effNg → Rat}
    {effGw sOther rhoJ lpJ lnJ loJ hiJ dotJ : BitVec 64}
    {xCol : Fin P.n → BitVec 64} (jF : Fin P.p)
    (hj0 : P.g0 gF ≤ jF.val) (hj1 : jF.val < P.g1 gF)
    (hcn2 : ColNorm2Tier2Ok P cn2Ws)
    (hβFin : ∀ c : Fin P.p, f64IsFinite (betaWs.getD c.val 0#64) = true)
    (hrFin : ∀ i : Fin P.n, f64IsFinite (rWs.getD i.val 0#64) = true)
    (hrDrift : ∀ i : Fin P.n,
      (f64ValRat (rWs.getD i.val 0#64) -
        P.res (fun c => f64ValRat (betaWs.getD c.val 0#64)) i).abs ≤ tier2DriftBound R jF.val)
    (hHead : Tier2Headroom R (P.g1 gF - jF.val) 1
      (fun c => f64ValRat (betaWs.getD c.val 0#64)) s)
    (heffF : f64IsFinite effGw = true) (heffV : f64ValRat effGw = P.elitistEffWeight gF)
    (hsOF : f64IsFinite sOther = true) (hsONN : 0 ≤ f64ValRat sOther)
    (hsOErr : 0 < P.elitistEffWeight gF →
      (f64ValRat sOther -
        P.elitistOtherL1 gF (fun c => f64ValRat (betaWs.getD c.val 0#64)) jF).abs ≤ R.δ_sg)
    (hrhoF : f64IsFinite rhoJ = true) (hrhoV : f64ValRat rhoJ = P.rho jF)
    (hlpF : f64IsFinite lpJ = true) (hlpV : f64ValRat lpJ = P.lamPos jF)
    (hlnF : f64IsFinite lnJ = true) (hlnV : f64ValRat lnJ = P.lamNeg jF)
    (hloD : decodeLoBound loJ = some (P.lo jF)) (hhiD : decodeHiBound hiJ = some (P.hi jF))
    (hxCol : ∀ i : Fin P.n, f64IsFinite (xCol i) = true ∧ f64ValRat (xCol i) = P.X i jF)
    (hdotF : f64IsFinite dotJ = true)
    (hdotErr :
      (f64ValRat dotJ - dot (P.col jF) (fun i => f64ValRat (rWs.getD i.val 0#64))).abs ≤
        2 * (P.n : Rat) * u64 * finSum (fun i : Fin P.n =>
          (P.X i jF * f64ValRat (rWs.getD i.val 0#64)).abs) + 2 * (P.n : Rat) * eta64) :
    let β : RVec P.p := fun c => f64ValRat (betaWs.getD c.val 0#64)
    let oldB := betaWs.getD jF.val 0#64
    let lj2 := cn2Ws.getD jF.val 0#64
    let a1 := f64Add lj2 rhoJ
    let aJ := f64Add a1 effGw
    let lj2b := f64Mul lj2 oldB
    let cJ := f64Add dotJ lj2b
    let addL1 := f64Mul effGw sOther
    let lpEff := f64Add lpJ addL1
    let lnEff := f64Add lnJ addL1
    let newB := vsolvScalarProxStep cJ aJ lpEff lnEff loJ hiJ
    let diff := f64Sub newB oldB
    let tJ := P.elitistCoordTarget gF β jF
    let β' := setCoord β jF (f64ValRat newB)
    ((UnpackedFloat.add .binary64 (unpackFloat .d lj2) (unpackFloat .d rhoJ)).isNaN = false ∧
     f64IsFinite a1 = true ∧
     (UnpackedFloat.add .binary64 (unpackFloat .d a1) (unpackFloat .d effGw)).isNaN = false ∧
     (UnpackedFloat.mul .binary64 (unpackFloat .d lj2) (unpackFloat .d oldB)).isNaN = false ∧
     f64IsFinite lj2b = true ∧
     (UnpackedFloat.add .binary64 (unpackFloat .d dotJ) (unpackFloat .d lj2b)).isNaN = false ∧
     (UnpackedFloat.mul .binary64 (unpackFloat .d effGw) (unpackFloat .d sOther)).isNaN = false ∧
     f64IsFinite addL1 = true ∧
     (UnpackedFloat.add .binary64 (unpackFloat .d lpJ) (unpackFloat .d addL1)).isNaN = false ∧
     (UnpackedFloat.add .binary64 (unpackFloat .d lnJ) (unpackFloat .d addL1)).isNaN = false) ∧
    ProxInputsOptGood cJ aJ lpEff lnEff loJ hiJ ∧
    f64IsFinite newB = true ∧
    (tJ.abs ≤ R.M_β ∧ loSat (P.lo jF) tJ ∧ hiSat (P.hi jF) tJ ∧
      (f64ValRat newB - tJ).abs ≤ R.ε_blk) ∧
    (∃ s' : Fin P.effNg → Rat,
      (∀ g' : Fin P.effNg, g' ≠ gF → s' g' = s g') ∧
      Tier2Headroom R (P.g1 gF - (jF.val + 1)) 1 β' s' ∧
      P.unifiedObj β' s' ≤ P.unifiedObj β s + R.E_step_blk ∧
      ratSq (f64ValRat newB - β jF) ≤
        (4 / R.ρMin) * (P.unifiedObj β s - P.unifiedObj β' s') +
        (4 / R.ρMin) * R.E_step_blk + 2 * ratSq R.ε_blk) ∧
    ((UnpackedFloat.sub .binary64 (unpackFloat .d newB) (unpackFloat .d oldB)).isNaN = false ∧
     f64IsFinite diff = true ∧
     (f64ValRat diff = 0 ↔ f64ValRat newB = f64ValRat oldB) ∧
     ∀ i : Fin P.n,
       if f64ValRat diff = 0 then
         f64IsFinite (rWs.getD i.val 0#64) = true ∧
         (f64ValRat (rWs.getD i.val 0#64) - P.res β' i).abs ≤ tier2DriftBound R (jF.val + 1)
       else
         f64IsFinite (f64Fma (diff ^^^ ivSignMask) (xCol i) (rWs.getD i.val 0#64)) = true ∧
         (f64ValRat (f64Fma (diff ^^^ ivSignMask) (xCol i) (rWs.getD i.val 0#64)) -
           P.res β' i).abs ≤ tier2DriftBound R (jF.val + 1)) := by
  intro β oldB lj2 a1 aJ lj2b cJ addL1 lpEff lnEff newB diff tJ β'
  have hβBd : ∀ c : Fin P.p, (β c).abs ≤ R.M_β := fun c => tier2Headroom_abs_le hHead c
  have ⟨ha1NN, ha1F, haJNN, haJF, haJLo, haJErr⟩ :=
    elitist_coord_aJ_pure R gF jF hcn2 heffF heffV hrhoF hrhoV
  have ⟨hlj2bNN, hlj2bF, hcJNN, hcJF, hgExAbs, hcJErr, hcJAbs⟩ :=
    elitist_coord_cJ_pure R jF hcn2 hβFin hβBd hrDrift hdotF hdotErr
  have ⟨haddL1NN, haddL1F, hlpEffNN, hlnEffNN,
      ⟨hlpEffF, hlpEffNNv, hlpEffErr⟩, ⟨hlnEffF, hlnEffNNv, hlnEffErr⟩⟩ :=
    elitist_coord_lam_pure R gF jF hβBd heffF heffV hsOF hsONN hsOErr hlpF hlpV hlnF hlnV
  let gEx : Rat := P.corr β jF + P.colSq jF * β jF
  let othEx : Rat := P.elitistOtherL1 gF β jF
  have hgwNN : 0 ≤ P.elitistEffWeight gF := P.elitistEffWeight_nonneg gF
  have hothNN : 0 ≤ othEx :=
    rangeSum_nonneg fun c _ _ => by
      split
      · decide
      · exact rat_abs_nonneg _
  have hρMinb : pow2Z (-50) ≤ R.ρMin := R.hNoOverflow.2.2.2.2.2.2.1
  have hpow := tier2_pow2_bounds R
  have hρ2Pos : 0 < R.ρMin / 2 := rat_div_pos R.hρMinPos (by decide)
  have haJPos : 0 < f64ValRat aJ := r_lt_le hρ2Pos haJLo
  have hρjLo := R.hrhoLo jF
  have holdF : f64IsFinite oldB = true := hβFin jF
  -- 4. Scalar proximal step via `vsolvScalarProxStep_opt_err`
  have hcBd420 : (f64ValRat cJ).abs ≤ pow2Z 420 :=
    r_tr hcJAbs (pow2Z_sum_le_z hpow.2.2.2.2.1 hpow.2.2.2.2.2.2.2.2.2.2.1
      (k := 344) (c := 420) (by decide) (by decide) (by decide))
  have hdivBd800 : (1 + u64) * (f64ValRat cJ).abs / f64ValRat aJ ≤ pow2Z 800 := by
    rw [rat_div_le_iff haJPos]
    have h1 := r_mr r_one_add_u64_le_two (rat_abs_nonneg (f64ValRat cJ))
    have h2 := pow2Z_two_mul_le_z hcBd420 (c := 421) (by decide)
    have hρ2 : pow2Z (-51) ≤ f64ValRat aJ := by
      have h := r_mr hρMinb (rat_div_nonneg (by decide : (0 : Rat) ≤ 1) (by decide : (0 : Rat) < 2))
      have heq : pow2Z (-50) * (1 / 2) = pow2Z (-51) := by
        rw [← pow2Z_neg_one, ← pow2Z_add]; rfl
      rw [heq, r_mul_one_div] at h
      exact r_tr h haJLo
    have h3 := r_ml hρ2 (Rat.le_of_lt (pow2Z_pos 800))
    rw [← pow2Z_add] at h3
    have h4 : pow2Z 421 ≤ pow2Z (800 + -51) := pow2Z_le_of_le (by decide)
    exact r_tr h1 (r_tr h2 (r_tr h4 h3))
  have hdExGeρ : R.ρMin ≤ P.colSq jF + P.rho jF + P.elitistEffWeight gF :=
    r_tr hρjLo (r_tr (r_le_add_l (normSq_nonneg (P.col jF))) (r_le_add_r hgwNN))
  have hdExPos : 0 < P.colSq jF + P.rho jF + P.elitistEffWeight gF := r_lt_le R.hρMinPos hdExGeρ
  have hlpExNN : 0 ≤ P.lamPos jF + P.elitistEffWeight gF * othEx :=
    r_an (P.hlamPos jF) (r_mn hgwNN hothNN)
  have hlnExNN : 0 ≤ P.lamNeg jF + P.elitistEffWeight gF * othEx :=
    r_an (P.hlamNeg jF) (r_mn hgwNN hothNN)
  have hlam2NN : 0 ≤ (P.lamPos jF + P.elitistEffWeight gF * othEx) +
      (P.lamNeg jF + P.elitistEffWeight gF * othEx) := r_an hlpExNN hlnExNN
  have ⟨hProxGood, hnewF, hnewBox, hproxErr⟩ := vsolvScalarProxStep_opt_err
    hcJF haJF hlpEffF hlnEffF hloD hhiD (P.hbox jF) hlpEffNNv hlnEffNNv hlam2NN
    haJPos hdExPos hcJErr haJErr hlpEffErr hlnEffErr hcBd420 hdivBd800
  have htJDef : optClamp (P.lo jF) (P.hi jF)
      (ratSoftAsym (P.lamPos jF + P.elitistEffWeight gF * othEx)
        (P.lamNeg jF + P.elitistEffWeight gF * othEx) gEx /
        (P.colSq jF + P.rho jF + P.elitistEffWeight gF)) = tJ := by
    unfold tJ UnifiedProb.elitistCoordTarget
    dsimp only [gEx, othEx]; congr 3; exact Rat.add_comm _ _
  rw [htJDef] at hproxErr
  have hnewErrElit : (f64ValRat newB - tJ).abs ≤ R.ε_elit := by
    have hsCAbs : (ratSoftAsym (f64ValRat lpEff) (f64ValRat lnEff) (f64ValRat cJ)).abs ≤
        R.M_g + R.δ_c :=
      r_tr (ratSoftAsym_abs_le hlpEffNNv hlnEffNNv) hcJAbs
    have hsExAbs : (ratSoftAsym (P.lamPos jF + P.elitistEffWeight gF * othEx)
        (P.lamNeg jF + P.elitistEffWeight gF * othEx) gEx).abs ≤ R.M_g :=
      r_tr (ratSoftAsym_abs_le hlpExNN hlnExNN) hgExAbs
    have hnum1 : (1 + u64) * u64 * (ratSoftAsym (f64ValRat lpEff) (f64ValRat lnEff)
          (f64ValRat cJ)).abs +
        u64 * (ratSoftAsym (f64ValRat lpEff) (f64ValRat lnEff) (f64ValRat cJ)).abs +
        (R.δ_c + R.δ_lam_elit) ≤
        (2 + u64) * u64 * (R.M_g + R.δ_c) + R.δ_c + R.δ_lam_elit + u64 * (R.M_lam + R.M_w) := by
      have hcoeff : (1 + u64) * u64 * (ratSoftAsym (f64ValRat lpEff) (f64ValRat lnEff)
            (f64ValRat cJ)).abs +
          u64 * (ratSoftAsym (f64ValRat lpEff) (f64ValRat lnEff) (f64ValRat cJ)).abs =
          (2 + u64) * u64 * (ratSoftAsym (f64ValRat lpEff) (f64ValRat lnEff)
            (f64ValRat cJ)).abs := by
        rw [← Rat.add_mul,
          show (1 + u64) * u64 + u64 = (2 + u64) * u64 by
            rw [Rat.add_mul 1 u64, Rat.one_mul,
              show (2 : Rat) = 1 + 1 from (r_ofNat_add (a := 1) (b := 1) (c := 2) rfl).symm,
              Rat.add_mul, Rat.add_mul, Rat.one_mul]; ac_rfl]
      rw [hcoeff]
      have hm := r_ml hsCAbs
        (r_mn (r_an (by decide : (0 : Rat) ≤ 2) (Rat.le_of_lt u64_pos)) (Rat.le_of_lt u64_pos))
      have hlw := r_mn (Rat.le_of_lt u64_pos) (r_an R.hMlam R.hMw)
      have h1 := r_ar (c := R.δ_c + R.δ_lam_elit) hm
      rw [← Rat.add_assoc ((2 + u64) * u64 * (R.M_g + R.δ_c))] at h1
      exact r_tr h1 (r_le_add_r hlw)
    have hinv1 := rat_one_div_le_one_div hρ2Pos haJLo
    have h1a : ((1 + u64) * u64 * (ratSoftAsym (f64ValRat lpEff) (f64ValRat lnEff)
          (f64ValRat cJ)).abs +
        u64 * (ratSoftAsym (f64ValRat lpEff) (f64ValRat lnEff) (f64ValRat cJ)).abs +
        (R.δ_c + R.δ_lam_elit)) / f64ValRat aJ ≤
        ((2 + u64) * u64 * (R.M_g + R.δ_c) + R.δ_c + R.δ_lam_elit + u64 * (R.M_lam + R.M_w)) /
          (R.ρMin / 2) := by
      have hnn : 0 ≤ (1 + u64) * u64 * (ratSoftAsym (f64ValRat lpEff) (f64ValRat lnEff)
            (f64ValRat cJ)).abs +
          u64 * (ratSoftAsym (f64ValRat lpEff) (f64ValRat lnEff) (f64ValRat cJ)).abs +
          (R.δ_c + R.δ_lam_elit) := by
        have hsNN := rat_abs_nonneg (ratSoftAsym (f64ValRat lpEff) (f64ValRat lnEff) (f64ValRat cJ))
        have h1 := r_mn (r_mn (r_an (by decide : (0 : Rat) ≤ 1) (Rat.le_of_lt u64_pos))
          (Rat.le_of_lt u64_pos)) hsNN
        have h2 := r_mn (Rat.le_of_lt u64_pos) hsNN
        exact r_an (r_an h1 h2) (r_an R.δ_c_nonneg R.δ_lam_elit_nonneg)
      have h1 := rat_div_le_div_of_nonneg_right hnum1 haJPos
      have h2 := r_ml hinv1 (r_tr hnn hnum1)
      rw [r_mul_one_div, r_mul_one_div] at h2
      exact r_tr h1 h2
    have hprodDen : (R.ρMin / 2) * R.ρMin ≤ f64ValRat aJ *
        (P.colSq jF + P.rho jF + P.elitistEffWeight gF) :=
      rat_mul_le_mul_nn (Rat.le_of_lt hρ2Pos) (Rat.le_of_lt R.hρMinPos) haJLo hdExGeρ
    have hinv2 := rat_one_div_le_one_div (rat_mul_pos hρ2Pos R.hρMinPos) hprodDen
    have h2a : (ratSoftAsym (P.lamPos jF + P.elitistEffWeight gF * othEx)
          (P.lamNeg jF + P.elitistEffWeight gF * othEx) gEx).abs * R.δ_a_elit /
          (f64ValRat aJ * (P.colSq jF + P.rho jF + P.elitistEffWeight gF)) ≤
        R.M_g * R.δ_a_elit / ((R.ρMin / 2) * R.ρMin) := by
      have hm1 := r_mr hsExAbs R.δ_a_elit_nonneg
      have h1 := rat_div_le_div_of_nonneg_right hm1 (rat_mul_pos haJPos hdExPos)
      have h2 := r_ml hinv2 (r_mn R.M_g_nonneg R.δ_a_elit_nonneg)
      rw [r_mul_one_div, r_mul_one_div] at h2
      exact r_tr h1 h2
    have hsplit : (1 + u64) * u64 * (ratSoftAsym (f64ValRat lpEff) (f64ValRat lnEff)
          (f64ValRat cJ)).abs / f64ValRat aJ +
        u64 * (ratSoftAsym (f64ValRat lpEff) (f64ValRat lnEff) (f64ValRat cJ)).abs / f64ValRat aJ +
        (R.δ_c + R.δ_lam_elit) / f64ValRat aJ =
        ((1 + u64) * u64 * (ratSoftAsym (f64ValRat lpEff) (f64ValRat lnEff) (f64ValRat cJ)).abs +
         u64 * (ratSoftAsym (f64ValRat lpEff) (f64ValRat lnEff) (f64ValRat cJ)).abs +
         (R.δ_c + R.δ_lam_elit)) / f64ValRat aJ := by
      rw [← r_add_div, ← r_add_div]
    unfold Tier2BlockRegime.ε_elit
    rw [hsplit] at hproxErr
    exact r_tr hproxErr (r_ar (r_add_le h1a h2a))
  have hnewErrBlk : (f64ValRat newB - tJ).abs ≤ R.ε_blk := r_tr hnewErrElit (ε_elit_le_ε_blk R)
  -- 5. Exact 1D optimality, sublevel headroom, and quadratic descent!
  have htJBox : loSat (P.lo jF) tJ ∧ hiSat (P.hi jF) tJ := optClamp_sat (P.hbox jF) _
  let βt := setCoord β jF tJ
  have hquad := P.elitist_coord_quadratic_excess gF hkind β s hj0 hj1 hdExPos (hHead.1 jF)
  have hsetId : setCoord β jF (β jF) = β := by
    funext c; unfold setCoord; split
    · next h => subst h; rfl
    · rfl
  rw [hsetId] at hquad
  have hquadρ : P.unifiedObj β s - P.unifiedObj βt s ≥ (R.ρMin / 2) * ratSq (β jF - tJ) := by
    have hm := r_mr (rat_div_le_div_of_nonneg_right hdExGeρ (by decide : (0 : Rat) < 2))
      (ratSq_nonneg (β jF - tJ))
    exact r_tr hm hquad
  have hObjtLe : P.unifiedObj βt s ≤ P.unifiedObj β s :=
    r_le_of_sub_nn (r_tr (r_mn (Rat.le_of_lt hρ2Pos) (ratSq_nonneg (β jF - tJ))) hquadρ)
  have hnbT := normBounds_update_nonSgl P gF hkind hHead.2.1
    (β' := βt) (sg' := P.blockL1 gF βt) (fun c hc => by
      dsimp only [βt]; unfold setCoord
      have hne : c ≠ jF := fun h => by subst h; exact hc ⟨hj0, hj1⟩
      simp only [hne, ↓reduceIte]; rfl)
    (rangeSum_nonneg fun _ _ _ => rat_abs_nonneg _) (P.blockNormSq_le_blockL1_sq gF βt)
  have hHeadT : Tier2Headroom R (P.g1 gF - jF.val) 1 βt
      (fun g' => if g' = gF then P.blockL1 gF βt else s g') := by
    refine ⟨fun c => ?_, hnbT.1, ?_⟩
    · dsimp only [βt]; unfold setCoord; split
      · next h => subst h; exact htJBox
      · exact hHead.1 c
    · rw [hnbT.2]; exact r_tr (r_ar (r_ar hObjtLe)) hHead.2.2
  have htJAbs : tJ.abs ≤ R.M_β := by
    have h := tier2Headroom_abs_le hHeadT jF
    simp only [βt, setCoord, ↓reduceIte] at h; exact h
  have hlip := P.elitist_coord_obj_lipschitz_excess gF hkind
    R.hMX R.hMy R.hMβ R.hMlam R.hMρ R.hMw R.ε_blk_nonneg
    R.hX R.hy R.hlam R.hrhoHi (R.hgwHi gF) hβBd s hj0 hj1 htJAbs hnewErrBlk
  have hLipLeStep : ((P.n : Rat) * ratSq R.M_X + R.M_ρ + R.M_w) / 2 * ratSq R.ε_blk +
      ((P.n : Rat) * R.M_X * (R.M_y + (P.p : Rat) * R.M_X * R.M_β) + R.M_lam + R.M_ρ * R.M_β +
        R.M_w * (P.p : Rat) * R.M_β) * R.ε_blk ≤ R.E_step_blk := by
    unfold Tier2BlockRegime.E_step_blk Tier2BlockRegime.G_1 Tier2BlockRegime.M_r
    have hp1 : (1 : Rat) ≤ (P.p : Rat) := Rat.natCast_le_natCast.mpr P.hp.1
    have hnn := r_mn (r_nn (n := P.n)) (ratSq_nonneg R.M_X)
    have hLge : (P.n : Rat) * ratSq R.M_X ≤ R.L_max := by
      have h1 : (P.n : Rat) * ratSq R.M_X ≤ (P.p : Rat) * ((P.n : Rat) * ratSq R.M_X) := by
        have h := r_mr hp1 hnn; rwa [Rat.one_mul] at h
      have h2 : (P.p : Rat) * ((P.n : Rat) * ratSq R.M_X) ≤
          64 * (P.n : Rat) * (P.p : Rat) * ratSq R.M_X := by
        have h := r_mr (by decide : (1 : Rat) ≤ 64) (r_mn (r_nn (n := P.p)) hnn)
        rw [Rat.one_mul] at h
        rwa [show 64 * ((P.p : Rat) * ((P.n : Rat) * ratSq R.M_X)) =
          64 * (P.n : Rat) * (P.p : Rat) * ratSq R.M_X by ac_rfl] at h
      exact r_tr h1 (r_tr h2 (r_tr (r_le_add_r (r_mn (by decide : (0 : Rat) ≤ 66) r_nn)) R.hLmaxGe))
    have hwge : R.M_w ≤ (P.p : Rat) * R.M_w := by
      have h := r_mr hp1 R.hMw; rwa [Rat.one_mul] at h
    have h2w : R.M_w * (P.p : Rat) * R.M_β ≤ R.M_w * ((P.p : Rat) * R.M_β + 1) := by
      rw [Rat.mul_add, Rat.mul_one, ← Rat.mul_assoc]; exact r_le_add_r R.hMw
    exact r_add_le
      (r_mr (rat_div_le_div_of_nonneg_right (r_add_le (r_ar hLge) hwge) (by decide : (0 : Rat) < 2))
        (ratSq_nonneg R.ε_blk))
      (r_mr (r_al h2w) R.ε_blk_nonneg)
  have hObjDiff : P.unifiedObj β' s - P.unifiedObj βt s ≤ R.E_step_blk :=
    r_tr hlip hLipLeStep
  have hObjStep : P.unifiedObj β' s ≤ P.unifiedObj β s + R.E_step_blk :=
    r_tr (Rat.sub_right_le_iff_le_add.mp hObjDiff)
      (by rw [Rat.add_comm]; exact r_ar hObjtLe)
  let s' : Fin P.effNg → Rat := fun g' => if g' = gF then P.blockL1 gF β' else s g'
  have hnb' := normBounds_update_nonSgl P gF hkind hHead.2.1
    (β' := β') (sg' := P.blockL1 gF β') (fun c hc => by
      dsimp only [β']; unfold setCoord
      have hne : c ≠ jF := fun h => by subst h; exact hc ⟨hj0, hj1⟩
      simp only [hne, ↓reduceIte]; rfl)
    (rangeSum_nonneg fun _ _ _ => rat_abs_nonneg _) (P.blockNormSq_le_blockL1_sq gF β')
  have hObj'Eq : P.unifiedObj β' s' = P.unifiedObj β' s := hnb'.2
  have hHead' : Tier2Headroom R (P.g1 gF - (jF.val + 1)) 1 β' s' := by
    refine ⟨fun c => ?_, hnb'.1, ?_⟩
    · dsimp only [β']; unfold setCoord; split
      · next h => subst h; exact hnewBox
      · exact hHead.1 c
    · rw [hObj'Eq]
      have hcast : ((P.g1 gF - jF.val : Nat) : Rat) =
          ((P.g1 gF - (jF.val + 1) : Nat) : Rat) + 1 := by
        rw [nat_sub_eq_succ_sub_succ hj1, r_natCast_succ]
      have hH := hHead.2.2
      rw [hcast, Rat.add_mul, Rat.one_mul,
        show P.unifiedObj β s +
            (((P.g1 gF - (jF.val + 1) : Nat) : Rat) * R.E_step_blk + R.E_step_blk) =
          (P.unifiedObj β s + R.E_step_blk) +
            ((P.g1 gF - (jF.val + 1) : Nat) : Rat) * R.E_step_blk by ac_rfl] at hH
      exact r_tr (r_ar (r_ar hObjStep)) hH
  have hnewBd : (f64ValRat newB).abs ≤ R.M_β := by
    have h := tier2Headroom_abs_le hHead' jF
    simp only [β', setCoord, ↓reduceIte] at h; exact h
  have hdesc : ratSq (f64ValRat newB - β jF) ≤
      (4 / R.ρMin) * (P.unifiedObj β s - P.unifiedObj β' s') +
      (4 / R.ρMin) * R.E_step_blk + 2 * ratSq R.ε_blk := by
    have h1 : (R.ρMin / 2) * ratSq (β jF - tJ) ≤
        P.unifiedObj β s - P.unifiedObj β' s' + R.E_step_blk := by
      rw [hObj'Eq]
      have hsplit : P.unifiedObj β s - P.unifiedObj βt s =
          (P.unifiedObj β s - P.unifiedObj β' s) + (P.unifiedObj β' s - P.unifiedObj βt s) :=
        (r_sub_add _ _ _).symm
      rw [hsplit] at hquadρ
      exact r_tr hquadρ (r_al hObjDiff)
    have h4ρ : 0 < 4 / R.ρMin := rat_div_pos (by decide) R.hρMinPos
    have h2 := r_ml h1 (Rat.le_of_lt h4ρ)
    have hcancel : (4 / R.ρMin) * ((R.ρMin / 2) * ratSq (β jF - tJ)) = 2 * ratSq (β jF - tJ) := by
      have hρne : R.ρMin ≠ 0 := Rat.ne_of_gt R.hρMinPos
      have h2ne : (2 : Rat) ≠ 0 := by decide
      have h42 : (4 / R.ρMin) * (R.ρMin / 2) = 2 := by
        rw [Rat.div_def (R.ρMin), ← Rat.mul_assoc, r_div_mul_cancel hρne, ← Rat.div_def,
          r_four_eq, Rat.mul_div_cancel h2ne]
      rw [← Rat.mul_assoc, h42]
    rw [hcancel, Rat.mul_add] at h2
    have hsq1 : ratSq (f64ValRat newB - β jF) ≤
        2 * ratSq (f64ValRat newB - tJ) + 2 * ratSq (tJ - β jF) := by
      have h := rat_sq_add_le_two_mul (f64ValRat newB - tJ) (tJ - β jF)
      rwa [r_sub_add] at h
    have hsq2 : ratSq (f64ValRat newB - tJ) ≤ ratSq R.ε_blk :=
      rat_sq_le_sq_of_abs_le (by rw [rat_abs_of_nn R.ε_blk_nonneg]; exact hnewErrBlk)
    have hsym : ratSq (tJ - β jF) = ratSq (β jF - tJ) := by
      unfold ratSq; rw [← r_neg_sub (β jF) tJ, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
    rw [hsym, Rat.add_comm] at hsq1
    exact r_tr hsq1 (r_add_le h2 (r_ml hsq2 (by decide : (0 : Rat) ≤ 2)))
  have hax := tier2_axpy_drift_step R jF hβBd holdF rfl hnewF hnewBd hrFin hrDrift hxCol
  refine ⟨⟨ha1NN, ha1F, haJNN, hlj2bNN, hlj2bF, hcJNN, haddL1NN, haddL1F, hlpEffNN, hlnEffNN⟩,
    hProxGood, hnewF, ⟨htJAbs, htJBox.1, htJBox.2, hnewErrBlk⟩,
    ⟨s', fun g' hg' => ite_eq_right hg', hHead', hObj'Eq ▸ hObjStep, hdesc⟩, hax⟩

/-! ## 3. Closing Loop 2 into `Tier2GroupStepOk` -/

/-- Bridges the completed Elitist Loop 2 state (`j = g1`) directly into `Tier2GroupStepOk`. -/
public theorem elitist_loop2_finish_pure {P : UnifiedProb} (R : Tier2BlockRegime P)
    (gF : Fin P.effNg)
    (hkind : P.gKind gF = .bwen ∨ P.gKind gF = .elitist ∨ P.gWeight gF = 0)
    {βInit βEnd wBlk : RVec P.p} {sInit sEnd : Fin P.effNg → Rat}
    {hat : Fin P.p → RVec P.p}
    (hsInit : P.NormBounds βInit sInit)
    (hLoc : ∀ c : Fin P.p, ¬(P.g0 gF ≤ c.val ∧ c.val < P.g1 gF) → βEnd c = βInit c)
    (hHeadEnd : Tier2Headroom R 0 1 βEnd sEnd)
    (hsEndEq : ∀ g' : Fin P.effNg, g' ≠ gF → sEnd g' = sInit g')
    (hwProps : ∀ c : Fin P.p, P.g0 gF ≤ c.val → c.val < P.g1 gF →
      (wBlk c).abs ≤ R.M_β ∧ loSat (P.lo c) (wBlk c) ∧ hiSat (P.hi c) (wBlk c) ∧
      (βEnd c - wBlk c).abs ≤ R.ε_blk)
    (hHatAgree : ∀ (j c : Fin P.p), P.g0 gF ≤ j.val → j.val < P.g1 gF →
      (c.val < j.val → hat j c = βEnd c) ∧
      (c = j → hat j c = wBlk j) ∧
      (j.val < c.val → hat j c = βInit c))
    (hHatSub : ∀ (j : Fin P.p) (z : Rat), P.g0 gF ≤ j.val → j.val < P.g1 gF →
      loSat (P.lo j) z ∧ hiSat (P.hi j) z →
      P.penCoord j z - P.penCoord j (wBlk j) +
        P.elitistEffWeight gF * P.blockL1 gF (hat j) * (z.abs - (wBlk j).abs) ≥
      P.corr (hat j) j * (z - wBlk j) + (P.rho j / 2) * ratSq (z - wBlk j))
    (hObjEnd : P.unifiedObj βEnd sEnd ≤
      P.unifiedObj βInit sInit + ((P.g1 gF - P.g0 gF : Nat) : Rat) * R.E_step_blk)
    (hDescEnd : P.blockNormSq gF (vecSub βEnd βInit) ≤
      (4 / R.ρMin) * (P.unifiedObj βInit sInit - P.unifiedObj βEnd sEnd) +
      ((P.g1 gF - P.g0 gF : Nat) : Rat) * ((4 / R.ρMin) * R.E_step_blk + 2 * ratSq R.ε_blk)) :
    ∃ (s' : Fin P.effNg → Rat) (sw_g : Rat),
      P.NormBounds βEnd s' ∧
      (∀ g' : Fin P.effNg, g' ≠ gF → s' g' = sInit g') ∧
      (0 ≤ sw_g ∧ P.blockNormSq gF wBlk ≤ ratSq sw_g) ∧
      (∀ c : Fin P.p, P.g0 gF ≤ c.val → c.val < P.g1 gF →
        (wBlk c).abs ≤ R.M_β ∧ loSat (P.lo c) (wBlk c) ∧ hiSat (P.hi c) (wBlk c) ∧
        (βEnd c - wBlk c).abs ≤ R.ε_blk) ∧
      (P.gKind gF = .groupSgl →
        s' gF - sw_g ≤ rangeSum (P.g0 gF) (P.g1 gF) (fun j => (βEnd j - wBlk j).abs)) ∧
      P.unifiedObj βEnd s' ≤
        P.unifiedObj βInit sInit + ((P.g1 gF - P.g0 gF : Nat) : Rat) * R.E_step_blk +
        2 * R.M_w * (R.T0_sgl / pow2Nat 100) ∧
      P.blockNormSq gF (vecSub βEnd βInit) ≤
        (4 / R.ρMin) * (P.unifiedObj βInit sInit - P.unifiedObj βEnd s') +
        ((P.g1 gF - P.g0 gF : Nat) : Rat) * ((4 / R.ρMin) * R.E_step_blk + 2 * ratSq R.ε_blk) +
        (4 / R.ρMin) * (2 * R.M_w * (R.T0_sgl / pow2Nat 100)) ∧
      ∀ (β0 βFinal w : RVec P.p) (βstar : RVec P.p) (sStar : Fin P.effNg → Rat),
        (∀ c : Fin P.p, c.val < P.g0 gF → βInit c = βFinal c) →
        (∀ c : Fin P.p, P.g0 gF ≤ c.val → βInit c = β0 c) →
        (∀ c : Fin P.p, P.g0 gF ≤ c.val → c.val < P.g1 gF →
          βFinal c = βEnd c ∧ w c = wBlk c) →
        P.BoxFeas βstar → P.NormBounds βstar sStar →
        let D_cyc := normSq (vecSub βFinal β0)
        let Δ2 := normSq (vecSub βFinal w)
        let sz : Rat := ((P.g1 gF - P.g0 gF : Nat) : Rat)
        P.blockPen gF βstar (sStar gF) - P.blockPen gF w sw_g -
          rangeSum (P.g0 gF) (P.g1 gF) (fun j => P.corr w j * (βstar j - w j)) ≥
          -(1 / (2 * R.ρMin)) *
            (4 * sz * (ratSq R.L_corr + (P.p : Rat) * ratSq R.M_w) * (D_cyc + 2 * Δ2) +
             4 * ratSq R.L_max *
               (P.blockNormSq gF (vecSub βEnd βInit) + 2 * P.blockNormSq gF (vecSub βFinal w))) -
            2 * R.M_w * (R.T0_sgl / pow2Nat 100) := by
  let sw_g : Rat := P.blockL1 gF wBlk
  have hswNN : 0 ≤ sw_g := rangeSum_nonneg fun _ _ _ => rat_abs_nonneg _
  have hswBd : P.blockNormSq gF wBlk ≤ ratSq sw_g := P.blockNormSq_le_blockL1_sq gF wBlk
  let sg' : Rat := sw_g + P.blockL1 gF (vecSub βEnd wBlk)
  have hsg'NN : 0 ≤ sg' :=
    r_an hswNN (rangeSum_nonneg (fun _ _ _ => rat_abs_nonneg _))
  have hsg'Bd : P.blockNormSq gF βEnd ≤ ratSq sg' := by
    have hswAll : P.NormBounds wBlk (fun g' => if g' = gF then sw_g else P.blockL1 g' wBlk) := by
      intro g'; by_cases he : g' = gF
      · subst he; simp only [↓reduceIte]; exact ⟨hswNN, hswBd⟩
      · simp only [he, ↓reduceIte]
        exact ⟨rangeSum_nonneg fun _ _ _ => rat_abs_nonneg _, P.blockNormSq_le_blockL1_sq g' wBlk⟩
    have hadd := P.normBounds_add_l1 hswAll βEnd gF
    simp only [↓reduceIte] at hadd; exact hadd.2
  let s' : Fin P.effNg → Rat := fun g' => if g' = gF then sg' else sInit g'
  have hnb' := normBounds_update_nonSgl P gF hkind hsInit hLoc hsg'NN hsg'Bd
  have hObjEq : P.unifiedObj βEnd s' = P.unifiedObj βEnd sEnd := by
    have h1 := normBounds_update_nonSgl P gF hkind hHeadEnd.2.1
      (β' := βEnd) (fun _ _ => rfl) hsg'NN hsg'Bd
    have hsEq : (fun g' => if g' = gF then sg' else sEnd g') = s' := by
      funext g'; dsimp only [s']; by_cases he : g' = gF
      · simp only [he, ↓reduceIte]
      · simp only [he, ↓reduceIte, hsEndEq g' he]
    rw [← hsEq]; exact h1.2
  have hslackNN : 0 ≤ 2 * R.M_w * (R.T0_sgl / pow2Nat 100) :=
    r_mn (r_mn (by decide : (0 : Rat) ≤ 2) R.hMw)
      (rat_div_nonneg (Rat.le_of_lt R.T0_sgl_pos) (pow2Nat_pos 100))
  have hslack4 : 0 ≤ (4 / R.ρMin) * (2 * R.M_w * (R.T0_sgl / pow2Nat 100)) :=
    r_mn (rat_div_nonneg (by decide : (0 : Rat) ≤ 4) R.hρMinPos) hslackNN
  refine ⟨s', sw_g, hnb'.1, fun g' hg' => ite_eq_right hg', ⟨hswNN, hswBd⟩, hwProps,
    fun _ => by
      dsimp only [s', sg']; simp only [↓reduceIte]
      rw [Rat.add_comm, r_add_sub_cancel]; exact Rat.le_refl,
    by rw [hObjEq]; exact r_tr hObjEnd (r_le_add_r hslackNN),
    by rw [hObjEq]; exact r_tr hDescEnd (r_le_add_r hslack4), ?_⟩
  intro β0 βFinal w βstar sStar hPre hPost hBlk hstar _
  have hgwLe : P.elitistEffWeight gF ≤ R.M_w := by
    unfold UnifiedProb.elitistEffWeight; split
    · exact R.hMw
    · exact R.hgwHi gF
  have hHatDist : ∀ j : Fin P.p, P.g0 gF ≤ j.val → j.val < P.g1 gF →
      normSq (vecSub βFinal (hat j)) ≤ ratSq (βFinal j - w j) + normSq (vecSub βFinal β0) := by
    intro j hj0 hj1
    unfold normSq
    have hsplit : finSum (fun c : Fin P.p => ratSq (vecSub βFinal (hat j) c)) =
        finSum (fun c : Fin P.p =>
          (if c = j then ratSq (βFinal j - w j) else 0) +
          (if c = j then 0 else ratSq (vecSub βFinal (hat j) c))) :=
      finSum_congr fun c => by
        by_cases hc : c = j
        · subst hc
          have h1 := (hHatAgree c c hj0 hj1).2.1 rfl
          have h2 := (hBlk c hj0 hj1).2
          simp only [↓reduceIte, vecSub, h1, h2]; exact (Rat.add_zero _).symm
        · simp only [hc, ↓reduceIte]; exact (Rat.zero_add _).symm
    rw [hsplit, finSum_add, finSum_ite_eq]
    have hrest : finSum (fun c : Fin P.p =>
          if c = j then 0 else ratSq (vecSub βFinal (hat j) c)) ≤
        finSum (fun c : Fin P.p => ratSq (vecSub βFinal β0 c)) := by
      refine finSum_le fun c => ?_
      by_cases hc : c = j
      · simp only [hc, ↓reduceIte]; exact ratSq_nonneg _
      · simp only [hc, ↓reduceIte]
        have hne : c.val ≠ j.val := fun h => hc (Fin.ext h)
        by_cases hlt : c.val < j.val
        · have h1 := (hHatAgree j c hj0 hj1).1 hlt
          have h2 : βEnd c = βFinal c := by
            by_cases hc0 : c.val < P.g0 gF
            · rw [hLoc c (fun h => Nat.not_le.mpr hc0 h.1), hPre c hc0]
            · exact ((hBlk c (Nat.le_of_not_lt hc0) (Nat.lt_trans hlt hj1)).1).symm
          unfold vecSub; rw [h1, h2, Rat.sub_self]
          have hz : ratSq (0 : Rat) = 0 := Rat.mul_zero 0
          rw [hz]; exact ratSq_nonneg _
        · have hgt : j.val < c.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hne)
          have h1 := (hHatAgree j c hj0 hj1).2.2 hgt
          have h2 := hPost c (Nat.le_of_lt (Nat.lt_of_le_of_lt hj0 hgt))
          unfold vecSub; rw [h1, h2]; exact Rat.le_refl
    exact r_al hrest
  have hSubW : ∀ (j : Fin P.p) (z : Rat), P.g0 gF ≤ j.val → j.val < P.g1 gF →
      loSat (P.lo j) z ∧ hiSat (P.hi j) z →
      P.penCoord j z - P.penCoord j (w j) +
        P.elitistEffWeight gF * P.blockL1 gF (hat j) * (z.abs - (w j).abs) ≥
      P.corr (hat j) j * (z - w j) + (P.rho j / 2) * ratSq (z - w j) := by
    intro j z hj0 hj1 hz
    rw [(hBlk j hj0 hj1).2]; exact hHatSub j z hj0 hj1 hz
  have hlow := P.elitist_block_subgrad_lower gF hkind R.hρMinPos R.hrhoLo R.hLip hgwLe
    (sw_g := sw_g) (sStar := sStar) hat hHatDist hSubW hstar
  have hlocNN : 0 ≤ (1 / (2 * R.ρMin)) * (4 * ratSq R.L_max *
      (P.blockNormSq gF (vecSub βEnd βInit) + 2 * P.blockNormSq gF (vecSub βFinal w))) := by
    have h1 := rat_div_nonneg (by decide : (0 : Rat) ≤ 1)
      (rat_mul_pos (by decide : (0 : Rat) < 2) R.hρMinPos)
    have h2 := r_mn (by decide : (0 : Rat) ≤ 4) (ratSq_nonneg R.L_max)
    have h3 : 0 ≤ P.blockNormSq gF (vecSub βEnd βInit) +
        2 * P.blockNormSq gF (vecSub βFinal w) := by
      have ha := rangeSum_nonneg (g0 := P.g0 gF) (g1 := P.g1 gF)
        (f := fun j => ratSq (vecSub βEnd βInit j)) (fun _ _ _ => ratSq_nonneg _)
      have hb := rangeSum_nonneg (g0 := P.g0 gF) (g1 := P.g1 gF)
        (f := fun j => ratSq (vecSub βFinal w j)) (fun _ _ _ => ratSq_nonneg _)
      unfold UnifiedProb.blockNormSq
      exact r_an ha (r_mn (by decide : (0 : Rat) ≤ 2) hb)
    exact r_mn h1 (r_mn h2 h3)
  have hstep : -(1 / (2 * R.ρMin)) *
        (4 * ((P.g1 gF - P.g0 gF : Nat) : Rat) *
            (ratSq R.L_corr + (P.p : Rat) * ratSq R.M_w) *
            (normSq (vecSub βFinal β0) + 2 * normSq (vecSub βFinal w)) +
          4 * ratSq R.L_max *
            (P.blockNormSq gF (vecSub βEnd βInit) + 2 * P.blockNormSq gF (vecSub βFinal w))) -
        2 * R.M_w * (R.T0_sgl / pow2Nat 100) ≤
      -(1 / (2 * R.ρMin)) *
        (4 * ((P.g1 gF - P.g0 gF : Nat) : Rat) *
            (ratSq R.L_corr + (P.p : Rat) * ratSq R.M_w) *
            (normSq (vecSub βFinal β0) + 2 * normSq (vecSub βFinal w))) := by
    rw [Rat.neg_mul, Rat.mul_add, Rat.neg_add, ← Rat.neg_mul]
    exact r_tr (r_sub_le (r_al (r_neg_le_zero hlocNN)) hslackNN)
      (by rw [Rat.add_zero, r_sub_zero]; exact Rat.le_refl)
  exact r_tr hstep hlow

end LeanQbe.T.Examples.NumOpt.Proofs.Solver.Tier2ElitistMath
