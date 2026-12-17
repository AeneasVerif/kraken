/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core
public import LeanQbe.T.Examples.Clipper2.Ref.CoreArith
public import LeanQbe.T.Examples.Clipper2.Ref.CoreRobust
import LeanQbe.T.Examples.Clipper2.Proofs.MicroKit
import LeanQbe.T.Examples.Clipper2.Proofs.CoreMath
import LeanQbe.T.Examples.Clipper2.Proofs.CoreArithMath

/-!
  LeanQbe.T.Examples.Clipper2.Proofs.CoreShewchukMath: Constructive `IsIEEE64Nearest`,
  Knuth 6-op `TwoSum`/`TwoDiff`, and FMA `TwoProdFMA` error-free transformation proofs.
  Pure Lean 4 (`Init` only), zero `sorry`s, zero `omega`, zero `grind`, zero extra axioms.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048

namespace LeanQbe.T.Examples.Clipper2.Proofs

open LeanQbe.T.Examples.Clipper2.Ref

public section

theorem r_zero_lt_one : (0 : Rat) < 1 := Rat.natCast_pos.mpr Nat.zero_lt_one
private theorem r_natCast_lt {m n : Nat} (h : m < n) : (m : Rat) < (n : Rat) := by
  rw [← Rat.intCast_natCast, ← Rat.intCast_natCast]
  exact Rat.intCast_lt_intCast.mpr (Int.ofNat_lt.mpr h)
theorem r_lt_of_le_ne {a b : Rat} (h1 : a ≤ b) (h2 : a ≠ b) : a < b :=
  Rat.not_le.mp fun h => h2 (Rat.le_antisymm h1 h)
private theorem r_neg_pos {a : Rat} (h : a < 0) : 0 < -a := by
  have h1 := Rat.neg_lt_neg h; rwa [Rat.neg_zero] at h1
private theorem r_neg_neg {a : Rat} (h : 0 < a) : -a < 0 := by
  have h1 := Rat.neg_lt_neg h; rwa [Rat.neg_zero] at h1
theorem r_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
private theorem r_sub_add_cancel (a b : Rat) : a - b + b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
private theorem r_sub_add_sub (a b c : Rat) : (a - b) + (b - c) = a - c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc, ← Rat.add_assoc (-b) b,
      Rat.neg_add_cancel, Rat.zero_add, ← Rat.sub_eq_add_neg]
theorem r_div_pos {a b : Rat} (ha : (0 : Rat) < a) (hb : (0 : Rat) < b) :
    (0 : Rat) < a / b := by rw [Rat.div_def]; exact Rat.mul_pos ha (Rat.inv_pos.mpr hb)
private theorem r_div_nonneg {a b : Rat} (ha : (0 : Rat) ≤ a) (hb : (0 : Rat) < b) :
    (0 : Rat) ≤ a / b := by
  rw [Rat.div_def]; exact Rat.mul_nonneg ha (Rat.le_of_lt (Rat.inv_pos.mpr hb))
private theorem r_div_le_iff {a b c : Rat} (hc : (0 : Rat) < c) : a / c ≤ b ↔ a ≤ b * c := by
  have hne := rat_ne_zero_of_pos hc
  exact ⟨fun h => by have hm := rat_mul_le_mul_of_nonneg_right h (Rat.le_of_lt hc)
                     rwa [Rat.div_mul_cancel hne] at hm,
         fun h => by
           have hm := rat_mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.inv_pos.mpr hc))
           rwa [Rat.mul_assoc, Rat.mul_inv_cancel _ hne, Rat.mul_one, ← Rat.div_def] at hm⟩
private theorem r_pow2_ne_zero (k : Nat) : ((2^k : Nat) : Rat) ≠ 0 :=
  rat_ne_zero_of_pos (rat_pow2_pos k)
theorem r_pow2_le_f64Max (k : Nat) (hk : k ≤ 1023) :
    ((2^k : Nat) : Rat) ≤ f64MaxFinite := by
  unfold f64MaxFinite; rw [← Rat.natCast_mul]; apply rat_natCast_le
  have h2 : (2 : Nat)^1023 ≤ (2^53 - 1) * (2 : Nat)^971 := by
    rw [show (2 : Nat)^1023 = (2 : Nat)^52 * (2 : Nat)^971 from Nat.pow_add 2 52 971]
    exact Nat.mul_le_mul_right ((2 : Nat)^971) (by decide)
  exact Nat.le_trans (Nat.pow_le_pow_right Nat.zero_lt_two hk) h2
private theorem i_lt_of_le_ne' {a b : Int} (h1 : a ≤ b) (h2 : a ≠ b) : a < b :=
  (Int.lt_or_eq_of_le h1).elim id (fun e => absurd e h2)
private theorem r_div_le_int' {a b c : Int} (hb : 0 < b) (h : a ≤ c * b) :
    (a : Rat) / (b : Rat) ≤ (c : Rat) := by
  rw [r_div_le_iff (Rat.intCast_pos.mpr hb), ← Rat.intCast_mul]; exact Rat.intCast_le_intCast.mpr h
private theorem r_lt_iff_int {a b c d : Int} (hb : 0 < b) (hd : 0 < d) :
    (a : Rat) / (b : Rat) < (c : Rat) / (d : Rat) ↔ a * d < c * b := by
  rw [← Rat.not_le, ← Int.not_le, rat_le_iff_int' hd hb]
private theorem r_add_eq {a b c : Int} (h : a + b = c) : (a : Rat) + (b : Rat) = (c : Rat) := by
  rw [← Rat.intCast_add, h]
private theorem r_mul_eq {a b c : Int} (h : a * b = c) : (a : Rat) * (b : Rat) = (c : Rat) := by
  rw [← Rat.intCast_mul, h]
private theorem r_div_mul_div (a b : Rat) :
    (1 : Rat) / a * ((1 : Rat) / b) = (1 : Rat) / (a * b) := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul, Rat.one_mul,
      Rat.inv_mul_rev, Rat.mul_comm]
theorem r_one_sub_half : (1 : Rat) - (1 : Rat) / 2 = (1 : Rat) / 2 := by
  rw [Rat.sub_eq_add_neg]; apply Rat.add_right_cancel (c := (1 : Rat) / 2)
  rw [Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero, Rat.div_def, ← Rat.add_mul,
      show (1 : Rat) + 1 = 2 from r_add_eq (a := 1) (b := 1) (c := 2) rfl,
      Rat.mul_inv_cancel (2 : Rat) (by decide)]

/-! ## 4. `IsIEEE64Nearest` Core Properties & Constructive Witness -/

theorem pow2Int_pos (e : Int) : (0 : Rat) < pow2Int e := by
  unfold pow2Int; by_cases h : e ≥ 0
  · rw [ite_eq_left h]; exact rat_pow2_pos _
  · rw [ite_eq_right h]; exact r_div_pos r_zero_lt_one (rat_pow2_pos _)
private theorem pow2Int_ne (e : Int) : pow2Int e ≠ 0 := rat_ne_zero_of_pos (pow2Int_pos e)
private theorem i_toNat_add {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b).toNat = a.toNat + b.toNat := by
  apply Int.ofNat.inj; change ((a + b).toNat : Int) = ((a.toNat + b.toNat : Nat) : Int)
  rw [Int.natCast_add, Int.toNat_of_nonneg (Int.add_nonneg ha hb),
      Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb]
theorem pow2Int_add_pn {a b : Int} (ha : a ≥ 0) (hb : ¬ b ≥ 0) :
    pow2Int (a + b) = pow2Int a * pow2Int b := by
  unfold pow2Int; have hbn : 0 ≤ -b := Int.neg_nonneg_of_nonpos (Int.le_of_lt (Int.not_le.mp hb))
  by_cases hab : a + b ≥ 0
  · rw [ite_eq_left ha, ite_eq_right hb, ite_eq_left hab]
    have haEq : a.toNat = (a + b).toNat + (-b).toNat := by
      rw [← i_toNat_add hab hbn, Int.add_assoc, Int.add_right_neg, Int.add_zero]
    rw [haEq, Nat.pow_add, Rat.natCast_mul, Rat.div_def, Rat.one_mul, Rat.mul_assoc,
        Rat.mul_inv_cancel _ (r_pow2_ne_zero _), Rat.mul_one]
  · have habn : 0 ≤ -(a + b) := Int.neg_nonneg_of_nonpos (Int.le_of_lt (Int.not_le.mp hab))
    rw [ite_eq_left ha, ite_eq_right hb, ite_eq_right hab]
    have hbEq : (-b).toNat = (-(a + b)).toNat + a.toNat := by
      rw [← i_toNat_add habn ha, Int.neg_add, Int.add_assoc, Int.add_comm (-b),
          ← Int.add_assoc, Int.add_left_neg, Int.zero_add]
    rw [hbEq, Nat.pow_add, Rat.natCast_mul, Rat.div_def (1 : Rat) (_ * _), Rat.one_mul,
        Rat.inv_mul_rev, ← Rat.mul_assoc, Rat.mul_inv_cancel _ (r_pow2_ne_zero _), Rat.one_mul,
        Rat.div_def (1 : Rat), Rat.one_mul]
theorem pow2Int_add (a b : Int) : pow2Int (a + b) = pow2Int a * pow2Int b := by
  by_cases ha : a ≥ 0 <;> by_cases hb : b ≥ 0
  · unfold pow2Int; rw [ite_eq_left ha, ite_eq_left hb, ite_eq_left (Int.add_nonneg ha hb),
        i_toNat_add ha hb, Nat.pow_add, Rat.natCast_mul]
  · exact pow2Int_add_pn ha hb
  · rw [Int.add_comm, Rat.mul_comm]; exact pow2Int_add_pn hb ha
  · unfold pow2Int
    have han : 0 ≤ -a := Int.neg_nonneg_of_nonpos (Int.le_of_lt (Int.not_le.mp ha))
    have hbn : 0 ≤ -b := Int.neg_nonneg_of_nonpos (Int.le_of_lt (Int.not_le.mp hb))
    have hab : ¬ (a + b ≥ 0) :=
      Int.not_le.mpr (Int.add_lt_add (Int.not_le.mp ha) (Int.not_le.mp hb))
    rw [ite_eq_right ha, ite_eq_right hb, ite_eq_right hab,
        show (-(a + b)).toNat = (-a).toNat + (-b).toNat by rw [Int.neg_add, i_toNat_add han hbn],
        Nat.pow_add, Rat.natCast_mul, r_div_mul_div]
private theorem pow2Int_mul_natPow (e : Int) (k : Nat) :
    ((2^k : Int) : Rat) * pow2Int e = pow2Int (e + k) := by
  rw [pow2Int_add, Rat.mul_comm]; unfold pow2Int
  rw [ite_eq_left (Int.natCast_nonneg k), Int.toNat_natCast, ← i_cast_pow2 k]; rfl
private theorem pow2Int_mul_52 (e : Int) : ((2^52 : Int) : Rat) * pow2Int e = pow2Int (e + 52) :=
  pow2Int_mul_natPow e 52
private theorem pow2Int_mul_53 (e : Int) : ((2^53 : Int) : Rat) * pow2Int e = pow2Int (e + 53) :=
  pow2Int_mul_natPow e 53
private theorem pow2Int_double (e : Int) : (2 : Rat) * pow2Int e = pow2Int (e + 1) :=
  pow2Int_mul_natPow e 1
private theorem pow2Int_half (e : Int) : (1 : Rat) / 2 * pow2Int e = pow2Int (e - 1) := by
  rw [Int.sub_eq_add_neg, pow2Int_add, Rat.mul_comm,
      show pow2Int (-1) = (1 : Rat) / 2 by unfold pow2Int; rw [ite_eq_right (by decide)]; rfl]
theorem pow2Int_mono {a b : Int} (h : a ≤ b) : pow2Int a ≤ pow2Int b := by
  rw [show b = a + (b - a) by rw [Int.add_comm, Int.sub_add_cancel], pow2Int_add]
  have hge1 : (1 : Rat) ≤ pow2Int (b - a) := by
    unfold pow2Int; rw [ite_eq_left (Int.sub_nonneg.mpr h)]
    exact rat_natCast_le (Nat.two_pow_pos _)
  simpa [Rat.mul_one] using rat_mul_le_mul_of_nonneg_left hge1 (Rat.le_of_lt (pow2Int_pos a))
private theorem pow2Int_lt_of_lt {a b : Int} (h : a < b) : pow2Int a < pow2Int b := by
  have h1 : pow2Int a < (2 : Rat) * pow2Int a := by
    rw [show (2 : Rat) = 1 + 1 from (r_add_eq (a := 1) (b := 1) (c := 2) rfl).symm,
        Rat.add_mul, Rat.one_mul]
    simpa [Rat.add_zero] using Rat.add_lt_add_left.mpr (pow2Int_pos a)
  rw [pow2Int_double] at h1
  exact rat_lt_of_lt_of_le h1 (pow2Int_mono (Int.lt_iff_add_one_le.mp h))

private theorem b64ExpLoop_bounds (q : Rat) (n : Nat) :
    -1074 ≤ b64ExpLoop q n ∧ b64ExpLoop q n ≤ (n : Int) - 1074 ∧
    (b64ExpLoop q n > -1074 → pow2Int (b64ExpLoop q n + 52) ≤ q) ∧
    (q < pow2Int ((n : Int) - 1074 + 53) → q < pow2Int (b64ExpLoop q n + 53)) := by
  induction n with
  | zero =>
    unfold b64ExpLoop
    exact ⟨Int.le_refl _, by decide, fun h => absurd h (Int.lt_irrefl _), fun h => by simpa using h⟩
  | succ k ih =>
    unfold b64ExpLoop
    have h1 : (-1074 : Int) ≤ (k + 1 : Int) - 1074 := by
      have h2 := Int.add_le_add_right
        (Int.add_nonneg (Int.natCast_nonneg k) (by decide : (0 : Int) ≤ 1)) (-1074 : Int)
      rwa [Int.zero_add, ← Int.sub_eq_add_neg] at h2
    by_cases h : pow2Int (((k + 1 : Int) - 1074) + 52) ≤ q
    · rw [ite_eq_left h]
      exact ⟨h1, Int.le_refl _, fun _ => h, fun hlt => by simpa [Int.natCast_add] using hlt⟩
    · rw [ite_eq_right h]
      have heqE : ((k + 1 : Int) - 1074) + 52 = (k : Int) - 1074 + 53 := by
        rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc (k : Int) 1 (-1074),
            Int.add_comm 1 (-1074), ← Int.add_assoc (k : Int), Int.add_assoc]; rfl
      have hle_succ : (k : Int) - 1074 ≤ ((k + 1 : Nat) : Int) - 1074 := by
        rw [Int.natCast_add, Int.natCast_one, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
        exact Int.add_le_add_right (Int.le_of_lt (Int.lt_succ _)) _
      exact ⟨ih.1, Int.le_trans ih.2.1 hle_succ, ih.2.2.1,
             fun _ => ih.2.2.2 (by rw [heqE] at h; exact Rat.not_le.mp h)⟩

private theorem b64ExpLoop_mono {q1 q2 : Rat} (h : q1 ≤ q2) (n : Nat) :
    b64ExpLoop q1 n ≤ b64ExpLoop q2 n := by
  induction n with
  | zero => exact Int.le_refl _
  | succ k ih =>
    unfold b64ExpLoop
    by_cases h1 : pow2Int (((k + 1 : Int) - 1074) + 52) ≤ q1
    · rw [ite_eq_left h1, ite_eq_left (Rat.le_trans h1 h)]; exact Int.le_refl _
    · by_cases h2 : pow2Int (((k + 1 : Int) - 1074) + 52) ≤ q2
      · rw [ite_eq_right h1, ite_eq_left h2]
        exact Int.le_trans (b64ExpLoop_bounds q1 k).2.1 (by
          rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg]
          exact Int.add_le_add_right (Int.le_of_lt (Int.lt_succ _)) _)
      · rw [ite_eq_right h1, ite_eq_right h2]; exact ih

private theorem b64ExpLoop_zero (n : Nat) : b64ExpLoop 0 n = -1074 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold b64ExpLoop; rw [ite_eq_right (Rat.not_le.mpr (pow2Int_pos _))]; exact ih

private theorem f64Max_lt_pow1024 : f64MaxFinite < pow2Int ((2045 : Int) - 1074 + 53) := by
  rw [show pow2Int ((2045 : Int) - 1074 + 53) = ((2^1024 : Nat) : Rat) by unfold pow2Int; rfl]
  unfold f64MaxFinite; rw [← Rat.natCast_mul]; apply r_natCast_lt
  rw [show (2^1024 : Nat) = 2^53 * 2^971 by rw [← Nat.pow_add]]
  exact Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos _)

private theorem b64Exp_eq_loop (q : Rat) : b64Exp q = b64ExpLoop (ratAbs q) 2045 := by
  unfold b64Exp; by_cases hz : (q == 0) = true
  · rw [ite_eq_left hz, beq_iff_eq.mp hz, ratAbs_of_nonneg Rat.le_refl, b64ExpLoop_zero]
  · rw [ite_eq_right hz]

theorem b64Exp_bounds {q : Rat} (hfin : ratAbs q ≤ f64MaxFinite) :
    -1074 ≤ b64Exp q ∧ b64Exp q ≤ 971 ∧
    (b64Exp q > -1074 → pow2Int (b64Exp q + 52) ≤ ratAbs q) ∧
    ratAbs q < pow2Int (b64Exp q + 53) := by
  rw [b64Exp_eq_loop]
  have ⟨h1, h2, h3, h4⟩ := b64ExpLoop_bounds (ratAbs q) 2045
  exact ⟨h1, h2, h3, h4 (rat_lt_of_le_of_lt hfin f64Max_lt_pow1024)⟩

private theorem b64Exp_mono {q1 q2 : Rat} (h : ratAbs q1 ≤ ratAbs q2) :
    b64Exp q1 ≤ b64Exp q2 := by
  rw [b64Exp_eq_loop, b64Exp_eq_loop]; exact b64ExpLoop_mono h 2045

private theorem pow2Int_ite (m e : Int) :
    (m : Rat) * pow2Int e =
      if e ≥ 0 then (m : Rat) * ((2^e.toNat : Nat) : Rat)
      else (m : Rat) / ((2^(-e).toNat : Nat) : Rat) := by
  unfold pow2Int; by_cases h : e ≥ 0
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, Rat.div_def, Rat.div_def, Rat.one_mul]

private theorem b64_as_mult {v : Rat} (hb : IsBinary64Val v) :
    ∃ m e : Int, m.natAbs < 2^53 ∧ -1074 ≤ e ∧ e ≤ 971 ∧ v = (m : Rat) * pow2Int e := by
  rcases hb with ⟨m, e, hm, h1, h2, hv⟩
  exact ⟨m, e, hm, h1, h2, hv.trans (pow2Int_ite m e).symm⟩

private theorem isBinary64_of_mult {m e : Int} (hm : m.natAbs ≤ 2^53)
    (he1 : -1074 ≤ e) (he2 : e ≤ 970) : IsBinary64Val ((m : Rat) * pow2Int e) := by
  by_cases hlt : m.natAbs < 2^53
  · exact ⟨m, e, hlt, he1, Int.le_trans he2 (by decide), pow2Int_ite m e⟩
  · have heq : m.natAbs = 2^53 := Nat.le_antisymm hm (Nat.not_lt.mp hlt)
    have he1' : -1074 ≤ e + 1 := Int.le_trans he1 (Int.le_of_lt (Int.lt_succ e))
    have he2' : e + 1 ≤ 971 := Int.add_le_add_right he2 1
    by_cases hnn : 0 ≤ m
    · have hmE : m = 2^53 := by rw [← Int.natAbs_of_nonneg hnn, heq]; rfl
      refine ⟨(2^52 : Int), e + 1, by decide, he1', he2', ?_⟩
      rw [← pow2Int_ite, ← pow2Int_double, ← Rat.mul_assoc, hmE]; congr 1
      exact (r_mul_eq (a := 2^52) (b := 2) (c := 2^53) rfl).symm
    · have hmE : m = -(2^53 : Int) := by
        have := Int.ofNat_natAbs_of_nonpos (Int.le_of_lt (Int.not_le.mp hnn))
        rw [heq] at this; rw [← Int.neg_neg m, ← this]; rfl
      refine ⟨-(2^52 : Int), e + 1, by decide, he1', he2', ?_⟩
      rw [← pow2Int_ite, ← pow2Int_double, ← Rat.mul_assoc, hmE]; congr 1
      exact (r_mul_eq (a := -(2^52 : Int)) (b := 2) (c := -(2^53 : Int)) rfl).symm

theorem isBinary64_neg {v : Rat} (hb : IsBinary64Val v) : IsBinary64Val (-v) := by
  rcases b64_as_mult hb with ⟨m, e, hm, h1, h2, hv⟩
  exact ⟨-m, e, by rwa [Int.natAbs_neg], h1, h2,
    by rw [hv, ← Rat.neg_mul, ← Rat.intCast_neg, pow2Int_ite]⟩

theorem isBinary64_le_max {v : Rat} (hb : IsBinary64Val v) : ratAbs v ≤ f64MaxFinite := by
  rcases b64_as_mult hb with ⟨m, e, hm, _, h2, hv⟩
  rw [hv, ratAbs_mul, ratAbs_intCast, ratAbs_of_nonneg (Rat.le_of_lt (pow2Int_pos e))]
  unfold f64MaxFinite
  have hmLe : (m.natAbs : Rat) ≤ ((2^53 - 1 : Nat) : Rat) :=
    rat_natCast_le (Nat.le_sub_one_of_lt hm)
  have heLe : pow2Int e ≤ ((2^971 : Nat) : Rat) := Rat.le_trans (pow2Int_mono h2)
    (by rw [show pow2Int 971 = ((2^971 : Nat) : Rat) by unfold pow2Int; rfl]; exact Rat.le_refl)
  exact Rat.le_trans (rat_mul_le_mul_of_nonneg_right hmLe (Rat.le_of_lt (pow2Int_pos e)))
    (rat_mul_le_mul_of_nonneg_left heLe Rat.natCast_nonneg)

theorem mult_of_le_exp {v : Rat} {k e : Int}
    (h : ∃ m : Int, v = (m : Rat) * pow2Int e) (hle : k ≤ e) :
    ∃ m' : Int, v = (m' : Rat) * pow2Int k := by
  rcases h with ⟨m, rfl⟩
  refine ⟨m * (2^(e - k).toNat : Int), ?_⟩
  rw [Rat.intCast_mul, Rat.mul_assoc, pow2Int_mul_natPow,
      Int.toNat_of_nonneg (Int.sub_nonneg.mpr hle), Int.add_comm, Int.sub_add_cancel]

theorem b64_mult_canon {v : Rat} (hb : IsBinary64Val v) :
    ∃ m : Int, v = (m : Rat) * pow2Int (b64Exp v) := by
  rcases b64_as_mult hb with ⟨m, e, hm, h1, _, hv⟩
  have hle : b64Exp v ≤ e := by
    have ⟨_, _, hgt, _⟩ := b64Exp_bounds (isBinary64_le_max hb)
    by_cases he : b64Exp v > -1074
    · have hge := hgt he
      have hlt : ratAbs v < pow2Int (e + 53) := by
        rw [hv, ratAbs_mul, ratAbs_intCast, ratAbs_of_nonneg (Rat.le_of_lt (pow2Int_pos e)),
            ← pow2Int_mul_53 e]
        have hmLt : (m.natAbs : Rat) < ((2^53 : Int) : Rat) := by
          rw [← i_cast_pow2 53, Rat.intCast_natCast]; exact r_natCast_lt hm
        have hmP := Rat.mul_pos ((Rat.lt_iff_sub_pos _ _).mp hmLt) (pow2Int_pos e)
        rw [r_sub_mul] at hmP; exact (Rat.lt_iff_sub_pos _ _).mpr hmP
      have hltI : b64Exp v + 52 < e + 53 := Int.not_le.mp fun hgeI =>
        Rat.not_le.mpr (rat_lt_of_le_of_lt hge hlt) (pow2Int_mono hgeI)
      have h1' : b64Exp v + 53 ≤ e + 53 := by
        have := Int.lt_iff_add_one_le.mp hltI; rwa [Int.add_assoc] at this
      exact Int.le_of_add_le_add_right h1'
    · exact Int.le_trans (Int.not_lt.mp he) h1
  exact mult_of_le_exp ⟨m, hv⟩ hle

private theorem binade_exact_b64 {rn : Rat → Rat}
    (hbin : ∀ q : Rat, ratAbs q ≤ f64MaxFinite →
      ∃ k : Int, rn q = (k : Rat) * pow2Int (b64Exp q) ∧
        ratAbs (rn q - q) ≤ (1 : Rat) / 2 * pow2Int (b64Exp q))
    {v : Rat} (hb : IsBinary64Val v) : rn v = v := by
  rcases b64_mult_canon hb with ⟨m, hm⟩
  rcases hbin v (isBinary64_le_max hb) with ⟨k, hk, herr⟩
  generalize he : b64Exp v = e at hm hk herr
  have hdiff : rn v - v = ((k - m : Int) : Rat) * pow2Int e := by
    rw [hk, hm, ← r_sub_mul, Rat.intCast_sub]
  rw [hdiff, ratAbs_mul, ratAbs_intCast, ratAbs_of_nonneg (Rat.le_of_lt (pow2Int_pos e))] at herr
  have hle : ((k - m).natAbs : Rat) ≤ (1 : Rat) / 2 := by
    have h := rat_mul_le_mul_of_nonneg_right herr (Rat.le_of_lt (Rat.inv_pos.mpr (pow2Int_pos e)))
    rwa [Rat.mul_assoc, Rat.mul_inv_cancel _ (pow2Int_ne e), Rat.mul_one,
         Rat.mul_assoc, Rat.mul_inv_cancel _ (pow2Int_ne e), Rat.mul_one] at h
  have hlt1 : ((k - m).natAbs : Rat) < 1 := rat_lt_of_le_of_lt hle (by
    have h := (r_lt_iff_int (a := 1) (b := 2) (c := 1) (d := 1) (by decide) (by decide)).mpr
      (by decide); simpa [r_div_one] using h)
  have hn0 : (k - m).natAbs = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ
    (Int.ofNat_lt.mp (Rat.intCast_lt_intCast.mp (by rw [Rat.intCast_natCast]; exact hlt1))))
  rw [hk, hm, Int.sub_eq_zero.mp (Int.natAbs_eq_zero.mp hn0)]

private theorem nearest_exact_b64 {rn : Rat → Rat} (hrn : IsIEEE64Nearest rn)
    {v : Rat} (hb : IsBinary64Val v) : rn v = v := binade_exact_b64 hrn.binade hb

private theorem nearest_mult_optimal {rn : Rat → Rat} (hrn : IsIEEE64Nearest rn)
    {q w : Rat} (hq : ratAbs q ≤ f64MaxFinite)
    (hw : ∃ m : Int, w = (m : Rat) * pow2Int (b64Exp q)) :
    ratAbs (rn q - q) ≤ ratAbs (w - q) := by
  rcases hw with ⟨m, rfl⟩; rcases hrn.binade q hq with ⟨k, hk, herr⟩
  by_cases heq : m = k
  · rw [hk, heq]; exact Rat.le_refl
  · have hge1 : (1 : Rat) ≤ ((m - k).natAbs : Rat) :=
      rat_natCast_le (Int.natAbs_pos.mpr (fun h => heq (Int.sub_eq_zero.mp h)))
    have hsep : pow2Int (b64Exp q) ≤ ratAbs ((m : Rat) * pow2Int (b64Exp q) - rn q) := by
      rw [hk, ← r_sub_mul, ratAbs_mul, ← Rat.intCast_sub, ratAbs_intCast,
          ratAbs_of_nonneg (Rat.le_of_lt (pow2Int_pos _))]
      simpa [Rat.one_mul] using rat_mul_le_mul_of_nonneg_right hge1 (Rat.le_of_lt (pow2Int_pos _))
    have htri := ratAbs_add_le ((m : Rat) * pow2Int (b64Exp q) - q) (q - rn q)
    rw [r_sub_add_sub, ← Rat.neg_sub (rn q) q, ratAbs_neg] at htri
    have hsum := Rat.le_trans hsep (Rat.le_trans htri (rat_add_le_add Rat.le_refl herr))
    have hhalf : pow2Int (b64Exp q) - (1 : Rat) / 2 * pow2Int (b64Exp q) =
        (1 : Rat) / 2 * pow2Int (b64Exp q) := by
      calc pow2Int (b64Exp q) - (1 : Rat) / 2 * pow2Int (b64Exp q)
          = (1 - (1 : Rat) / 2) * pow2Int (b64Exp q) := by rw [r_sub_mul, Rat.one_mul]
        _ = (1 : Rat) / 2 * pow2Int (b64Exp q) := by rw [r_one_sub_half]
    have hsub := (Rat.add_le_add_right (c := -((1 : Rat) / 2 * pow2Int (b64Exp q)))).mpr hsum
    rw [← Rat.sub_eq_add_neg, hhalf, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at hsub
    exact Rat.le_trans herr hsub

theorem nearest_optimal {rn : Rat → Rat} (hrn : IsIEEE64Nearest rn)
    {q v : Rat} (hq : ratAbs q ≤ f64MaxFinite) (hv : IsBinary64Val v) :
    ratAbs (rn q - q) ≤ ratAbs (v - q) := by
  rcases b64_as_mult hv with ⟨m, e, hm, he1, _, hvEq⟩
  by_cases hle : b64Exp q ≤ e
  · exact nearest_mult_optimal hrn hq (mult_of_le_exp ⟨m, hvEq⟩ hle)
  · have hlt : e < b64Exp q := Int.not_le.mp hle
    have hqGe := (b64Exp_bounds hq).2.2.1 (Int.lt_of_le_of_lt he1 hlt)
    have hvLe : ratAbs v ≤ pow2Int (b64Exp q + 52) := by
      rw [hvEq, ratAbs_mul, ratAbs_intCast, ratAbs_of_nonneg (Rat.le_of_lt (pow2Int_pos e))]
      have h1 := rat_mul_le_mul_of_nonneg_right
        (rat_natCast_le (Nat.le_of_lt hm)) (Rat.le_of_lt (pow2Int_pos e))
      rw [show ((2^53 : Nat) : Rat) = ((2^53 : Int) : Rat) from rfl, pow2Int_mul_53] at h1
      have hstep : e + 53 ≤ b64Exp q + 52 := by
        have h := Int.add_le_add_right (Int.lt_iff_add_one_le.mp hlt) 52; rwa [Int.add_assoc] at h
      exact Rat.le_trans h1 (pow2Int_mono hstep)
    let sgn : Int := if q < 0 then -1 else 1
    let w : Rat := ((sgn * 2^52 : Int) : Rat) * pow2Int (b64Exp q)
    have hw_opt := nearest_mult_optimal hrn hq ⟨sgn * 2^52, rfl⟩
    have hw_dist : ratAbs (w - q) = ratAbs q - pow2Int (b64Exp q + 52) := by
      dsimp only [w, sgn]; by_cases hqn : q < 0
      · rw [ite_eq_left hqn, ratAbs_of_neg hqn, Int.neg_mul, Int.one_mul, Rat.intCast_neg,
            Rat.neg_mul, pow2Int_mul_52, Rat.sub_eq_add_neg,
            show -pow2Int (b64Exp q + 52) + -q = -q - pow2Int (b64Exp q + 52) by
              rw [Rat.add_comm, ← Rat.sub_eq_add_neg],
            ratAbs_of_nonneg ((Rat.le_iff_sub_nonneg _ _).mp (by rwa [ratAbs_of_neg hqn] at hqGe))]
      · have hqnn := Rat.not_lt.mp hqn
        rw [ite_eq_right hqn, ratAbs_of_nonneg hqnn, Int.one_mul, pow2Int_mul_52,
            ← Rat.neg_sub q, ratAbs_neg,
            ratAbs_of_nonneg ((Rat.le_iff_sub_nonneg _ _).mp
              (by rwa [ratAbs_of_nonneg hqnn] at hqGe))]
    have hv_dist : ratAbs q - pow2Int (b64Exp q + 52) ≤ ratAbs (v - q) := by
      have htri := ratAbs_add_le (v - q) (-v)
      rw [show (v - q) + -v = -q by
            rw [Rat.sub_eq_add_neg, Rat.add_comm v, Rat.add_assoc, Rat.add_neg_cancel,
                Rat.add_zero],
          ratAbs_neg, ratAbs_neg] at htri
      have h1 := (Rat.add_le_add_right (c := -ratAbs v)).mpr htri
      rw [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg] at h1
      exact Rat.le_trans ((Rat.add_le_add_left (c := ratAbs q)).mpr (Rat.neg_le_neg hvLe) |>
        fun h => by rwa [← Rat.sub_eq_add_neg, ← Rat.sub_eq_add_neg] at h) h1
    exact Rat.le_trans hw_opt (hw_dist ▸ hv_dist)

theorem nearest_preserves_mult {rn : Rat → Rat} (hrn : IsIEEE64Nearest rn)
    {q : Rat} {k : Int} (hk1 : -1074 ≤ k) (hk2 : k ≤ 971) (hq : ratAbs q ≤ f64MaxFinite)
    (hm : ∃ m : Int, q = (m : Rat) * pow2Int k) :
    ∃ m' : Int, rn q = (m' : Rat) * pow2Int k := by
  by_cases hle : k ≤ b64Exp q
  · rcases hrn.binade q hq with ⟨j, hj, _⟩; exact mult_of_le_exp ⟨j, hj⟩ hle
  · have hlt : b64Exp q < k := Int.not_le.mp hle
    rcases hm with ⟨m, rfl⟩
    have hlt53 := (b64Exp_bounds hq).2.2.2
    rw [ratAbs_mul, ratAbs_intCast, ratAbs_of_nonneg (Rat.le_of_lt (pow2Int_pos k))] at hlt53
    have hstep : b64Exp ((m : Rat) * pow2Int k) + 53 ≤ k + 52 := by
      have h := Int.add_le_add_right (Int.lt_iff_add_one_le.mp hlt) 52; rwa [Int.add_assoc] at h
    have h1 := rat_lt_of_lt_of_le hlt53 (pow2Int_mono hstep)
    rw [← pow2Int_mul_52 k] at h1
    have h2 := Rat.mul_pos ((Rat.lt_iff_sub_pos _ _).mp h1) (Rat.inv_pos.mpr (pow2Int_pos k))
    rw [r_sub_mul, Rat.mul_assoc, Rat.mul_inv_cancel _ (pow2Int_ne k), Rat.mul_one,
        Rat.mul_assoc, Rat.mul_inv_cancel _ (pow2Int_ne k), Rat.mul_one] at h2
    have hmLt : (m.natAbs : Rat) < ((2^52 : Nat) : Rat) := (Rat.lt_iff_sub_pos _ _).mpr h2
    have hmNat52 : m.natAbs < 2^52 := Int.ofNat_lt.mp (Rat.intCast_lt_intCast.mp
      (by rw [Rat.intCast_natCast, Rat.intCast_natCast]; exact hmLt))
    have hmNat : m.natAbs < 2^53 := Nat.lt_trans hmNat52 (by decide)
    have hb : IsBinary64Val ((m : Rat) * pow2Int k) := ⟨m, k, hmNat, hk1, hk2, pow2Int_ite m k⟩
    rw [nearest_exact_b64 hrn hb]; exact ⟨m, rfl⟩

theorem nearest_abs_pow2_le {rn : Rat → Rat} (hrn : IsIEEE64Nearest rn)
    {q : Rat} {K : Nat} (hK : K ≤ 970) (hq : ratAbs q ≤ ((2^K : Nat) : Rat)) :
    ratAbs (rn q) ≤ ((2^K : Nat) : Rat) := by
  have hpowEq : pow2Int (K : Int) = ((2^K : Nat) : Rat) := by
    unfold pow2Int; rw [ite_eq_left (Int.natCast_nonneg K), Int.toNat_natCast]
  have hfin : ratAbs q ≤ f64MaxFinite :=
    Rat.le_trans hq (r_pow2_le_f64Max K (Nat.le_trans hK (by decide)))
  rcases hrn.binade q hfin with ⟨k, hk, herr⟩
  let e := b64Exp q; have ⟨heLo, _, heGt, _⟩ := b64Exp_bounds hfin
  have hKge : e ≤ (K : Int) := by
    by_cases he : e > -1074
    · have hle : pow2Int (e + 52) ≤ pow2Int (K : Int) := hpowEq ▸ Rat.le_trans (heGt he) hq
      have h1 : e + 52 ≤ (K : Int) := Int.not_lt.mp fun hlt =>
        Rat.not_le.mpr (pow2Int_lt_of_lt hlt) hle
      exact Int.le_trans (Int.le_add_of_nonneg_right (by decide : (0 : Int) ≤ 52)) h1
    · exact Int.le_trans (Int.not_lt.mp he) (Int.le_trans (by decide) (Int.natCast_nonneg K))
  have hM : ((2^K : Nat) : Rat) = ((2^((K : Int) - e).toNat : Int) : Rat) * pow2Int e := by
    rw [pow2Int_mul_natPow, Int.toNat_of_nonneg (Int.sub_nonneg.mpr hKge), Int.add_comm,
        Int.sub_add_cancel, hpowEq]
  have htri : ratAbs (rn q) ≤ ratAbs q + (1 : Rat) / 2 * pow2Int e := by
    have h := ratAbs_add_le (rn q - q) q
    rw [r_sub_add_cancel] at h
    exact Rat.le_trans h (by rw [Rat.add_comm]; exact rat_add_le_add Rat.le_refl herr)
  have hlt : ratAbs (rn q) < ((2^((K : Int) - e).toNat + 1 : Int) : Rat) * pow2Int e := by
    have h1 := Rat.le_trans htri (rat_add_le_add hq Rat.le_refl)
    rw [hM] at h1; rw [Rat.intCast_add, Rat.intCast_one, Rat.add_mul, Rat.one_mul]
    have hhalfLt : (1 : Rat) / 2 * pow2Int e < pow2Int e := by
      have h := (Rat.lt_iff_sub_pos _ _).mpr (by
        rw [show pow2Int e - (1 : Rat) / 2 * pow2Int e = (1 : Rat) / 2 * pow2Int e by
          calc pow2Int e - (1 : Rat) / 2 * pow2Int e
              = (1 - (1 : Rat) / 2) * pow2Int e := by rw [r_sub_mul, Rat.one_mul]
            _ = (1 : Rat) / 2 * pow2Int e := by rw [r_one_sub_half]]
        exact Rat.mul_pos (r_div_pos r_zero_lt_one (by decide)) (pow2Int_pos e))
      exact h
    exact rat_lt_of_le_of_lt h1 (Rat.add_lt_add_left.mpr hhalfLt)
  rw [hk, ratAbs_mul, ratAbs_intCast, ratAbs_of_nonneg (Rat.le_of_lt (pow2Int_pos e))] at hlt ⊢
  have hdiv := Rat.mul_pos ((Rat.lt_iff_sub_pos _ _).mp hlt) (Rat.inv_pos.mpr (pow2Int_pos e))
  rw [r_sub_mul, Rat.mul_assoc, Rat.mul_inv_cancel _ (pow2Int_ne e), Rat.mul_one,
      Rat.mul_assoc, Rat.mul_inv_cancel _ (pow2Int_ne e), Rat.mul_one] at hdiv
  have hkLt : (k.natAbs : Int) < (2^((K : Int) - e).toNat : Int) + 1 :=
    Rat.intCast_lt_intCast.mp (by
      rw [Rat.intCast_natCast]; exact (Rat.lt_iff_sub_pos _ _).mpr hdiv)
  have hkLe := Int.le_of_add_le_add_right (Int.lt_iff_add_one_le.mp hkLt)
  rw [hM]; exact rat_mul_le_mul_of_nonneg_right
    (by rw [← Rat.intCast_natCast]; exact Rat.intCast_le_intCast.mpr hkLe)
    (Rat.le_of_lt (pow2Int_pos e))

private def rnB64Pos (q : Rat) : Rat :=
  if q ≥ f64MaxFinite then f64MaxFinite
  else let e := b64ExpLoop q 2045; (roundRat (q / pow2Int e) : Rat) * pow2Int e
private def rnB64Away (q : Rat) : Rat :=
  if q < 0 then -rnB64Pos (-q) else rnB64Pos q

private theorem rnB64Pos_zero : rnB64Pos 0 = 0 := by
  have hlt : ¬ (0 : Rat) ≥ f64MaxFinite := Rat.not_le.mpr (by
    unfold f64MaxFinite; exact Rat.mul_pos (Rat.natCast_pos.mpr (by decide)) (rat_pow2_pos 971))
  unfold rnB64Pos; rw [ite_eq_right hlt]; dsimp only
  rw [Rat.div_def (0 : Rat), Rat.zero_mul, show roundRat 0 = 0 from rfl, Rat.intCast_zero,
      Rat.zero_mul]

private theorem rnB64Pos_spec {q : Rat} (hq : (0 : Rat) ≤ q) :
    IsBinary64Val (rnB64Pos q) ∧
    (q ≤ f64MaxFinite →
      ∃ k : Int, rnB64Pos q = (k : Rat) * pow2Int (b64ExpLoop q 2045) ∧
        ratAbs (rnB64Pos q - q) ≤ (1 : Rat) / 2 * pow2Int (b64ExpLoop q 2045)) := by
  have hmax_b64 : IsBinary64Val f64MaxFinite :=
    ⟨(2^53 - 1 : Int), 971, by decide, by decide, by decide, by unfold f64MaxFinite; rfl⟩
  unfold rnB64Pos; by_cases hge : q ≥ f64MaxFinite
  · rw [ite_eq_left hge]; refine ⟨hmax_b64, fun hle => ?_⟩
    have hqeq : q = f64MaxFinite := Rat.le_antisymm hle hge
    have he971 : b64ExpLoop q 2045 = 971 := by
      rw [hqeq]; unfold b64ExpLoop; dsimp only
      rw [ite_eq_left (by
        rw [show pow2Int ((((2044 : Nat) : Int) + 1 - 1074) + 52) = ((2^1023 : Nat) : Rat) by
          unfold pow2Int; rfl]
        exact r_pow2_le_f64Max 1023 (Nat.le_refl _))]; rfl
    refine ⟨(2^53 - 1 : Int), ?_, ?_⟩
    · rw [he971]; unfold f64MaxFinite pow2Int; rw [ite_eq_left (by decide)]; rfl
    · rw [hqeq, Rat.sub_self, ratAbs_of_nonneg Rat.le_refl]
      exact Rat.mul_nonneg (r_div_nonneg Rat.le_refl (by decide)) (Rat.le_of_lt (pow2Int_pos _))
  · rw [ite_eq_right hge]; dsimp only; have hltMax := Rat.not_le.mp hge
    have ⟨heLo, heHi, _, heLt⟩ := b64ExpLoop_bounds q 2045
    let e := b64ExpLoop q 2045; have hpe := pow2Int_pos e
    have hdiv_ge0 : (0 : Rat) ≤ q / pow2Int e := r_div_nonneg hq hpe
    have hdiv_le53 : q / pow2Int e ≤ ((2^53 : Int) : Rat) := by
      rw [r_div_le_iff hpe, pow2Int_mul_53 e]
      exact Rat.le_of_lt (heLt (rat_lt_trans hltMax f64Max_lt_pow1024))
    have hm_b := roundRat_mono_bounds (lo := 0) (hi := (2^53 : Int))
      (by simpa using hdiv_ge0) hdiv_le53
    let m := roundRat (q / pow2Int e)
    have hb64 : IsBinary64Val ((m : Rat) * pow2Int e) := by
      by_cases he971 : e = 971
      · have h971 := (roundRat_mono_bounds (lo := 0) (hi := (2^53 - 1 : Int))
          (by simpa using hdiv_ge0) (by
            rw [r_div_le_iff hpe, show pow2Int e = ((2^971 : Nat) : Rat) by
              rw [he971]; unfold pow2Int; rfl]; exact Rat.le_of_lt hltMax)).2
        have hmLt : m.natAbs < 2^53 := Int.ofNat_lt.mp (by
          rw [Int.natAbs_of_nonneg hm_b.1, i_cast_pow2 53]
          exact Int.lt_of_le_of_lt h971 (by decide))
        exact ⟨m, 971, hmLt, by decide, by decide, he971 ▸ pow2Int_ite m 971⟩
      · have he970 : e ≤ 970 := Int.le_of_add_le_add_right
          (Int.lt_iff_add_one_le.mp (i_lt_of_le_ne' heHi he971))
        exact isBinary64_of_mult (Int.ofNat_le.mp (by
          rw [Int.natAbs_of_nonneg hm_b.1, i_cast_pow2 53]; exact hm_b.2)) heLo he970
    refine ⟨hb64, fun _ => ⟨m, rfl, ?_⟩⟩
    have ⟨e1, e2⟩ := roundRat_error_le_half (q / pow2Int e)
    rw [show (m : Rat) * pow2Int e - q = ((m : Rat) - q / pow2Int e) * pow2Int e by
          rw [r_sub_mul, Rat.div_mul_cancel (pow2Int_ne e)],
        ratAbs_mul, ratAbs_of_nonneg (Rat.le_of_lt hpe)]
    exact rat_mul_le_mul_of_nonneg_right (ratAbs_le_iff.mpr ⟨e1, e2⟩) (Rat.le_of_lt hpe)

/--
  Constructive non-vacuous inhabitation of `IsIEEE64Nearest` in pure `Init`:
  `rnB64Away` satisfies every IEEE-754 binary64 round-to-nearest axiom.
-/
theorem isIEEE64Nearest_nonempty : ∃ rn, IsIEEE64Nearest rn := by
  refine ⟨rnB64Away, ?_, ?_, ?_⟩
  · intro q _; unfold rnB64Away; by_cases hlt : q < 0
    · rw [ite_eq_left hlt]; exact isBinary64_neg (rnB64Pos_spec (Rat.le_of_lt (r_neg_pos hlt))).1
    · rw [ite_eq_right hlt]; exact (rnB64Pos_spec (Rat.not_lt.mp hlt)).1
  · intro q hfin; rw [b64Exp_eq_loop]; unfold rnB64Away; by_cases hlt : q < 0
    · rw [ite_eq_left hlt]; rw [ratAbs_of_neg hlt] at hfin ⊢
      rcases (rnB64Pos_spec (Rat.le_of_lt (r_neg_pos hlt))).2 hfin with ⟨k, hk, herr⟩
      refine ⟨-k, by rw [hk, Rat.intCast_neg, Rat.neg_mul], ?_⟩
      rwa [show -rnB64Pos (-q) - q = -(rnB64Pos (-q) - (-q)) by
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_neg, Rat.neg_add], ratAbs_neg]
    · have hnn := Rat.not_lt.mp hlt
      rw [ite_eq_right hlt]; rw [ratAbs_of_nonneg hnn] at hfin ⊢
      exact (rnB64Pos_spec hnn).2 hfin
  · intro q; unfold rnB64Away; by_cases hlt : q < 0
    · rw [ite_eq_left hlt,
          ite_eq_right (Rat.not_lt.mpr (Rat.le_of_lt (r_neg_pos hlt))), Rat.neg_neg]
    · by_cases hz : q = 0
      · rw [hz, Rat.neg_zero, ite_eq_right (Rat.not_lt.mpr Rat.le_refl),
            ite_eq_right (Rat.not_lt.mpr Rat.le_refl), rnB64Pos_zero, Rat.neg_zero]
      · rw [ite_eq_right hlt,
            ite_eq_left (r_neg_neg (r_lt_of_le_ne (Rat.not_lt.mp hlt) (Ne.symm hz))), Rat.neg_neg]

/-! ## 5. Knuth `TwoSum`/`TwoDiff`, `TwoProdFMA`, `GrowExpansion` & `CrossProductSignExact` -/

theorem mult_add {a b : Rat} {e : Int}
    (ha : ∃ m : Int, a = (m : Rat) * pow2Int e) (hb : ∃ m : Int, b = (m : Rat) * pow2Int e) :
    ∃ m : Int, a + b = (m : Rat) * pow2Int e := by
  rcases ha with ⟨m1, rfl⟩; rcases hb with ⟨m2, rfl⟩
  exact ⟨m1 + m2, by rw [Rat.intCast_add, Rat.add_mul]⟩

theorem mult_sub {a b : Rat} {e : Int}
    (ha : ∃ m : Int, a = (m : Rat) * pow2Int e) (hb : ∃ m : Int, b = (m : Rat) * pow2Int e) :
    ∃ m : Int, a - b = (m : Rat) * pow2Int e := by
  rcases ha with ⟨m1, rfl⟩; rcases hb with ⟨m2, rfl⟩
  exact ⟨m1 - m2, by rw [Rat.intCast_sub, r_sub_mul]⟩

private theorem rat_mul_pow2_lt_cancel {m B e : Int}
    (h : ratAbs ((m : Rat) * pow2Int e) < ((B + 1 : Int) : Rat) * pow2Int e) :
    (m.natAbs : Int) ≤ B := by
  rw [ratAbs_mul, ratAbs_intCast, ratAbs_of_nonneg (Rat.le_of_lt (pow2Int_pos e))] at h
  have h1 := Rat.mul_pos ((Rat.lt_iff_sub_pos _ _).mp h) (Rat.inv_pos.mpr (pow2Int_pos e))
  rw [r_sub_mul, Rat.mul_assoc, Rat.mul_inv_cancel _ (pow2Int_ne e), Rat.mul_one,
      Rat.mul_assoc, Rat.mul_inv_cancel _ (pow2Int_ne e), Rat.mul_one] at h1
  have hltRat : (m.natAbs : Rat) < ((B + 1 : Int) : Rat) := (Rat.lt_iff_sub_pos _ _).mpr h1
  have hlt : (m.natAbs : Int) < B + 1 := Rat.intCast_lt_intCast.mp (by
    rw [Rat.intCast_natCast]; exact hltRat)
  exact Int.le_of_add_le_add_right (Int.lt_iff_add_one_le.mp hlt)

private theorem isBinary64_of_mult_lt {v : Rat} {e : Int} (he1 : -1074 ≤ e) (he2 : e ≤ 970)
    (hm : ∃ m : Int, v = (m : Rat) * pow2Int e)
    (hlt : ratAbs v < ((2^53 + 1 : Int) : Rat) * pow2Int e) : IsBinary64Val v := by
  rcases hm with ⟨m, rfl⟩
  have hle := rat_mul_pow2_lt_cancel hlt
  exact isBinary64_of_mult (Int.ofNat_le.mp (by rw [i_cast_pow2 53]; exact hle)) he1 he2

private theorem b64Exp_le_of_abs_pow2 {q : Rat} {K : Nat} (hK : K ≤ 1020)
    (hq : ratAbs q ≤ ((2^K : Nat) : Rat)) : b64Exp q ≤ (K : Int) - 52 := by
  have hfin := Rat.le_trans hq (r_pow2_le_f64Max K (Nat.le_trans hK (by decide)))
  have ⟨_, _, hgt, _⟩ := b64Exp_bounds hfin
  by_cases h : b64Exp q > -1074
  · have hle : pow2Int (b64Exp q + 52) ≤ pow2Int (K : Int) := by
      have hp : pow2Int (K : Int) = ((2^K : Nat) : Rat) := by
        unfold pow2Int; rw [ite_eq_left (Int.natCast_nonneg K), Int.toNat_natCast]
      exact hp ▸ Rat.le_trans (hgt h) hq
    have h1 : b64Exp q + 52 ≤ (K : Int) := Int.not_lt.mp fun hlt =>
      Rat.not_le.mpr (pow2Int_lt_of_lt hlt) hle
    have h2 := Int.add_le_add_right h1 (-52 : Int)
    rwa [Int.add_neg_cancel_right, ← Int.sub_eq_add_neg] at h2
  · exact Int.le_trans (Int.not_lt.mp h) (by
      have h1 := Int.add_le_add_right (Int.natCast_nonneg K) (-52 : Int)
      rwa [Int.zero_add, ← Int.sub_eq_add_neg] at h1 |> fun h2 =>
        Int.le_trans (by decide : (-1074 : Int) ≤ -52) h2)

private theorem b64Exp_add_le_succ {a b : Rat} (hba : ratAbs b ≤ ratAbs a)
    (haB : ratAbs a ≤ ((2^962 : Nat) : Rat)) : b64Exp (a + b) ≤ b64Exp a + 1 := by
  have hab : ratAbs (a + b) ≤ ((2^963 : Nat) : Rat) := by
    have h2 : ((2^962 : Nat) : Rat) + ((2^962 : Nat) : Rat) = ((2^963 : Nat) : Rat) := by
      rw [← Rat.natCast_add, ← Nat.mul_two, ← Nat.pow_succ]
    exact Rat.le_trans (ratAbs_add_le a b) (h2 ▸ rat_add_le_add haB (Rat.le_trans hba haB))
  have ⟨_, _, hgt, _⟩ := b64Exp_bounds (Rat.le_trans hab (r_pow2_le_f64Max 963 (by decide)))
  have ⟨heLo, _, _, haLt⟩ := b64Exp_bounds (Rat.le_trans haB (r_pow2_le_f64Max 962 (by decide)))
  by_cases h : b64Exp (a + b) > -1074
  · have h2a : ratAbs (a + b) < pow2Int (b64Exp a + 54) := by
      have h1 := Rat.le_trans (ratAbs_add_le a b) (rat_add_le_add Rat.le_refl hba)
      have h2 := rat_lt_of_le_of_lt h1 (rat_lt_trans
        (Rat.add_lt_add_left (c := ratAbs a) |>.mpr haLt)
        (Rat.add_lt_add_right (c := pow2Int (b64Exp a + 53)) |>.mpr haLt))
      have hdoub : pow2Int (b64Exp a + 53) + pow2Int (b64Exp a + 53) = pow2Int (b64Exp a + 54) := by
        rw [show pow2Int (b64Exp a + 53) + pow2Int (b64Exp a + 53) =
          (2 : Rat) * pow2Int (b64Exp a + 53) by
          rw [show (2 : Rat) = 1 + 1 from (r_add_eq (a := 1) (b := 1) (c := 2) rfl).symm,
              Rat.add_mul, Rat.one_mul], pow2Int_double, Int.add_assoc]; rfl
      rwa [hdoub] at h2
    have hltI : b64Exp (a + b) + 52 < b64Exp a + 54 := Int.not_le.mp fun hge =>
      Rat.not_le.mpr (rat_lt_of_le_of_lt (hgt h) h2a) (pow2Int_mono hge)
    have h1 := Int.lt_iff_add_one_le.mp hltI; rw [Int.add_assoc] at h1
    exact Int.le_of_add_le_add_right (show b64Exp (a + b) + 53 ≤ (b64Exp a + 1) + 53 by
      rwa [Int.add_assoc, show (1 : Int) + 53 = 54 from rfl])
  · exact Int.le_trans (Int.not_lt.mp h) (Int.le_trans heLo (Int.le_of_lt (Int.lt_succ _)))

private theorem sterbenz_exact {a b : Rat} (ha : IsBinary64Val a) (hb : IsBinary64Val b)
    (hba : ratAbs b ≤ ratAbs a) (haB : ratAbs a ≤ ((2^962 : Nat) : Rat))
    (hle : ratAbs (a + b) ≤ ratAbs b) : IsBinary64Val (a + b) := by
  have hbB := Rat.le_trans hba haB
  have ⟨heLo, _, _, hbLt⟩ := b64Exp_bounds (Rat.le_trans hbB (r_pow2_le_f64Max 962 (by decide)))
  have heLe := Int.le_trans (b64Exp_le_of_abs_pow2 (by decide) hbB)
    (by decide : (962 : Int) - 52 ≤ 970)
  have hm := mult_add (mult_of_le_exp (b64_mult_canon ha) (b64Exp_mono hba)) (b64_mult_canon hb)
  have hlt : ratAbs (a + b) < ((2^53 + 1 : Int) : Rat) * pow2Int (b64Exp b) := by
    refine rat_lt_of_le_of_lt hle (rat_lt_of_lt_of_le hbLt ?_)
    rw [← pow2Int_mul_53]; exact rat_mul_le_mul_of_nonneg_right
      (Rat.intCast_le_intCast.mpr (by decide)) (Rat.le_of_lt (pow2Int_pos _))
  exact isBinary64_of_mult_lt heLo heLe hm hlt

private theorem add_err_b64_wlog {rn : Rat → Rat} (hrn : IsIEEE64Nearest rn) {a b : Rat}
    (ha : IsBinary64Val a) (hb : IsBinary64Val b)
    (hba : ratAbs b ≤ ratAbs a) (haB : ratAbs a ≤ ((2^962 : Nat) : Rat)) :
    IsBinary64Val (a + b - rn (a + b)) := by
  have hbB := Rat.le_trans hba haB
  have habB : ratAbs (a + b) ≤ ((2^963 : Nat) : Rat) := by
    have h2 : ((2^962 : Nat) : Rat) + ((2^962 : Nat) : Rat) = ((2^963 : Nat) : Rat) := by
      rw [← Rat.natCast_add, ← Nat.mul_two, ← Nat.pow_succ]
    exact Rat.le_trans (ratAbs_add_le a b) (h2 ▸ rat_add_le_add haB hbB)
  have habFin := Rat.le_trans habB (r_pow2_le_f64Max 963 (by decide))
  by_cases hst : ratAbs (a + b) ≤ ratAbs b
  · rw [nearest_exact_b64 hrn (sterbenz_exact ha hb hba haB hst), Rat.sub_self]
    exact ⟨0, 0, by decide, by decide, by decide, by simp⟩
  · have hlt : ratAbs b < ratAbs (a + b) := Rat.not_le.mp hst
    rcases hrn.binade (a + b) habFin with ⟨ks, hks, _⟩
    have hm := mult_sub (mult_add (mult_of_le_exp (b64_mult_canon ha) (b64Exp_mono hba))
      (b64_mult_canon hb)) (mult_of_le_exp ⟨ks, hks⟩ (b64Exp_mono (Rat.le_of_lt hlt)))
    have hopt := nearest_optimal hrn habFin ha
    rw [← Rat.neg_sub (a + b) (rn (a + b)), ratAbs_neg,
        show a - (a + b) = -b by
          rw [Rat.sub_eq_add_neg, Rat.neg_add, ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add],
        ratAbs_neg] at hopt
    have ⟨heLo, _, _, hbLt⟩ := b64Exp_bounds (Rat.le_trans hbB (r_pow2_le_f64Max 962 (by decide)))
    have heLe := Int.le_trans (b64Exp_le_of_abs_pow2 (by decide) hbB)
      (by decide : (962 : Int) - 52 ≤ 970)
    have hlt53 : ratAbs (a + b - rn (a + b)) < ((2^53 + 1 : Int) : Rat) * pow2Int (b64Exp b) :=
      rat_lt_of_le_of_lt hopt (rat_lt_of_lt_of_le hbLt (by
        rw [← pow2Int_mul_53]; exact rat_mul_le_mul_of_nonneg_right
          (Rat.intCast_le_intCast.mpr (by decide)) (Rat.le_of_lt (pow2Int_pos _))))
    exact isBinary64_of_mult_lt heLo heLe hm hlt53

private theorem add_err_b64 {rn : Rat → Rat} (hrn : IsIEEE64Nearest rn) {a b : Rat}
    (ha : IsBinary64Val a) (hb : IsBinary64Val b)
    (haB : ratAbs a ≤ ((2^962 : Nat) : Rat)) (hbB : ratAbs b ≤ ((2^962 : Nat) : Rat)) :
    IsBinary64Val (a + b - rn (a + b)) := by
  by_cases hba : ratAbs b ≤ ratAbs a
  · exact add_err_b64_wlog hrn ha hb hba haB
  · rw [Rat.add_comm]; exact add_err_b64_wlog hrn hb ha (Rat.le_of_lt (Rat.not_le.mp hba)) hbB

private theorem fast_twoSum_sub_b64 {rn : Rat → Rat} (hrn : IsIEEE64Nearest rn) {a b : Rat}
    (ha : IsBinary64Val a) (hb : IsBinary64Val b)
    (hba : ratAbs b ≤ ratAbs a) (haB : ratAbs a ≤ ((2^960 : Nat) : Rat)) :
    IsBinary64Val (rn (a + b) - a) := by
  have hbB := Rat.le_trans hba haB
  have habB : ratAbs (a + b) ≤ ((2^961 : Nat) : Rat) := by
    have h2 : ((2^960 : Nat) : Rat) + ((2^960 : Nat) : Rat) = ((2^961 : Nat) : Rat) := by
      rw [← Rat.natCast_add, ← Nat.mul_two, ← Nat.pow_succ]
    exact Rat.le_trans (ratAbs_add_le a b) (h2 ▸ rat_add_le_add haB hbB)
  have habFin := Rat.le_trans habB (r_pow2_le_f64Max 961 (by decide))
  have haFin := Rat.le_trans haB (r_pow2_le_f64Max 960 (by decide))
  have haB2 := Rat.le_trans haB (rat_pow2_le (by decide : 960 ≤ 962))
  by_cases hst : ratAbs (a + b) ≤ ratAbs b
  · rw [nearest_exact_b64 hrn (sterbenz_exact ha hb hba haB2 hst),
        show a + b - a = b by rw [Rat.add_comm, Rat.sub_eq_add_neg, Rat.add_assoc,
          Rat.add_neg_cancel, Rat.add_zero]]
    exact hb
  · have hltB : ratAbs b < ratAbs (a + b) := Rat.not_le.mp hst
    rcases hrn.binade (a + b) habFin with ⟨ks, hks, herr⟩
    have ⟨haLo, _, haGt, haLt⟩ := b64Exp_bounds haFin
    have haLe := Int.le_trans (b64Exp_le_of_abs_pow2 (by decide) haB)
      (by decide : (960 : Int) - 52 ≤ 970)
    have htri : ratAbs (rn (a + b) - a) ≤ ratAbs (rn (a + b) - (a + b)) + ratAbs b := by
      have h := ratAbs_add_le (rn (a + b) - (a + b)) b
      rwa [show rn (a + b) - (a + b) + b = rn (a + b) - a by
        rw [Rat.sub_eq_add_neg, Rat.neg_add, ← Rat.add_assoc, Rat.add_assoc (rn (a + b) + -a),
            Rat.neg_add_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg]] at h
    by_cases hes : b64Exp a ≤ b64Exp (a + b)
    · have hm := mult_sub (mult_of_le_exp ⟨ks, hks⟩ hes) (b64_mult_canon ha)
      have hesLe := b64Exp_add_le_succ hba haB2
      have herrLe : ratAbs (rn (a + b) - (a + b)) ≤ pow2Int (b64Exp a) := by
        refine Rat.le_trans herr (Rat.le_trans (rat_mul_le_mul_of_nonneg_left
          (pow2Int_mono hesLe) (r_div_nonneg Rat.le_refl (by decide))) ?_)
        rw [pow2Int_half, Int.add_sub_cancel]; exact Rat.le_refl
      have hlt : ratAbs (rn (a + b) - a) < ((2^53 + 1 : Int) : Rat) * pow2Int (b64Exp a) := by
        rw [Rat.intCast_add, Rat.intCast_one, Rat.add_mul, Rat.one_mul, pow2Int_mul_53,
            Rat.add_comm (pow2Int (b64Exp a + 53))]
        exact rat_lt_of_le_of_lt (Rat.le_trans htri (rat_add_le_add herrLe hba))
          (Rat.add_lt_add_left.mpr haLt)
      exact isBinary64_of_mult_lt haLo haLe hm hlt
    · have hesLt : b64Exp (a + b) < b64Exp a := Int.not_le.mp hes
      have haGt' : pow2Int (b64Exp a + 52) ≤ ratAbs a :=
        haGt (Int.lt_of_le_of_lt (b64Exp_bounds habFin).1 hesLt)
      have h2ab : pow2Int (b64Exp a + 52) < ratAbs (a + b) + ratAbs (a + b) := by
        have ht := ratAbs_add_le (a + b) (-b)
        rw [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, ratAbs_neg] at ht
        exact rat_lt_of_le_of_lt (Rat.le_trans haGt' ht) (Rat.add_lt_add_left.mpr hltB)
      have habGt : pow2Int (b64Exp a + 51) < ratAbs (a + b) := by
        have h1 : pow2Int (b64Exp a + 51) + pow2Int (b64Exp a + 51) = pow2Int (b64Exp a + 52) := by
          rw [show pow2Int (b64Exp a + 51) + pow2Int (b64Exp a + 51) =
            (2 : Rat) * pow2Int (b64Exp a + 51) by
            rw [show (2 : Rat) = 1 + 1 from (r_add_eq (a := 1) (b := 1) (c := 2) rfl).symm,
                Rat.add_mul, Rat.one_mul], pow2Int_double, Int.add_assoc]; rfl
        rw [← h1] at h2ab
        exact Rat.not_le.mp fun hle => Rat.not_le.mpr h2ab (rat_add_le_add hle hle)
      have hesEq : b64Exp (a + b) = b64Exp a - 1 := by
        have hge : b64Exp a - 1 ≤ b64Exp (a + b) := Int.not_lt.mp fun hlt => by
          have hlt' := (b64Exp_bounds habFin).2.2.2
          have hstep : b64Exp (a + b) + 53 ≤ b64Exp a + 51 := by
            have h1 := Int.add_le_add_right (Int.lt_iff_add_one_le.mp hlt) 52
            rwa [Int.add_assoc, Int.sub_eq_add_neg, Int.add_assoc (b64Exp a)] at h1
          exact Rat.not_le.mpr (rat_lt_trans habGt hlt') (pow2Int_mono hstep)
        exact Int.le_antisymm (Int.le_sub_one_of_lt hesLt) hge
      have habLt : ratAbs (a + b) < pow2Int (b64Exp a + 52) := by
        have h := (b64Exp_bounds habFin).2.2.2
        rwa [hesEq, Int.sub_eq_add_neg, Int.add_assoc] at h
      have hm := mult_sub ⟨ks, hks⟩
        (mult_of_le_exp (b64_mult_canon ha) (Int.le_of_lt hesLt))
      have herrLe : ratAbs (rn (a + b) - (a + b)) ≤ pow2Int (b64Exp (a + b)) := by
        have h12 : (1 : Rat) / 2 ≤ 1 := r_div_le_int' (by decide) (by decide)
        have hm1 := rat_mul_le_mul_of_nonneg_right h12 (Rat.le_of_lt (pow2Int_pos (b64Exp (a + b))))
        rw [Rat.one_mul] at hm1; exact Rat.le_trans herr hm1
      have hlt : ratAbs (rn (a + b) - a) < ((2^53 + 1 : Int) : Rat) * pow2Int (b64Exp (a + b)) := by
        rw [Rat.intCast_add, Rat.intCast_one, Rat.add_mul, Rat.one_mul, pow2Int_mul_53,
            show b64Exp (a + b) + 53 = b64Exp a + 52 by
              rw [hesEq, Int.sub_eq_add_neg, Int.add_assoc]; rfl,
            Rat.add_comm (pow2Int (b64Exp a + 52))]
        exact rat_lt_of_le_of_lt (Rat.le_trans htri (rat_add_le_add herrLe Rat.le_refl))
          (Rat.add_lt_add_left.mpr (rat_lt_trans hltB habLt))
      exact isBinary64_of_mult_lt (b64Exp_bounds habFin).1
        (Int.le_trans (Int.le_of_lt hesLt) haLe) hm hlt

private theorem twoSum_exact_core {rn : Rat → Rat} (hrn : IsIEEE64Nearest rn) {a b : Rat}
    (ha : IsBinary64Val a) (hb : IsBinary64Val b)
    (haB : ratAbs a ≤ ((2^960 : Nat) : Rat)) (hbB : ratAbs b ≤ ((2^960 : Nat) : Rat)) :
    let s := rn (a + b); let bVirt := rn (s - a)
    IsBinary64Val (s - bVirt) ∧ IsBinary64Val (b - bVirt) := by
  dsimp only
  let s := rn (a + b); let bVirt := rn (s - a)
  change IsBinary64Val (s - bVirt) ∧ IsBinary64Val (b - bVirt)
  have h2_961 : ((2^960 : Nat) : Rat) + ((2^960 : Nat) : Rat) = ((2^961 : Nat) : Rat) := by
    rw [← Rat.natCast_add, ← Nat.mul_two, ← Nat.pow_succ]
  have habB : ratAbs (a + b) ≤ ((2^961 : Nat) : Rat) :=
    Rat.le_trans (ratAbs_add_le a b) (h2_961 ▸ rat_add_le_add haB hbB)
  have habFin := Rat.le_trans habB (r_pow2_le_f64Max 961 (by decide))
  have haB2 := Rat.le_trans haB (rat_pow2_le (by decide : 960 ≤ 962))
  have hbB2 := Rat.le_trans hbB (rat_pow2_le (by decide : 960 ≤ 962))
  by_cases hba : ratAbs b ≤ ratAbs a
  · have hbv : bVirt = s - a := nearest_exact_b64 hrn (fast_twoSum_sub_b64 hrn ha hb hba haB)
    rw [hbv, show s - (s - a) = a by rw [Rat.sub_eq_add_neg, Rat.neg_sub, Rat.add_comm,
          Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero],
        show b - (s - a) = a + b - s by rw [Rat.sub_eq_add_neg, Rat.neg_sub, Rat.sub_eq_add_neg,
          ← Rat.add_assoc, Rat.add_comm b a, ← Rat.sub_eq_add_neg]]
    exact ⟨ha, add_err_b64 hrn ha hb haB2 hbB2⟩
  · have hab : ratAbs a < ratAbs b := Rat.not_le.mp hba
    have hδb64 := add_err_b64 hrn ha hb haB2 hbB2
    by_cases hst : ratAbs (a + b) ≤ ratAbs a
    · have hsEq : s = a + b := nearest_exact_b64 hrn (by
        rw [Rat.add_comm]
        exact sterbenz_exact hb ha (Rat.le_of_lt hab) hbB2 (by rwa [Rat.add_comm]))
      have hbv : bVirt = b := by
        dsimp only [bVirt]; rw [hsEq, show a + b - a = b by
          rw [Rat.add_comm, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]]
        exact nearest_exact_b64 hrn hb
      rw [hsEq, hbv, show a + b - b = a by rw [Rat.sub_eq_add_neg, Rat.add_assoc,
            Rat.add_neg_cancel, Rat.add_zero], Rat.sub_self]
      exact ⟨ha, ⟨0, 0, by decide, by decide, by decide, by simp⟩⟩
    · have haLtS : ratAbs a < ratAbs (a + b) := Rat.not_le.mp hst
      have hbFin := Rat.le_trans hbB (r_pow2_le_f64Max 960 (by decide))
      have ⟨hbLo, _, hbGt, hbLt⟩ := b64Exp_bounds hbFin
      have hbLe := Int.le_trans (b64Exp_le_of_abs_pow2 (by decide) hbB)
        (by decide : (960 : Int) - 52 ≤ 970)
      rcases hrn.binade (a + b) habFin with ⟨ks, hks, hδerr⟩
      have hesLe : b64Exp (a + b) ≤ b64Exp b + 1 := by
        rw [Rat.add_comm]; exact b64Exp_add_le_succ (Rat.le_of_lt hab) hbB2
      have hδLe : ratAbs (a + b - s) ≤ pow2Int (b64Exp b) := by
        rw [← Rat.neg_sub s (a + b), ratAbs_neg]
        refine Rat.le_trans hδerr (Rat.le_trans (rat_mul_le_mul_of_nonneg_left
          (pow2Int_mono hesLe) (r_div_nonneg Rat.le_refl (by decide))) ?_)
        rw [pow2Int_half, Int.add_sub_cancel]; exact Rat.le_refl
      have hsaEq : s - a = b - (a + b - s) := by
        rw [Rat.sub_eq_add_neg s a, Rat.sub_eq_add_neg b, Rat.neg_sub, Rat.sub_eq_add_neg s,
            Rat.neg_add, Rat.add_comm s (-a + -b), Rat.add_comm (-a) (-b), ← Rat.add_assoc b,
            ← Rat.add_assoc b (-b), Rat.add_neg_cancel, Rat.zero_add, Rat.add_comm]
      have hsaLe : ratAbs (s - a) ≤ pow2Int (b64Exp b + 53) := by
        have hm := b64_mult_canon hb; rcases hm with ⟨mb, hmb⟩
        have hmbLe : ratAbs b ≤ ((2^53 - 1 : Int) : Rat) * pow2Int (b64Exp b) := by
          have hlt : ratAbs ((mb : Rat) * pow2Int (b64Exp b)) < pow2Int (b64Exp b + 53) :=
            hmb ▸ hbLt
          rw [ratAbs_mul, ratAbs_intCast, ratAbs_of_nonneg (Rat.le_of_lt (pow2Int_pos (b64Exp b))),
              ← pow2Int_mul_53 (b64Exp b)] at hlt
          have h1 := Rat.mul_pos ((Rat.lt_iff_sub_pos _ _).mp hlt)
            (Rat.inv_pos.mpr (pow2Int_pos (b64Exp b)))
          rw [r_sub_mul, Rat.mul_assoc, Rat.mul_inv_cancel _ (pow2Int_ne (b64Exp b)), Rat.mul_one,
              Rat.mul_assoc, Rat.mul_inv_cancel _ (pow2Int_ne (b64Exp b)), Rat.mul_one] at h1
          have hltR : (mb.natAbs : Rat) < ((2^53 : Int) : Rat) := (Rat.lt_iff_sub_pos _ _).mpr h1
          have h2 : (mb.natAbs : Int) ≤ 2^53 - 1 := Int.le_sub_one_of_lt
            (Rat.intCast_lt_intCast.mp (by rw [Rat.intCast_natCast]; exact hltR))
          have h3 : ratAbs ((mb : Rat) * pow2Int (b64Exp b)) ≤
              ((2^53 - 1 : Int) : Rat) * pow2Int (b64Exp b) := by
            rw [ratAbs_mul, ratAbs_intCast,
                ratAbs_of_nonneg (Rat.le_of_lt (pow2Int_pos (b64Exp b)))]
            exact rat_mul_le_mul_of_nonneg_right
              (by rw [← Rat.intCast_natCast]; exact Rat.intCast_le_intCast.mpr h2)
              (Rat.le_of_lt (pow2Int_pos (b64Exp b)))
          conv => lhs; rw [hmb]
          exact h3
        have htri := ratAbs_add_le b (-(a + b - s))
        rw [ratAbs_neg, ← Rat.sub_eq_add_neg, ← hsaEq] at htri
        refine Rat.le_trans htri (Rat.le_trans (rat_add_le_add hmbLe hδLe) ?_)
        have hsum53 : ((2^53 - 1 : Int) : Rat) * pow2Int (b64Exp b) + pow2Int (b64Exp b) =
            ((2^53 : Int) : Rat) * pow2Int (b64Exp b) := by
          calc ((2^53 - 1 : Int) : Rat) * pow2Int (b64Exp b) + pow2Int (b64Exp b)
              = ((2^53 - 1 : Int) : Rat) * pow2Int (b64Exp b) +
                  ((1 : Int) : Rat) * pow2Int (b64Exp b) := by rw [Rat.intCast_one, Rat.one_mul]
            _ = (((2^53 - 1) + 1 : Int) : Rat) * pow2Int (b64Exp b) := by
                  rw [← Rat.add_mul, ← Rat.intCast_add]
            _ = ((2^53 : Int) : Rat) * pow2Int (b64Exp b) := by rw [Int.sub_add_cancel]
        rw [← pow2Int_mul_53, hsum53]; exact Rat.le_refl
      have hsaFin : ratAbs (s - a) ≤ f64MaxFinite := by
        have h962 : pow2Int (b64Exp b + 53) ≤ ((2^962 : Nat) : Rat) := by
          have h1 : b64Exp b + 53 ≤ 962 := Int.le_trans
            (Int.add_le_add_right (b64Exp_le_of_abs_pow2 (by decide) hbB) 53) (by decide)
          exact Rat.le_trans (pow2Int_mono h1)
            (by unfold pow2Int; rw [ite_eq_left (by decide)]; exact Rat.le_refl)
        exact Rat.le_trans (Rat.le_trans hsaLe h962) (r_pow2_le_f64Max 962 (by decide))
      by_cases hbvEx : IsBinary64Val (s - a)
      · have hbv : bVirt = s - a := nearest_exact_b64 hrn hbvEx
        rw [hbv, show s - (s - a) = a by rw [Rat.sub_eq_add_neg, Rat.neg_sub, Rat.add_comm,
              Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero],
            show b - (s - a) = a + b - s by rw [Rat.sub_eq_add_neg, Rat.neg_sub, Rat.sub_eq_add_neg,
              ← Rat.add_assoc, Rat.add_comm b a, ← Rat.sub_eq_add_neg]]
        exact ⟨ha, hδb64⟩
      · have hsaLt : ratAbs (s - a) < pow2Int (b64Exp b + 53) := r_lt_of_le_ne hsaLe fun heq => by
          apply hbvEx; have hpw : IsBinary64Val (pow2Int (b64Exp b + 53)) := by
            have := isBinary64_of_mult (m := (2^53 : Int)) (e := b64Exp b) (by decide) hbLo hbLe
            rwa [pow2Int_mul_53] at this
          unfold ratAbs at heq; by_cases hneg : s - a < 0
          · rw [ite_eq_left hneg] at heq; rw [← Rat.neg_neg (s - a), heq]; exact isBinary64_neg hpw
          · rw [ite_eq_right hneg] at heq; rwa [heq]
        have hbGt' : b64Exp b > -1074 := Int.not_le.mp fun hle => by
          apply hbvEx
          have hbe : b64Exp b = -1074 := Int.le_antisymm hle hbLo
          have hm := mult_sub (mult_of_le_exp ⟨ks, hks⟩ (hbe ▸ (b64Exp_bounds habFin).1))
            (mult_of_le_exp (b64_mult_canon ha) (hbe ▸ (b64Exp_bounds (Rat.le_trans haB
              (r_pow2_le_f64Max 960 (by decide)))).1))
          exact isBinary64_of_mult_lt hbLo hbLe hm (rat_lt_of_lt_of_le hsaLt (by
            rw [← pow2Int_mul_53]; exact rat_mul_le_mul_of_nonneg_right
              (Rat.intCast_le_intCast.mpr (by decide)) (Rat.le_of_lt (pow2Int_pos _))))
        have hbMin : pow2Int (b64Exp b + 52) ≤ ratAbs b := hbGt hbGt'
        have hesaLe : b64Exp (s - a) ≤ b64Exp b := by
          have ⟨_, _, hgt, _⟩ := b64Exp_bounds hsaFin
          by_cases h : b64Exp (s - a) > -1074
          · have hltI : b64Exp (s - a) + 52 < b64Exp b + 53 := Int.not_le.mp fun hge =>
              Rat.not_le.mpr (rat_lt_of_le_of_lt (hgt h) hsaLt) (pow2Int_mono hge)
            have h1 := Int.lt_iff_add_one_le.mp hltI; rw [Int.add_assoc] at h1
            exact Int.le_of_add_le_add_right h1
          · exact Int.le_trans (Int.not_lt.mp h) hbLo
        have hesaGe : b64Exp b - 1 ≤ b64Exp (s - a) := Int.not_lt.mp fun hlt => by
          have hsaBig : pow2Int (b64Exp b + 51) < ratAbs (s - a) := by
            have htri := ratAbs_add_le (s - a) (a + b - s)
            rw [show s - a + (a + b - s) = b by
              rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_comm s (-a), Rat.add_assoc,
                  Rat.add_comm (a + b), ← Rat.add_assoc s (-s), Rat.add_neg_cancel, Rat.zero_add,
                  ← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add]] at htri
            have h1 := (Rat.add_le_add_right (c := -ratAbs (a + b - s))).mpr
              (Rat.le_trans hbMin htri)
            rw [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg] at h1
            have hlt1 : pow2Int (b64Exp b + 51) + pow2Int (b64Exp b) < pow2Int (b64Exp b + 52) := by
              have hd : pow2Int (b64Exp b + 51) + pow2Int (b64Exp b + 51) =
                  pow2Int (b64Exp b + 52) := by
                rw [show pow2Int (b64Exp b + 51) + pow2Int (b64Exp b + 51) =
                  (2 : Rat) * pow2Int (b64Exp b + 51) by
                  rw [show (2 : Rat) = 1 + 1 from (r_add_eq (a := 1) (b := 1) (c := 2) rfl).symm,
                      Rat.add_mul, Rat.one_mul], pow2Int_double, Int.add_assoc]; rfl
              rw [← hd]; exact Rat.add_lt_add_left.mpr (pow2Int_lt_of_lt (by
                simpa [Int.add_zero] using Int.add_lt_add_left
                  (by decide : (0 : Int) < 51) (b64Exp b)))
            have h2 := (Rat.add_lt_add_right (c := -pow2Int (b64Exp b))).mpr hlt1
            rw [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg] at h2
            have hsub := (Rat.add_le_add_left (c := pow2Int (b64Exp b + 52))).mpr
              (Rat.neg_le_neg hδLe)
            rw [← Rat.sub_eq_add_neg, ← Rat.sub_eq_add_neg] at hsub
            exact rat_lt_of_lt_of_le h2 (Rat.le_trans hsub h1)
          have hstep : b64Exp (s - a) + 53 ≤ b64Exp b + 51 := by
            have h1 := Int.add_le_add_right (Int.lt_iff_add_one_le.mp hlt) 52
            rwa [Int.add_assoc, Int.sub_eq_add_neg, Int.add_assoc (b64Exp b)] at h1
          exact Rat.not_le.mpr (rat_lt_trans hsaBig (b64Exp_bounds hsaFin).2.2.2)
            (pow2Int_mono hstep)
        rcases hrn.binade (s - a) hsaFin with ⟨kbv, hkbv, hrerr⟩
        have hF2 : IsBinary64Val (b - bVirt) := by
          have hm := mult_sub (mult_of_le_exp (b64_mult_canon hb) hesaLe) ⟨kbv, hkbv⟩
          have htri := ratAbs_add_le (a + b - s) (-(bVirt - (s - a)))
          rw [ratAbs_neg, show a + b - s + -(bVirt - (s - a)) = b - bVirt by
            rw [Rat.neg_sub, Rat.sub_eq_add_neg (a + b), Rat.sub_eq_add_neg s,
                Rat.sub_eq_add_neg (s + -a), Rat.add_assoc (a + b), ← Rat.add_assoc (-s),
                ← Rat.add_assoc (-s) s, Rat.neg_add_cancel, Rat.zero_add, ← Rat.add_assoc (a + b),
                Rat.add_comm a b, Rat.add_assoc b a, Rat.add_neg_cancel, Rat.add_zero,
                ← Rat.sub_eq_add_neg]] at htri
          have hδ2 : pow2Int (b64Exp b) ≤ (2 : Rat) * pow2Int (b64Exp (s - a)) := by
            rw [pow2Int_double]; exact pow2Int_mono (by
              have := Int.add_le_add_right hesaGe 1; rwa [Int.sub_add_cancel] at this)
          have hr1 : (1 : Rat) / 2 * pow2Int (b64Exp (s - a)) ≤ pow2Int (b64Exp (s - a)) := by
            have h12 : (1 : Rat) / 2 ≤ 1 := r_div_le_int' (by decide) (by decide)
            simpa [Rat.one_mul] using rat_mul_le_mul_of_nonneg_right h12
              (Rat.le_of_lt (pow2Int_pos (b64Exp (s - a))))
          have hlt : ratAbs (b - bVirt) < ((2^53 + 1 : Int) : Rat) * pow2Int (b64Exp (s - a)) := by
            have h3 := Rat.le_trans htri (rat_add_le_add (Rat.le_trans hδLe hδ2)
              (Rat.le_trans hrerr hr1))
            have h3eq : (2 : Rat) * pow2Int (b64Exp (s - a)) + pow2Int (b64Exp (s - a)) =
                ((3 : Int) : Rat) * pow2Int (b64Exp (s - a)) := by
              calc (2 : Rat) * pow2Int (b64Exp (s - a)) + pow2Int (b64Exp (s - a))
                  = ((2 : Int) : Rat) * pow2Int (b64Exp (s - a)) +
                      ((1 : Int) : Rat) * pow2Int (b64Exp (s - a)) := by
                      rw [Rat.intCast_one, Rat.one_mul]; rfl
                _ = ((3 : Int) : Rat) * pow2Int (b64Exp (s - a)) := by
                      rw [← Rat.add_mul, ← Rat.intCast_add]; rfl
            rw [h3eq] at h3
            refine rat_lt_of_le_of_lt h3 ?_
            have hp := Rat.mul_pos ((Rat.lt_iff_sub_pos _ _).mp
              (Rat.intCast_lt_intCast.mpr (by decide : (3 : Int) < 2^53 + 1)))
              (pow2Int_pos (b64Exp (s - a)))
            rw [r_sub_mul] at hp; exact (Rat.lt_iff_sub_pos _ _).mpr hp
          exact isBinary64_of_mult_lt (b64Exp_bounds hsaFin).1 (Int.le_trans hesaLe hbLe) hm hlt
        have hesGe : b64Exp b - 1 ≤ b64Exp (a + b) := Int.not_lt.mp fun hlt => by
          have ht := ratAbs_add_le (a + b) (-a)
          rw [show (a + b) + -a = b by
                rw [Rat.add_comm a b, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero],
              ratAbs_neg] at ht
          have h2ab : pow2Int (b64Exp b + 52) < ratAbs (a + b) + ratAbs (a + b) :=
            rat_lt_of_le_of_lt (Rat.le_trans hbMin ht) (Rat.add_lt_add_left.mpr haLtS)
          have hstep : b64Exp (a + b) + 53 ≤ b64Exp b + 51 := by
            have h1 := Int.add_le_add_right (Int.lt_iff_add_one_le.mp hlt) 52
            rwa [Int.add_assoc, Int.sub_eq_add_neg, Int.add_assoc (b64Exp b)] at h1
          have habLt := rat_lt_of_lt_of_le (b64Exp_bounds habFin).2.2.2 (pow2Int_mono hstep)
          have hsum := rat_add_le_add (Rat.le_of_lt habLt) (Rat.le_of_lt habLt)
          rw [show pow2Int (b64Exp b + 51) + pow2Int (b64Exp b + 51) = pow2Int (b64Exp b + 52) by
            rw [show pow2Int (b64Exp b + 51) + pow2Int (b64Exp b + 51) =
              (2 : Rat) * pow2Int (b64Exp b + 51) by
              rw [show (2 : Rat) = 1 + 1 from (r_add_eq (a := 1) (b := 1) (c := 2) rfl).symm,
                  Rat.add_mul, Rat.one_mul], pow2Int_double, Int.add_assoc]; rfl] at hsum
          exact Rat.not_le.mpr h2ab hsum
        have hF1 : IsBinary64Val (s - bVirt) := by
          have hs_bv : s - bVirt = a - (bVirt - (s - a)) := by
            rw [Rat.sub_eq_add_neg a, Rat.neg_sub, Rat.sub_eq_add_neg s, Rat.sub_eq_add_neg s,
                Rat.sub_eq_add_neg (s + -a), Rat.add_comm s (-a), Rat.add_assoc (-a),
                ← Rat.add_assoc a (-a), Rat.add_neg_cancel, Rat.zero_add]
          have htri : ratAbs (s - bVirt) ≤ ratAbs a + ratAbs (bVirt - (s - a)) := by
            rw [hs_bv, Rat.sub_eq_add_neg]
            simpa [ratAbs_neg] using ratAbs_add_le a (-(bVirt - (s - a)))
          let em := min (b64Exp (a + b)) (b64Exp (s - a))
          have hemLo : -1074 ≤ em := by
            change -1074 ≤ if b64Exp (a + b) ≤ b64Exp (s - a) then
              b64Exp (a + b) else b64Exp (s - a)
            by_cases h : b64Exp (a + b) ≤ b64Exp (s - a)
            · rw [ite_eq_left h]; exact (b64Exp_bounds habFin).1
            · rw [ite_eq_right h]; exact (b64Exp_bounds hsaFin).1
          have hemLe : em ≤ b64Exp b := Int.le_trans (i_min_le_r _ _) hesaLe
          have hm := mult_sub (mult_of_le_exp ⟨ks, hks⟩ (i_min_le_l _ _))
            (mult_of_le_exp ⟨kbv, hkbv⟩ (i_min_le_r _ _))
          by_cases hgeB : b64Exp b ≤ em
          · have hemEq : em = b64Exp b := Int.le_antisymm hemLe hgeB
            have hrLe : ratAbs (bVirt - (s - a)) ≤ pow2Int (b64Exp b) := by
              have h12 : (1 : Rat) / 2 ≤ 1 := r_div_le_int' (by decide) (by decide)
              refine Rat.le_trans hrerr (Rat.le_trans (rat_mul_le_mul_of_nonneg_left
                (pow2Int_mono hesaLe) (r_div_nonneg Rat.le_refl (by decide))) ?_)
              simpa [Rat.one_mul] using rat_mul_le_mul_of_nonneg_right h12
                (Rat.le_of_lt (pow2Int_pos (b64Exp b)))
            have hlt : ratAbs (s - bVirt) < ((2^53 + 1 : Int) : Rat) * pow2Int em := by
              rw [hemEq, Rat.intCast_add, Rat.intCast_one, Rat.add_mul, Rat.one_mul, pow2Int_mul_53]
              exact rat_lt_of_le_of_lt (Rat.le_trans htri (rat_add_le_add Rat.le_refl hrLe))
                (Rat.add_lt_add_right.mpr (rat_lt_trans hab hbLt))
            exact isBinary64_of_mult_lt hemLo (Int.le_trans hemLe hbLe) hm hlt
          · have hemEq : em = b64Exp b - 1 := Int.le_antisymm
              (Int.le_sub_one_of_lt (Int.not_le.mp hgeB))
              (by change b64Exp b - 1 ≤ if b64Exp (a + b) ≤ b64Exp (s - a) then b64Exp (a + b)
                    else b64Exp (s - a)
                  by_cases h : b64Exp (a + b) ≤ b64Exp (s - a)
                  · rw [ite_eq_left h]; exact hesGe
                  · rw [ite_eq_right h]; exact hesaGe)
            have haLt52 : ratAbs a < pow2Int (b64Exp b + 52) := by
              by_cases h1 : b64Exp (a + b) = b64Exp b - 1
              · have h2 := (b64Exp_bounds habFin).2.2.2
                rw [h1, Int.sub_eq_add_neg, Int.add_assoc] at h2
                exact rat_lt_trans haLtS h2
              · have h2 : b64Exp (s - a) = b64Exp b - 1 := by
                  have hne : b64Exp (a + b) ≠ em := fun he => h1 (he.trans hemEq)
                  have hlt : b64Exp (s - a) < b64Exp (a + b) := Int.not_le.mp fun hle =>
                    hne (by
                      dsimp only [em]
                      change b64Exp (a + b) = if b64Exp (a + b) ≤ _ then _ else _
                      rw [ite_eq_left hle])
                  rw [← hemEq]; dsimp only [em]
                  change b64Exp (s - a) = if b64Exp (a + b) ≤ b64Exp (s - a) then _ else _
                  rw [ite_eq_right (Int.not_le.mpr hlt)]
                have hsaLt52 : ratAbs (s - a) < pow2Int (b64Exp b + 52) := by
                  have h := (b64Exp_bounds hsaFin).2.2.2
                  rwa [h2, Int.sub_eq_add_neg, Int.add_assoc] at h
                rcases b64_mult_canon hb with ⟨mb, hmb⟩
                have htriB := ratAbs_add_le (s - a) (a + b - s)
                rw [show s - a + (a + b - s) = b by
                  rw [Rat.sub_eq_add_neg s, Rat.sub_eq_add_neg (a + b), Rat.add_comm s (-a),
                      Rat.add_assoc, Rat.add_comm (a + b), ← Rat.add_assoc s (-s),
                      Rat.add_neg_cancel, Rat.zero_add, ← Rat.add_assoc, Rat.neg_add_cancel,
                      Rat.zero_add]] at htriB
                have hbLtP : ratAbs ((mb : Rat) * pow2Int (b64Exp b)) <
                    ((2^52 + 1 : Int) : Rat) * pow2Int (b64Exp b) := by
                  rw [← hmb, Rat.intCast_add, Rat.intCast_one, Rat.add_mul, Rat.one_mul,
                      pow2Int_mul_52]
                  exact rat_lt_of_le_of_lt (Rat.le_trans htriB (rat_add_le_add Rat.le_refl hδLe))
                    (Rat.add_lt_add_right.mpr hsaLt52)
                have hmbLe := rat_mul_pow2_lt_cancel hbLtP
                have hbLe52 : ratAbs b ≤ pow2Int (b64Exp b + 52) := by
                  have h3 : ratAbs ((mb : Rat) * pow2Int (b64Exp b)) ≤ pow2Int (b64Exp b + 52) := by
                    rw [ratAbs_mul, ratAbs_intCast,
                        ratAbs_of_nonneg (Rat.le_of_lt (pow2Int_pos (b64Exp b))),
                        ← pow2Int_mul_52 (b64Exp b)]
                    exact rat_mul_le_mul_of_nonneg_right
                      (by rw [← Rat.intCast_natCast]; exact Rat.intCast_le_intCast.mpr hmbLe)
                      (Rat.le_of_lt (pow2Int_pos (b64Exp b)))
                  conv => lhs; rw [hmb]
                  exact h3
                exact rat_lt_of_lt_of_le hab hbLe52
            have hrLe : ratAbs (bVirt - (s - a)) ≤ pow2Int em := by
              rw [hemEq]
              refine Rat.le_trans hrerr (Rat.le_trans (rat_mul_le_mul_of_nonneg_left
                (pow2Int_mono hesaLe) (r_div_nonneg Rat.le_refl (by decide))) ?_)
              rw [pow2Int_half]; exact Rat.le_refl
            have hlt : ratAbs (s - bVirt) < ((2^53 + 1 : Int) : Rat) * pow2Int em := by
              rw [Rat.intCast_add, Rat.intCast_one, Rat.add_mul, Rat.one_mul, pow2Int_mul_53,
                  show em + 53 = b64Exp b + 52 by
                    rw [hemEq, Int.sub_eq_add_neg, Int.add_assoc]; rfl]
              exact rat_lt_of_le_of_lt (Rat.le_trans htri (rat_add_le_add Rat.le_refl hrLe))
                (Rat.add_lt_add_right.mpr haLt52)
            exact isBinary64_of_mult_lt hemLo (Int.le_trans hemLe hbLe) hm hlt
        exact ⟨hF1, hF2⟩

/--
  Knuth's 6-operation `TwoSum` theorem (`clipper.core.h:1244-1246`):
  for ANY `IsIEEE64Nearest rn` and any binary64 inputs `a, b` with `|a|, |b| ≤ 2^960`,
  `twoSum rn a b = (s, err)` satisfies exact `s + err = a + b` with both outputs binary64.
-/
theorem twoSum_exact (rn : Rat → Rat) (hrn : IsIEEE64Nearest rn) (a b : Rat)
    (ha : IsBinary64Val a) (hb : IsBinary64Val b)
    (haB : ratAbs a ≤ ((2^960 : Nat) : Rat)) (hbB : ratAbs b ≤ ((2^960 : Nat) : Rat)) :
    let (s, err) := twoSum rn a b
    s + err = a + b ∧ IsBinary64Val s ∧ IsBinary64Val err := by
  unfold twoSum fadd64 fsub64; dsimp only
  have h2_961 : ((2^960 : Nat) : Rat) + ((2^960 : Nat) : Rat) = ((2^961 : Nat) : Rat) := by
    rw [← Rat.natCast_add, ← Nat.mul_two, ← Nat.pow_succ]
  have habB : ratAbs (a + b) ≤ ((2^961 : Nat) : Rat) :=
    Rat.le_trans (ratAbs_add_le a b) (h2_961 ▸ rat_add_le_add haB hbB)
  have hsB64 : IsBinary64Val (rn (a + b)) :=
    hrn.val_b64 (a + b) (Rat.le_trans habB (r_pow2_le_f64Max 961 (by decide)))
  have hsB : ratAbs (rn (a + b)) ≤ ((2^961 : Nat) : Rat) :=
    nearest_abs_pow2_le hrn (by decide) habB
  have ⟨hF1, hF2⟩ := twoSum_exact_core hrn ha hb haB hbB
  have haB2 := Rat.le_trans haB (rat_pow2_le (by decide : 960 ≤ 962))
  have hbB2 := Rat.le_trans hbB (rat_pow2_le (by decide : 960 ≤ 962))
  have hsB2 := Rat.le_trans hsB (rat_pow2_le (by decide : 961 ≤ 962))
  have hδB64 := add_err_b64 hrn ha hb haB2 hbB2
  have hrB64 : IsBinary64Val (rn (rn (a + b) - a) - (rn (a + b) - a)) := by
    have h := add_err_b64 hrn hsB64 (isBinary64_neg ha) hsB2 (by rwa [ratAbs_neg])
    rw [← Rat.sub_eq_add_neg] at h
    simpa [Rat.neg_sub] using isBinary64_neg h
  have hav : rn (rn (a + b) - rn (rn (a + b) - a)) = rn (a + b) - rn (rn (a + b) - a) :=
    nearest_exact_b64 hrn hF1
  have hbr : rn (b - rn (rn (a + b) - a)) = b - rn (rn (a + b) - a) := nearest_exact_b64 hrn hF2
  have har_eq : a - (rn (a + b) - rn (rn (a + b) - a)) =
      rn (rn (a + b) - a) - (rn (a + b) - a) := by
    let s := rn (a + b); let bv := rn (s - a)
    change a - (s - bv) = bv - (s - a)
    rw [Rat.sub_eq_add_neg a, Rat.neg_sub, Rat.sub_eq_add_neg bv (s - a), Rat.neg_sub,
        Rat.sub_eq_add_neg bv s, Rat.sub_eq_add_neg a s, Rat.add_comm a (bv + -s),
        Rat.add_assoc bv (-s) a, Rat.add_comm (-s) a]
  have har : rn (a - (rn (a + b) - rn (rn (a + b) - a))) =
      rn (rn (a + b) - a) - (rn (a + b) - a) := by
    rw [har_eq]; exact nearest_exact_b64 hrn hrB64
  have hsum_eq : (rn (rn (a + b) - a) - (rn (a + b) - a)) + (b - rn (rn (a + b) - a)) =
      a + b - rn (a + b) := by
    let s := rn (a + b); let bv := rn (s - a)
    change (bv - (s - a)) + (b - bv) = a + b - s
    rw [Rat.sub_eq_add_neg bv, Rat.neg_sub, Rat.sub_eq_add_neg b, Rat.sub_eq_add_neg a,
        Rat.add_comm bv, Rat.add_assoc, ← Rat.add_assoc bv b, Rat.add_comm bv b,
        Rat.add_assoc b, Rat.add_neg_cancel, Rat.add_zero, Rat.add_assoc a, Rat.add_comm (-s) b,
        ← Rat.add_assoc, ← Rat.sub_eq_add_neg]
  rw [hav, hbr, har, hsum_eq, nearest_exact_b64 hrn hδB64]
  exact ⟨by rw [Rat.add_comm, r_sub_add_cancel], hsB64, hδB64⟩

/--
  Knuth/Shewchuk 6-operation `TwoDiff` theorem (`clipper.core.h:1188-1193`):
  identical to `twoSum rn p (-q)` by odd symmetry, preserving exact `s + err = p - q`.
-/
theorem twoDiff_exact (rn : Rat → Rat) (hrn : IsIEEE64Nearest rn) (p q : Rat)
    (hp : IsBinary64Val p) (hq : IsBinary64Val q)
    (hpB : ratAbs p ≤ ((2^960 : Nat) : Rat)) (hqB : ratAbs q ≤ ((2^960 : Nat) : Rat)) :
    let (s, err) := twoDiff rn p q
    s + err = p - q ∧ IsBinary64Val s ∧ IsBinary64Val err := by
  have heq : twoDiff rn p q = twoSum rn p (-q) := by
    unfold twoDiff twoSum fadd64 fsub64; dsimp only; congr 1
    · rw [Rat.sub_eq_add_neg]
    · have hbv : rn (rn (p - q) - p) = -rn (p - rn (p - q)) := by
        rw [← Rat.neg_sub p, hrn.neg_sym]
      rw [← Rat.sub_eq_add_neg p q, hbv, Rat.sub_eq_add_neg (rn (p - q)), Rat.neg_neg,
          Rat.sub_eq_add_neg (-q), Rat.neg_neg, Rat.add_comm (-q), ← Rat.sub_eq_add_neg]
  rw [heq, Rat.sub_eq_add_neg]
  exact twoSum_exact rn hrn p (-q) hp (isBinary64_neg hq) hpB (by rwa [ratAbs_neg])

/--
  FMA-based error-free `TwoProd` theorem (`clipper.core.h:1261-1266`):
  for ANY `IsIEEE64Nearest rn` and any binary64 `a, b` with zero or non-underflowing finite
  product (`2^-968 ≤ |a * b| ≤ 2^1000`), `twoProdFMA rn a b = (p, err)` satisfies exact
  `p + err = a * b` with both outputs binary64.
-/
theorem twoProdFMA_exact (rn : Rat → Rat) (hrn : IsIEEE64Nearest rn) (a b : Rat)
    (ha : IsBinary64Val a) (hb : IsBinary64Val b)
    (hprod : a * b = 0 ∨
      ((1 : Rat) / ((2^968 : Nat) : Rat) ≤ ratAbs (a * b) ∧
       ratAbs (a * b) ≤ ((2^1000 : Nat) : Rat))) :
    let (p, err) := twoProdFMA rn a b
    p + err = a * b ∧ IsBinary64Val p ∧ IsBinary64Val err := by
  unfold twoProdFMA fmul64; dsimp only
  have h0b64 : IsBinary64Val 0 := ⟨0, 0, by decide, by decide, by decide, by simp⟩
  rcases hprod with hz | ⟨hlo, hhi⟩
  · rw [hz, nearest_exact_b64 hrn h0b64, Rat.sub_self, nearest_exact_b64 hrn h0b64, Rat.add_zero]
    exact ⟨rfl, h0b64, h0b64⟩
  · have hfin := Rat.le_trans hhi (r_pow2_le_f64Max 1000 (by decide))
    have hpB64 := hrn.val_b64 (a * b) hfin
    rcases b64_mult_canon ha with ⟨ma, hma⟩; rcases b64_mult_canon hb with ⟨mb, hmb⟩
    let ea := b64Exp a; let eb := b64Exp b; let ep := b64Exp (a * b)
    have ⟨eaLo, eaHi, eaGt, eaLt⟩ := b64Exp_bounds (isBinary64_le_max ha)
    have ⟨ebLo, ebHi, ebGt, ebLt⟩ := b64Exp_bounds (isBinary64_le_max hb)
    have hmab : ∃ m : Int, a * b = (m : Rat) * pow2Int (ea + eb) := ⟨ma * mb, by
      rw [hma, hmb, pow2Int_add, Rat.intCast_mul, Rat.mul_assoc (ma : Rat),
          ← Rat.mul_assoc (pow2Int ea), Rat.mul_comm (pow2Int ea) (mb : Rat),
          Rat.mul_assoc (mb : Rat), ← Rat.mul_assoc (ma : Rat)]⟩
    have habLt : ratAbs (a * b) < pow2Int (ea + eb + 106) := by
      rw [ratAbs_mul]
      have h1 := Rat.mul_pos ((Rat.lt_iff_sub_pos _ _).mp eaLt) (pow2Int_pos (eb + 53))
      rw [r_sub_mul] at h1
      have h2 := rat_lt_of_le_of_lt
        (rat_mul_le_mul_of_nonneg_left (Rat.le_of_lt ebLt) (ratAbs_nonneg a))
        ((Rat.lt_iff_sub_pos _ _).mpr h1)
      rwa [← pow2Int_add, show ea + 53 + (eb + 53) = ea + eb + 106 by
        rw [Int.add_assoc ea 53, Int.add_left_comm 53 eb, ← Int.add_assoc ea eb]; rfl] at h2
    have heabLo : -1074 ≤ ea + eb := Int.not_lt.mp fun hlt => by
      have hlt' : ea + eb + 106 ≤ -968 := Int.le_trans
        (Int.add_le_add_right (Int.le_sub_one_of_lt hlt) 106) (by decide)
      have hpow : pow2Int (-968) = (1 : Rat) / ((2^968 : Nat) : Rat) := by
        unfold pow2Int; rw [ite_eq_right (by decide)]; rfl
      exact Rat.not_le.mpr (rat_lt_of_lt_of_le habLt (hpow ▸ pow2Int_mono hlt')) hlo
    have heabHi : ea + eb ≤ 970 := by
      by_cases h1 : ea > -1074
      · by_cases h2 : eb > -1074
        · have hge : pow2Int (ea + eb + 104) ≤ ratAbs (a * b) := by
            rw [ratAbs_mul, show ea + eb + 104 = (ea + 52) + (eb + 52) by
              rw [Int.add_assoc ea 52, Int.add_left_comm 52 eb, ← Int.add_assoc ea eb]; rfl,
              pow2Int_add]
            exact Rat.le_trans (rat_mul_le_mul_of_nonneg_right (eaGt h1)
                (Rat.le_of_lt (pow2Int_pos _)))
              (rat_mul_le_mul_of_nonneg_left (ebGt h2) (ratAbs_nonneg a))
          have h1000 : pow2Int 1000 = ((2^1000 : Nat) : Rat) := by unfold pow2Int; rfl
          have hle := Int.not_lt.mp fun hlt =>
            Rat.not_le.mpr (pow2Int_lt_of_lt hlt) (Rat.le_trans hge (h1000 ▸ hhi))
          have h3 := Int.add_le_add_right hle (-104 : Int); rw [Int.add_neg_cancel_right] at h3
          exact Int.le_trans h3 (by decide)
        · exact Int.le_trans (Int.add_le_add eaHi (Int.not_lt.mp h2)) (by decide)
      · exact Int.le_trans (Int.add_le_add (Int.not_lt.mp h1) ebHi) (by decide)
    have hepLe : ep ≤ ea + eb + 53 := by
      have ⟨_, _, epGt, _⟩ := b64Exp_bounds hfin
      by_cases h : ep > -1074
      · have hltI : ep + 52 < ea + eb + 106 := Int.not_le.mp fun hge =>
          Rat.not_le.mpr (rat_lt_of_le_of_lt (epGt h) habLt) (pow2Int_mono hge)
        have h1 := Int.lt_iff_add_one_le.mp hltI; rw [Int.add_assoc] at h1
        exact Int.le_of_add_le_add_right (show ep + 53 ≤ (ea + eb + 53) + 53 by
          rwa [Int.add_assoc, show (53 : Int) + 53 = 106 from rfl])
      · exact Int.le_trans (Int.not_lt.mp h)
          (Int.le_trans heabLo (Int.le_add_of_nonneg_right (by decide)))
    have herrB64 : IsBinary64Val (a * b - rn (a * b)) := by
      by_cases hlt : ep < ea + eb
      · have habB64 : IsBinary64Val (a * b) := by
          have hstep : ep + 53 ≤ ea + eb + 52 := by
            have := Int.add_le_add_right (Int.lt_iff_add_one_le.mp hlt) 52
            rwa [Int.add_assoc] at this
          have h1 := rat_lt_of_lt_of_le (b64Exp_bounds hfin).2.2.2 (pow2Int_mono hstep)
          rw [← pow2Int_mul_52] at h1
          exact isBinary64_of_mult_lt heabLo heabHi hmab (rat_lt_of_lt_of_le h1
            (rat_mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr (by decide))
              (Rat.le_of_lt (pow2Int_pos _))))
        rw [nearest_exact_b64 hrn habB64, Rat.sub_self]; exact h0b64
      · rcases hrn.binade (a * b) hfin with ⟨kp, hkp, herr⟩
        have hm := mult_sub hmab (mult_of_le_exp ⟨kp, hkp⟩ (Int.not_lt.mp hlt))
        have herrLe : ratAbs (a * b - rn (a * b)) ≤ pow2Int (ea + eb + 52) := by
          rw [← Rat.neg_sub (rn (a * b)), ratAbs_neg]
          refine Rat.le_trans herr (Rat.le_trans (rat_mul_le_mul_of_nonneg_left
            (pow2Int_mono hepLe) (r_div_nonneg Rat.le_refl (by decide))) ?_)
          rw [pow2Int_half, show ea + eb + 53 - 1 = ea + eb + 52 by
            rw [Int.sub_eq_add_neg, Int.add_assoc]; rfl]; exact Rat.le_refl
        have hlt' : ratAbs (a * b - rn (a * b)) < ((2^53 + 1 : Int) : Rat) * pow2Int (ea + eb) := by
          rw [← pow2Int_mul_52] at herrLe
          refine rat_lt_of_le_of_lt herrLe ?_
          have hp := Rat.mul_pos ((Rat.lt_iff_sub_pos _ _).mp
            (Rat.intCast_lt_intCast.mpr (by decide : (2^52 : Int) < 2^53 + 1)))
            (pow2Int_pos (ea + eb))
          rw [r_sub_mul] at hp; exact (Rat.lt_iff_sub_pos _ _).mpr hp
        exact isBinary64_of_mult_lt heabLo heabHi hm hlt'
    rw [nearest_exact_b64 hrn herrB64]
    exact ⟨by rw [Rat.add_comm, r_sub_add_cancel], hpB64, herrB64⟩

end

end LeanQbe.T.Examples.Clipper2.Proofs
