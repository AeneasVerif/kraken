/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Init.Data.Rat.Basic
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Omega

/-!
# Zero-Mathlib Mathematical Real, Complex, & Ball Reference (`Flint/Ref/Real.lean`)

Pure-`Init` (`<= std3`, `0` `sorry`, zero Mathlib, zero C0/Kraken imports) mathematical model for
Arb ball arithmetic:
* `dyadicVal (mant exp : Int) : Rat` — exact dyadic rational `mant * 2^exp`
* `RatBall`, `RatBox`, `inBall`, `inBox` — rational midpoint-radius balls and complex boxes with
  soundness lemmas (`inBall_point`, `inBall_widen`, `inBall_neg`, `inBall_add`, `inBall_sub`,
  `inBall_mul`, `inBox_add`, `inBox_sub`, `inBox_conj`, `inBox_mul`)
* `RegSeq` & `CReal` — Bishop regular Cauchy reals (`|a_m - a_n| ≤ 1/2^m + 1/2^n`) quotiented by
  `RegSeq.Equiv`, forming an ordered field (`ofRat`, `add`, `neg`, `sub`, `mul`, `inv`, `div`,
  `le`, `CReal.inBall`) and `CComplex := CReal × CReal` (`re`, `im`, `cAdd`, `cSub`, `cMul`,
  `cConj`, `CComplex.inBox`)
* Genuine convergent rational-series / `Nat.sqrt` Cauchy definitions of `cLog2`, `cPi`, `cSqrt`,
  `cExp`, `cSin`, `cCos`, `cAtan`, `cAtanh`, and `cLog`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Ref

@[expose] public section

/-! ## 1. Dyadic Rationals, Powers of Two, & Rational Series -/

/-- Exact dyadic rational `mant * 2^exp` (`mant * 2^exp` for `exp ≥ 0`,
`mant / 2^(-exp)` for `exp < 0`). -/
def dyadicVal (mant : Int) (exp : Int) : Rat :=
  if 0 ≤ exp then (mant : Rat) * (2 : Rat) ^ exp.toNat
  else (mant : Rat) / (2 : Rat) ^ (-exp).toNat

/-- Unit dyadic step `1 / 2^n`. -/
def twoPowInv (n : Nat) : Rat := (1 : Rat) / (2 : Rat) ^ n

/-- Rational partial sum `∑_{k < n} f k`. -/
def ratSum (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => ratSum f n + f n

/-- Natural factorial `n!`. -/
def natFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

/-- Clamp a rational into `[lo, hi]`. -/
def clampRat (lo hi q : Rat) : Rat := max lo (min hi q)

end

/-! ## 2. Auxiliary `Rat` & Series Lemmas -/

private theorem nat_lt_two_pow (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih => have := @Nat.one_le_two_pow k; rw [Nat.pow_succ]; omega

private theorem natFact_pos (n : Nat) : 0 < natFact n := by
  induction n with
  | zero => decide
  | succ k ih => exact Nat.mul_pos (Nat.succ_pos k) ih

private theorem rat_two_pow_pos (n : Nat) : (0 : Rat) < (2 : Rat) ^ n :=
  Rat.pow_pos (by decide)

private theorem rat_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a / b := by
  rw [Rat.div_def]
  by_cases h0 : b = 0
  · subst h0; simp
  · exact Rat.mul_nonneg ha (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.lt_of_le_of_ne hb (Ne.symm h0))))

private theorem rat_div_le_div_right {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : a / c ≤ b / c := by
  rw [Rat.div_def, Rat.div_def]
  by_cases h0 : c = 0
  · subst h0; simp
  · exact Rat.mul_le_mul_of_nonneg_right h
      (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.lt_of_le_of_ne hc (Ne.symm h0))))

private theorem rat_div_le_iff {a b c : Rat} (hb : 0 < b) : a / b ≤ c ↔ a ≤ c * b :=
  ⟨fun h => by
    have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hb)
    rwa [Rat.div_mul_cancel (Rat.ne_of_gt hb)] at this,
   fun h => by
    have := rat_div_le_div_right h (Rat.le_of_lt hb)
    rwa [Rat.mul_div_cancel (Rat.ne_of_gt hb)] at this⟩

private theorem rat_le_div_iff {a b c : Rat} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b :=
  ⟨fun h => by
    have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hc)
    rwa [Rat.div_mul_cancel (Rat.ne_of_gt hc)] at this,
   fun h => by
    have := rat_div_le_div_right h (Rat.le_of_lt hc)
    rwa [Rat.mul_div_cancel (Rat.ne_of_gt hc)] at this⟩

private theorem rat_div_le_div_left {a b c : Rat} (ha : 0 ≤ a) (hb : 0 < b) (hbc : b ≤ c) :
    a / c ≤ a / b := by
  have hc : 0 < c := by grind
  rw [rat_div_le_iff hc, Rat.div_def, Rat.mul_assoc]
  have h1 : 1 ≤ b⁻¹ * c := by
    have := Rat.mul_le_mul_of_nonneg_left hbc (Rat.le_of_lt (Rat.inv_pos.mpr hb))
    rwa [Rat.inv_mul_cancel _ (Rat.ne_of_gt hb)] at this
  have := Rat.mul_le_mul_of_nonneg_left h1 ha; rwa [Rat.mul_one] at this

private theorem rat_pow_add (a : Rat) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Nat.add_succ, Rat.pow_succ, Rat.pow_succ, ih]; grind

private theorem rat_pow_le_pow {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) (n : Nat) :
    a ^ n ≤ b ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Rat.pow_succ, Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih ha)
      (Rat.mul_le_mul_of_nonneg_left hab (Rat.pow_nonneg (by grind)))

private theorem rat_one_pow (k : Nat) : (1 : Rat) ^ k = 1 := by
  induction k with
  | zero => rfl
  | succ j ih => rw [Rat.pow_succ, ih, Rat.mul_one]

private theorem rat_pow_mono {a : Rat} (ha : 1 ≤ a) {m n : Nat} (h : m ≤ n) : a ^ m ≤ a ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [rat_pow_add]
  have h1 : (1 : Rat) ≤ a ^ k := by
    have := rat_pow_le_pow (by decide : (0 : Rat) ≤ 1) ha k; rwa [rat_one_pow] at this
  have h0 : (0 : Rat) ≤ a ^ m := Rat.pow_nonneg (by grind)
  have := Rat.mul_le_mul_of_nonneg_left h1 h0; rwa [Rat.mul_one] at this

private theorem rat_abs_le_iff {x r : Rat} : x.abs ≤ r ↔ -r ≤ x ∧ x ≤ r := by
  unfold Rat.abs; split <;> grind

private theorem rat_abs_add_le (a b : Rat) : (a + b).abs ≤ a.abs + b.abs := by
  unfold Rat.abs; split <;> split <;> split <;> grind

private theorem rat_abs_sub_le (a b c : Rat) : (a - c).abs ≤ (a - b).abs + (b - c).abs := by
  have : a - c = (a - b) + (b - c) := by grind
  rw [this]; exact rat_abs_add_le _ _

private theorem rat_abs_mul (a b : Rat) : (a * b).abs = a.abs * b.abs := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · rw [Rat.abs_of_nonneg ha, Rat.abs_of_nonneg hb, Rat.abs_of_nonneg (Rat.mul_nonneg ha hb)]
  · have hle : a * b ≤ 0 := by have := Rat.mul_nonneg ha (show 0 ≤ -b by grind); grind
    rw [Rat.abs_of_nonpos hle, Rat.abs_of_nonneg ha, Rat.abs_of_nonpos (show b ≤ 0 by grind)]; grind
  · have hle : a * b ≤ 0 := by have := Rat.mul_nonneg (show 0 ≤ -a by grind) hb; grind
    rw [Rat.abs_of_nonpos hle, Rat.abs_of_nonpos (show a ≤ 0 by grind), Rat.abs_of_nonneg hb]; grind
  · have hnn : 0 ≤ a * b := by
      have := Rat.mul_nonneg (show 0 ≤ -a by grind) (show 0 ≤ -b by grind); grind
    rw [Rat.abs_of_nonneg hnn, Rat.abs_of_nonpos (show a ≤ 0 by grind),
      Rat.abs_of_nonpos (show b ≤ 0 by grind)]; grind

private theorem rat_abs_pow (a : Rat) (n : Nat) : (a ^ n).abs = a.abs ^ n := by
  induction n with
  | zero => simp [Rat.abs_of_nonneg (by decide : (0 : Rat) ≤ 1)]
  | succ k ih => rw [Rat.pow_succ, Rat.pow_succ, rat_abs_mul, ih]

private theorem rat_abs_inv (a : Rat) : a⁻¹.abs = a.abs⁻¹ := by
  by_cases ha : 0 ≤ a
  · by_cases h0 : a = 0
    · subst h0; simp
    · rw [Rat.abs_of_nonneg ha,
        Rat.abs_of_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.lt_of_le_of_ne ha (Ne.symm h0))))]
  · have hlt : a < 0 := by grind
    have hinv : (-a)⁻¹ = -(a⁻¹) := by
      apply Rat.inv_eq_of_mul_eq_one
      have := Rat.mul_inv_cancel a (Rat.ne_of_lt hlt); grind
    have hneg : a⁻¹ ≤ 0 := by
      have hp := Rat.inv_pos.mpr (show 0 < -a by grind); rw [hinv] at hp; grind
    rw [Rat.abs_of_nonpos hneg, Rat.abs_of_nonpos (Rat.le_of_lt hlt), hinv]

private theorem rat_abs_div (a b : Rat) : (a / b).abs = a.abs / b.abs := by
  rw [Rat.div_def, Rat.div_def, rat_abs_mul, rat_abs_inv]

private theorem rat_abs_le_natAbs_num (q : Rat) : q.abs ≤ (q.num.natAbs : Rat) := by
  rw [rat_abs_le_iff, Rat.le_iff, Rat.le_iff]
  have hd : (1 : Int) ≤ q.den := by have := q.den_pos; omega
  have h1 := Int.mul_le_mul_of_nonneg_left hd (show (0 : Int) ≤ q.num.natAbs by omega)
  simp only [Rat.neg_num, Rat.neg_den, Rat.num_natCast, Rat.den_natCast]
  have hn1 : -(q.num.natAbs : Int) * (q.den : Int) = -((q.num.natAbs : Int) * (q.den : Int)) :=
    Int.neg_mul ..
  omega

private theorem twoPowInv_pos (n : Nat) : 0 < twoPowInv n :=
  Rat.mul_pos (by decide) (Rat.inv_pos.mpr (rat_two_pow_pos n))

private theorem twoPowInv_nonneg (n : Nat) : 0 ≤ twoPowInv n := Rat.le_of_lt (twoPowInv_pos n)

private theorem rat_inv_one : (1 : Rat)⁻¹ = 1 := by
  rw [← Rat.one_mul (1 : Rat)⁻¹, Rat.mul_inv_cancel 1 (by decide)]

private theorem twoPowInv_zero : twoPowInv 0 = 1 := by
  unfold twoPowInv; rw [Rat.pow_zero, Rat.div_def, rat_inv_one, Rat.mul_one]

private theorem twoPowInv_add_self (n : Nat) :
    twoPowInv (n + 1) + twoPowInv (n + 1) = twoPowInv n := by
  unfold twoPowInv; rw [Rat.pow_succ, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]
  have := Rat.mul_inv_cancel (2 : Rat) (by decide); grind

private theorem twoPowInv_add (m n : Nat) : twoPowInv (m + n) = twoPowInv m * twoPowInv n := by
  unfold twoPowInv; rw [rat_pow_add, Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]; grind

private theorem twoPowInv_mul_pow (k n : Nat) :
    (2 : Rat) ^ k * twoPowInv (n + k) = twoPowInv n := by
  rw [twoPowInv_add]; unfold twoPowInv
  have := Rat.mul_inv_cancel ((2 : Rat) ^ k) (Rat.ne_of_gt (rat_two_pow_pos k))
  rw [Rat.div_def]; grind

private theorem twoPowInv_anti {m n : Nat} (h : m ≤ n) : twoPowInv n ≤ twoPowInv m :=
  rat_div_le_div_left (by decide) (rat_two_pow_pos m) (rat_pow_mono (by decide) h)

private theorem twoPowInv_le_of_pos {ε : Rat} (hε : 0 < ε) (c : Nat) :
    ∃ k : Nat, (c : Rat) * twoPowInv k < ε := by
  have hnum : 1 ≤ ε.num := by have := (Rat.lt_iff 0 ε).mp hε; simp at this; omega
  have hinv_le : (1 : Rat) / (ε.den : Rat) ≤ ε := by
    rw [rat_div_le_iff (Rat.natCast_pos.mpr ε.den_pos), Rat.le_iff]
    have hmul : (ε * (ε.den : Rat)) = (ε.num : Rat) := by
      have hd0 : (ε.den : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr ε.den_pos)
      calc
        ε * (ε.den : Rat) = ((ε.num : Rat) / (ε.den : Rat)) * (ε.den : Rat) := by
          rw [← Rat.mkRat_eq_div, Rat.mkRat_self]
        _ = (ε.num : Rat) := Rat.div_mul_cancel hd0
    rw [hmul, Rat.num_intCast, Rat.den_intCast]; simp; omega
  refine ⟨(c + 1) * ε.den, ?_⟩
  have hlt : (c : Rat) * twoPowInv ((c + 1) * ε.den) < (1 : Rat) / (ε.den : Rat) := by
    unfold twoPowInv
    rw [Rat.div_def, Rat.one_mul, ← Rat.div_def, Rat.div_lt_iff (rat_two_pow_pos _),
      Rat.div_def, Rat.one_mul, Rat.mul_comm, ← Rat.div_def,
      Rat.lt_div_iff (Rat.natCast_pos.mpr ε.den_pos)]
    have hnat : c * ε.den < 2 ^ ((c + 1) * ε.den) := by
      have h1 : c * ε.den < (c + 1) * ε.den := by
        rw [Nat.add_mul, Nat.one_mul]; have := ε.den_pos; omega
      exact Nat.lt_trans h1 (nat_lt_two_pow _)
    simpa [Rat.natCast_mul, Rat.natCast_pow] using Rat.natCast_lt_natCast.mpr hnat
  grind

private theorem le_of_forall_add_twoPowInv {a b : Rat} (c : Nat)
    (h : ∀ k : Nat, a ≤ b + (c : Rat) * twoPowInv k) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · obtain ⟨k, hk⟩ := twoPowInv_le_of_pos (show 0 < a - b by grind) c
    have := h k; grind

private theorem clampRat_bounds {lo hi : Rat} (h : lo ≤ hi) (q : Rat) :
    lo ≤ clampRat lo hi q ∧ clampRat lo hi q ≤ hi := by
  unfold clampRat; grind

private theorem clampRat_lip {lo hi : Rat} (h : lo ≤ hi) (a b : Rat) :
    (clampRat lo hi a - clampRat lo hi b).abs ≤ (a - b).abs := by
  unfold clampRat Rat.abs; split <;> split <;> grind

private theorem ratSum_sub_abs_le (f g : Nat → Rat) (hfg : ∀ k, (f k).abs ≤ g k)
    {m n : Nat} (hmn : m ≤ n) :
    (ratSum f n - ratSum f m).abs ≤ ratSum g n - ratSum g m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d with
  | zero => simp [Rat.sub_self]
  | succ k ih =>
    rw [Nat.add_succ, ratSum, ratSum]
    have hl : (ratSum f (m + k) + f (m + k)) - ratSum f m =
        (ratSum f (m + k) - ratSum f m) + f (m + k) := by grind
    rw [hl]; have := rat_abs_add_le (ratSum f (m + k) - ratSum f m) (f (m + k))
    have := hfg (m + k); grind

private theorem ratSum_twoPowInv_succ (n : Nat) :
    ratSum (fun k => twoPowInv (k + 1)) n = 1 - twoPowInv n := by
  induction n with
  | zero => simp [ratSum, twoPowInv_zero]; grind
  | succ k ih => rw [ratSum, ih]; have := twoPowInv_add_self k; grind

private theorem ratSum_twoPowInv_tail {m n : Nat} (_hmn : m ≤ n) :
    ratSum (fun k => twoPowInv (k + 1)) n - ratSum (fun k => twoPowInv (k + 1)) m ≤
      twoPowInv m := by
  rw [ratSum_twoPowInv_succ, ratSum_twoPowInv_succ]; have := twoPowInv_nonneg n; grind

private theorem ratSum_sub_eq (f g : Nat → Rat) (n : Nat) :
    ratSum f n - ratSum g n = ratSum (fun k => f k - g k) n := by
  induction n with
  | zero => simp [ratSum]; grind
  | succ k ih => rw [ratSum, ratSum, ratSum, ← ih]; grind

private theorem ratSum_scale (c : Rat) (f : Nat → Rat) (n : Nat) :
    ratSum (fun k => c * f k) n = c * ratSum f n := by
  induction n with
  | zero => simp [ratSum]
  | succ k ih => rw [ratSum, ratSum, ih]; grind

private theorem ratSum_lip_bound (f : Nat → Rat) (C : Rat) (hC : 0 ≤ C)
    (hf : ∀ k, (f k).abs ≤ C * twoPowInv (k + 1)) (N : Nat) : (ratSum f N).abs ≤ C := by
  have h1 := ratSum_sub_abs_le f (fun k => C * twoPowInv (k + 1)) hf (Nat.zero_le N)
  rw [ratSum, ratSum_scale, ratSum_scale, ratSum, ratSum_twoPowInv_succ] at h1
  have hnn := twoPowInv_nonneg N
  have := Rat.mul_le_mul_of_nonneg_left (show 1 - twoPowInv N ≤ 1 by grind) hC; grind

private theorem rat_pow_sub_abs_le {a b B : Rat} (ha : a.abs ≤ B) (hb : b.abs ≤ B) (n : Nat) :
    (a ^ n - b ^ n).abs ≤ (n : Rat) * (a - b).abs * B ^ (n - 1) := by
  have hB : 0 ≤ B := Rat.le_trans Rat.abs_nonneg ha
  induction n with
  | zero => simp [Rat.sub_self]
  | succ k ih =>
    cases k with
    | zero => simp
    | succ j =>
      let m := j + 1
      have hsplit : a ^ (m + 1) - b ^ (m + 1) = a * (a ^ m - b ^ m) + (a - b) * b ^ m := by
        rw [Rat.pow_succ, Rat.pow_succ]; grind
      rw [hsplit]
      have h1 : (a * (a ^ m - b ^ m)).abs ≤ (m : Rat) * (a - b).abs * B ^ m := by
        rw [rat_abs_mul]
        have hs := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ha Rat.abs_nonneg)
          (Rat.mul_le_mul_of_nonneg_left ih hB)
        have hpow : B * ((m : Rat) * (a - b).abs * B ^ (m - 1)) =
            (m : Rat) * (a - b).abs * B ^ m := by
          calc
            B * ((m : Rat) * (a - b).abs * B ^ (m - 1))
                = (m : Rat) * (a - b).abs * (B ^ (m - 1) * B) := by grind
            _ = (m : Rat) * (a - b).abs * B ^ m := by
              rw [← Rat.pow_succ, show m - 1 + 1 = m by omega]
        rwa [hpow] at hs
      have h2 : ((a - b) * b ^ m).abs ≤ (a - b).abs * B ^ m := by
        rw [rat_abs_mul, rat_abs_pow]
        exact Rat.mul_le_mul_of_nonneg_left (rat_pow_le_pow Rat.abs_nonneg hb m) Rat.abs_nonneg
      have := rat_abs_add_le (a * (a ^ m - b ^ m)) ((a - b) * b ^ m)
      have hcast : ((m + 1 : Nat) : Rat) = (m : Rat) + 1 := by rw [Rat.natCast_add]; rfl
      rw [hcast]; grind

private theorem pow_div_fact_le (B : Nat) (hB : 1 ≤ B) (k : Nat) :
    (B : Rat) ^ k / (natFact k : Rat) ≤ (((2 * B) ^ (2 * B) : Nat) : Rat) * twoPowInv k := by
  induction k with
  | zero =>
    simp only [Rat.pow_zero, natFact, Rat.natCast_ofNat, twoPowInv_zero, Rat.mul_one]
    have h1 := Rat.natCast_le_natCast.mpr (Nat.one_le_pow (2 * B) (2 * B) (by omega))
    have hdiv : (1 : Rat) / (1 : Rat) = 1 := by rw [Rat.div_def, rat_inv_one, Rat.mul_one]
    simpa [hdiv] using h1
  | succ n ih =>
    by_cases hle : n + 1 ≤ 2 * B
    · have h1 : (B : Rat) ^ (n + 1) / (natFact (n + 1) : Rat) ≤ (B : Rat) ^ (n + 1) := by
        have := rat_div_le_div_left (a := (B : Rat) ^ (n + 1)) (Rat.pow_nonneg Rat.natCast_nonneg)
          (by decide : (0 : Rat) < 1) (Rat.natCast_le_natCast.mpr (natFact_pos (n + 1)))
        have hinv1 : (1 : Rat)⁻¹ = 1 := rat_inv_one
        simpa [Rat.div_def, hinv1] using this
      have h2 : (B : Rat) ^ (n + 1) ≤ (B : Rat) ^ (2 * B) :=
        rat_pow_mono (Rat.natCast_le_natCast.mpr hB) hle
      have h3 : (B : Rat) ^ (2 * B) ≤ (((2 * B) ^ (2 * B) : Nat) : Rat) * twoPowInv (n + 1) := by
        unfold twoPowInv
        rw [Rat.div_def, Rat.one_mul, ← Rat.div_def, rat_le_div_iff (rat_two_pow_pos _)]
        have hnat : B ^ (2 * B) * 2 ^ (n + 1) ≤ (2 * B) ^ (2 * B) := by
          rw [Nat.mul_pow, Nat.mul_comm (2 ^ (2 * B))]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hle)
        simpa [Rat.natCast_mul, Rat.natCast_pow] using Rat.natCast_le_natCast.mpr hnat
      exact Rat.le_trans (Rat.le_trans h1 h2) h3
    · have hstep : (B : Rat) ^ (n + 1) / (natFact (n + 1) : Rat) =
          ((B : Rat) ^ n / (natFact n : Rat)) * ((B : Rat) / ((n + 1 : Nat) : Rat)) := by
        rw [Rat.pow_succ, natFact, Rat.natCast_mul, Rat.div_def, Rat.div_def, Rat.div_def,
          Rat.inv_mul_rev]; grind
      have hratio : (B : Rat) / ((n + 1 : Nat) : Rat) ≤ twoPowInv 1 := by
        unfold twoPowInv
        rw [Rat.pow_one, rat_div_le_iff (Rat.natCast_pos.mpr (Nat.succ_pos n)),
          Rat.div_def, Rat.one_mul, Rat.mul_comm, ← Rat.div_def,
          rat_le_div_iff (by decide : (0 : Rat) < 2)]
        simpa [Rat.natCast_mul] using Rat.natCast_le_natCast.mpr (show B * 2 ≤ n + 1 by omega)
      rw [hstep]
      have hmul := Rat.le_trans
        (Rat.mul_le_mul_of_nonneg_right ih (rat_div_nonneg Rat.natCast_nonneg Rat.natCast_nonneg))
        (Rat.mul_le_mul_of_nonneg_left hratio
          (Rat.mul_nonneg Rat.natCast_nonneg (twoPowInv_nonneg n)))
      rwa [Rat.mul_assoc, ← twoPowInv_add] at hmul

/-! ## 3. Dyadic Value Lemmas -/

public theorem dyadicVal_eq_zpow (mant exp : Int) :
    dyadicVal mant exp = (mant : Rat) * (2 : Rat) ^ exp := by
  unfold dyadicVal; split
  · have hexp : exp = (exp.toNat : Int) := by omega
    conv => rhs; rw [hexp, Rat.zpow_natCast]
  · have hexp : exp = -((-exp).toNat : Int) := by omega
    conv => rhs; rw [hexp, Rat.zpow_neg, Rat.zpow_natCast, ← Rat.div_def]

public theorem dyadicVal_zero (exp : Int) : dyadicVal 0 exp = 0 := by
  rw [dyadicVal_eq_zpow]; simp

public theorem dyadicVal_add_exp (mant e1 e2 : Int) :
    dyadicVal mant (e1 + e2) = dyadicVal mant e1 * (2 : Rat) ^ e2 := by
  rw [dyadicVal_eq_zpow, dyadicVal_eq_zpow, Rat.zpow_add (by decide)]; grind

public theorem dyadicVal_mul (m1 e1 m2 e2 : Int) :
    dyadicVal m1 e1 * dyadicVal m2 e2 = dyadicVal (m1 * m2) (e1 + e2) := by
  rw [dyadicVal_eq_zpow, dyadicVal_eq_zpow, dyadicVal_eq_zpow, Rat.intCast_mul,
    Rat.zpow_add (by decide)]; grind

/-! ## 4. Rational Balls & Complex Boxes -/

@[expose] public section

structure RatBall where
  mid : Rat
  rad : Rat
  rad_nonneg : 0 ≤ rad

structure RatBox where
  re : RatBall
  im : RatBall

def inBall (x : Rat) (b : RatBall) : Prop := b.mid - b.rad ≤ x ∧ x ≤ b.mid + b.rad
def inBox (z : Rat × Rat) (b : RatBox) : Prop := inBall z.1 b.re ∧ inBall z.2 b.im

def RatBall.point (x : Rat) : RatBall := ⟨x, 0, Rat.le_refl⟩
def RatBall.widen (b : RatBall) (δ : Rat) (hδ : 0 ≤ δ) : RatBall :=
  ⟨b.mid, b.rad + δ, Rat.add_nonneg b.rad_nonneg hδ⟩
def RatBall.neg (b : RatBall) : RatBall := ⟨-b.mid, b.rad, b.rad_nonneg⟩
def RatBall.add (a b : RatBall) : RatBall :=
  ⟨a.mid + b.mid, a.rad + b.rad, Rat.add_nonneg a.rad_nonneg b.rad_nonneg⟩
def RatBall.sub (a b : RatBall) : RatBall :=
  ⟨a.mid - b.mid, a.rad + b.rad, Rat.add_nonneg a.rad_nonneg b.rad_nonneg⟩
def RatBall.mul (a b : RatBall) : RatBall :=
  ⟨a.mid * b.mid, a.mid.abs * b.rad + b.mid.abs * a.rad + a.rad * b.rad,
   Rat.add_nonneg (Rat.add_nonneg (Rat.mul_nonneg Rat.abs_nonneg b.rad_nonneg)
     (Rat.mul_nonneg Rat.abs_nonneg a.rad_nonneg)) (Rat.mul_nonneg a.rad_nonneg b.rad_nonneg)⟩

def RatBox.neg (b : RatBox) : RatBox := ⟨b.re.neg, b.im.neg⟩
def RatBox.conj (b : RatBox) : RatBox := ⟨b.re, b.im.neg⟩
def RatBox.add (a b : RatBox) : RatBox := ⟨a.re.add b.re, a.im.add b.im⟩
def RatBox.sub (a b : RatBox) : RatBox := ⟨a.re.sub b.re, a.im.sub b.im⟩
def RatBox.mul (a b : RatBox) : RatBox :=
  ⟨(a.re.mul b.re).sub (a.im.mul b.im), (a.re.mul b.im).add (a.im.mul b.re)⟩

end

public theorem inBall_iff_abs {x : Rat} {b : RatBall} : inBall x b ↔ (x - b.mid).abs ≤ b.rad := by
  unfold inBall; rw [rat_abs_le_iff]; grind

public theorem inBall_point (x : Rat) : inBall x (RatBall.point x) := by
  rw [inBall_iff_abs]; simp [RatBall.point, Rat.sub_self]

public theorem inBall_widen {x : Rat} {b : RatBall} {δ : Rat} (hδ : 0 ≤ δ)
    (hx : inBall x b) : inBall x (b.widen δ hδ) := by
  rw [inBall_iff_abs] at hx ⊢; dsimp [RatBall.widen]; grind

public theorem inBall_neg {x : Rat} {b : RatBall} (hx : inBall x b) : inBall (-x) b.neg := by
  rw [inBall_iff_abs] at hx ⊢; dsimp [RatBall.neg]
  have : -x - -b.mid = -(x - b.mid) := by grind
  rw [this, Rat.abs_neg]; exact hx

public theorem inBall_add {x y : Rat} {a b : RatBall}
    (hx : inBall x a) (hy : inBall y b) : inBall (x + y) (a.add b) := by
  rw [inBall_iff_abs] at hx hy ⊢; dsimp [RatBall.add]
  have h : (x + y) - (a.mid + b.mid) = (x - a.mid) + (y - b.mid) := by grind
  rw [h]; have := rat_abs_add_le (x - a.mid) (y - b.mid); grind

public theorem inBall_sub {x y : Rat} {a b : RatBall}
    (hx : inBall x a) (hy : inBall y b) : inBall (x - y) (a.sub b) := by
  rw [Rat.sub_eq_add_neg]
  simpa [RatBall.add, RatBall.sub, RatBall.neg, Rat.sub_eq_add_neg] using
    inBall_add hx (inBall_neg hy)

public theorem inBall_mul {x y : Rat} {a b : RatBall}
    (hx : inBall x a) (hy : inBall y b) : inBall (x * y) (a.mul b) := by
  rw [inBall_iff_abs] at hx hy ⊢; dsimp [RatBall.mul]
  let dx := x - a.mid; let dy := y - b.mid
  have hxy : x * y - a.mid * b.mid = a.mid * dy + b.mid * dx + dx * dy := by grind
  rw [hxy]
  have h3 : (a.mid * dy).abs ≤ a.mid.abs * b.rad := by
    rw [rat_abs_mul]; exact Rat.mul_le_mul_of_nonneg_left hy Rat.abs_nonneg
  have h4 : (b.mid * dx).abs ≤ b.mid.abs * a.rad := by
    rw [rat_abs_mul]; exact Rat.mul_le_mul_of_nonneg_left hx Rat.abs_nonneg
  have h5 : (dx * dy).abs ≤ a.rad * b.rad := by
    rw [rat_abs_mul]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hx Rat.abs_nonneg)
      (Rat.mul_le_mul_of_nonneg_left hy a.rad_nonneg)
  have := rat_abs_add_le (a.mid * dy + b.mid * dx) (dx * dy)
  have := rat_abs_add_le (a.mid * dy) (b.mid * dx); grind

public theorem inBox_add {z w : Rat × Rat} {a b : RatBox}
    (hz : inBox z a) (hw : inBox w b) : inBox (z.1 + w.1, z.2 + w.2) (a.add b) :=
  ⟨inBall_add hz.1 hw.1, inBall_add hz.2 hw.2⟩

public theorem inBox_sub {z w : Rat × Rat} {a b : RatBox}
    (hz : inBox z a) (hw : inBox w b) : inBox (z.1 - w.1, z.2 - w.2) (a.sub b) :=
  ⟨inBall_sub hz.1 hw.1, inBall_sub hz.2 hw.2⟩

public theorem inBox_conj {z : Rat × Rat} {a : RatBox} (hz : inBox z a) :
    inBox (z.1, -z.2) a.conj := ⟨hz.1, inBall_neg hz.2⟩

public theorem inBox_mul {z w : Rat × Rat} {a b : RatBox}
    (hz : inBox z a) (hw : inBox w b) :
    inBox (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1) (a.mul b) :=
  ⟨inBall_sub (inBall_mul hz.1 hw.1) (inBall_mul hz.2 hw.2),
   inBall_add (inBall_mul hz.1 hw.2) (inBall_mul hz.2 hw.1)⟩

/-! ## 5. Regular Cauchy Reals (`RegSeq`, `CReal`) & Complex Numbers (`CComplex`) -/

@[expose] public section

structure RegSeq where
  approx : Nat → Rat
  regular : ∀ m n : Nat, (approx m - approx n).abs ≤ twoPowInv m + twoPowInv n

def RegSeq.Equiv (x y : RegSeq) : Prop :=
  ∀ n : Nat, (x.approx n - y.approx n).abs ≤ twoPowInv n + twoPowInv n

def RegSeq.Le (x y : RegSeq) : Prop :=
  ∀ n : Nat, x.approx n ≤ y.approx n + twoPowInv n + twoPowInv n

def RegSeq.boundExp (x : RegSeq) : Nat := (x.approx 0).num.natAbs + 2

def RegSeq.ofRat (q : Rat) : RegSeq where
  approx _ := q
  regular m n := by
    have := twoPowInv_nonneg m; have := twoPowInv_nonneg n; simp [Rat.sub_self]; grind

def RegSeq.neg (x : RegSeq) : RegSeq where
  approx n := -x.approx n
  regular m n := by
    have h : -x.approx m - -x.approx n = -(x.approx m - x.approx n) := by grind
    rw [h, Rat.abs_neg]; exact x.regular m n

def RegSeq.add (x y : RegSeq) : RegSeq where
  approx n := x.approx (n + 1) + y.approx (n + 1)
  regular m n := by
    have h : (x.approx (m + 1) + y.approx (m + 1)) - (x.approx (n + 1) + y.approx (n + 1)) =
        (x.approx (m + 1) - x.approx (n + 1)) + (y.approx (m + 1) - y.approx (n + 1)) := by grind
    rw [h]
    have := rat_abs_add_le (x.approx (m + 1) - x.approx (n + 1))
      (y.approx (m + 1) - y.approx (n + 1))
    have := x.regular (m + 1) (n + 1); have := y.regular (m + 1) (n + 1)
    have := twoPowInv_add_self m; have := twoPowInv_add_self n; grind

def RegSeq.sub (x y : RegSeq) : RegSeq := x.add y.neg

end

private theorem RegSeq.abs_le_pow_boundExp (x : RegSeq) (n : Nat) :
    (x.approx n).abs ≤ (2 : Rat) ^ x.boundExp := by
  have htri := rat_abs_add_le (x.approx 0) (x.approx n - x.approx 0)
  have heq : x.approx 0 + (x.approx n - x.approx 0) = x.approx n := by grind
  rw [heq] at htri
  have hr := x.regular n 0
  have hn : twoPowInv n ≤ 1 := twoPowInv_zero ▸ twoPowInv_anti (Nat.zero_le n)
  have hnum := rat_abs_le_natAbs_num (x.approx 0)
  have hpow : (x.boundExp : Rat) ≤ (2 : Rat) ^ x.boundExp := by
    have := Rat.natCast_le_natCast.mpr (Nat.le_of_lt (nat_lt_two_pow x.boundExp))
    rwa [Rat.natCast_pow] at this
  have hbe : (x.boundExp : Rat) = (x.approx 0).num.natAbs + 2 := by
    unfold RegSeq.boundExp; rw [Rat.natCast_add]; rfl
  have := twoPowInv_zero; grind

private theorem RegSeq.exists_bound (a : RegSeq) :
    ∃ B : Nat, ∀ m, (a.approx m).abs ≤ (B : Rat) :=
  ⟨2 ^ a.boundExp, fun m => by rw [Rat.natCast_pow]; exact a.abs_le_pow_boundExp m⟩

public def RegSeq.mul (x y : RegSeq) : RegSeq where
  approx n :=
    let k := max x.boundExp y.boundExp + 1
    x.approx (n + k) * y.approx (n + k)
  regular m n := by
    dsimp only; let k := max x.boundExp y.boundExp + 1
    have hxm : (x.approx (m + k)).abs ≤ (2 : Rat) ^ (k - 1) :=
      Rat.le_trans (x.abs_le_pow_boundExp _) (rat_pow_mono (by decide) (by omega))
    have hyn : (y.approx (n + k)).abs ≤ (2 : Rat) ^ (k - 1) :=
      Rat.le_trans (y.abs_le_pow_boundExp _) (rat_pow_mono (by decide) (by omega))
    have hdiff : x.approx (m + k) * y.approx (m + k) - x.approx (n + k) * y.approx (n + k) =
        x.approx (m + k) * (y.approx (m + k) - y.approx (n + k)) +
        (x.approx (m + k) - x.approx (n + k)) * y.approx (n + k) := by grind
    rw [hdiff]
    have ht1 : (x.approx (m + k) * (y.approx (m + k) - y.approx (n + k))).abs ≤
        (2 : Rat) ^ (k - 1) * (twoPowInv (m + k) + twoPowInv (n + k)) := by
      rw [rat_abs_mul]
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hxm Rat.abs_nonneg)
        (Rat.mul_le_mul_of_nonneg_left (y.regular (m + k) (n + k))
          (Rat.le_of_lt (rat_two_pow_pos _)))
    have ht2 : ((x.approx (m + k) - x.approx (n + k)) * y.approx (n + k)).abs ≤
        (2 : Rat) ^ (k - 1) * (twoPowInv (m + k) + twoPowInv (n + k)) := by
      rw [rat_abs_mul, Rat.mul_comm]
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hyn Rat.abs_nonneg)
        (Rat.mul_le_mul_of_nonneg_left (x.regular (m + k) (n + k))
          (Rat.le_of_lt (rat_two_pow_pos _)))
    have hkpow : (2 : Rat) ^ (k - 1) + (2 : Rat) ^ (k - 1) = (2 : Rat) ^ k := by
      calc
        (2 : Rat) ^ (k - 1) + (2 : Rat) ^ (k - 1) = (2 : Rat) ^ (k - 1) * 2 := by grind
        _ = (2 : Rat) ^ k := by rw [← Rat.pow_succ, show k - 1 + 1 = k by omega]
    have hsum : (2 : Rat) ^ (k - 1) * (twoPowInv (m + k) + twoPowInv (n + k)) +
        (2 : Rat) ^ (k - 1) * (twoPowInv (m + k) + twoPowInv (n + k)) =
        (2 : Rat) ^ k * twoPowInv (m + k) + (2 : Rat) ^ k * twoPowInv (n + k) := by
      rw [← Rat.add_mul, hkpow, Rat.mul_add]
    have := twoPowInv_mul_pow k m; have := twoPowInv_mul_pow k n
    have := rat_abs_add_le (x.approx (m + k) * (y.approx (m + k) - y.approx (n + k)))
      ((x.approx (m + k) - x.approx (n + k)) * y.approx (n + k))
    grind

private def RegSeq.Close (x : RegSeq) (f : Nat → Rat) : Prop :=
  ∃ C : Nat, ∀ m : Nat, (x.approx m - f m).abs ≤ (C : Rat) * twoPowInv m

private theorem RegSeq.close_self (x : RegSeq) : x.Close x.approx :=
  ⟨0, fun _ => by simp [Rat.sub_self]⟩

private theorem RegSeq.close_shift (x : RegSeq) (d : Nat) :
    x.Close (fun m => x.approx (m + d)) :=
  ⟨2, fun m => by
    have := x.regular m (m + d); have := twoPowInv_anti (show m ≤ m + d by omega); grind⟩

private theorem RegSeq.close_of_close_add {x y : RegSeq} {f g : Nat → Rat}
    (hx : x.Close f) (hy : y.Close g) : (x.add y).Close (fun m => f m + g m) := by
  obtain ⟨Cx, hCx⟩ := hx; obtain ⟨Cy, hCy⟩ := hy
  refine ⟨Cx + Cy + 4, fun m => ?_⟩
  change ((x.approx (m + 1) + y.approx (m + 1)) - (f m + g m)).abs ≤ _
  have heq : (x.approx (m + 1) + y.approx (m + 1)) - (f m + g m) =
      ((x.approx (m + 1) - x.approx m) + (x.approx m - f m)) +
      ((y.approx (m + 1) - y.approx m) + (y.approx m - g m)) := by grind
  rw [heq]
  have := rat_abs_add_le ((x.approx (m + 1) - x.approx m) + (x.approx m - f m))
    ((y.approx (m + 1) - y.approx m) + (y.approx m - g m))
  have := rat_abs_add_le (x.approx (m + 1) - x.approx m) (x.approx m - f m)
  have := rat_abs_add_le (y.approx (m + 1) - y.approx m) (y.approx m - g m)
  have := x.regular (m + 1) m; have := y.regular (m + 1) m
  have := hCx m; have := hCy m; have := twoPowInv_anti (show m ≤ m + 1 by omega)
  simp only [Rat.natCast_add]; grind

private theorem RegSeq.close_of_close_mul {x y : RegSeq} {f g : Nat → Rat}
    (hx : x.Close f) (hy : y.Close g)
    (hfb : ∃ Bf : Nat, ∀ m, (f m).abs ≤ (Bf : Rat))
    (hgb : ∃ Bg : Nat, ∀ m, (g m).abs ≤ (Bg : Rat)) :
    (x.mul y).Close (fun m => f m * g m) := by
  obtain ⟨Cx, hCx⟩ := hx; obtain ⟨Cy, hCy⟩ := hy
  obtain ⟨Bf, _⟩ := hfb; obtain ⟨Bg, hBg⟩ := hgb
  let k := max x.boundExp y.boundExp + 1; let B := max (2 ^ x.boundExp) (max Bf Bg)
  refine ⟨B * (Cx + Cy + 4), fun m => ?_⟩
  change (x.approx (m + k) * y.approx (m + k) - f m * g m).abs ≤ _
  have hsplit : x.approx (m + k) * y.approx (m + k) - f m * g m =
      x.approx (m + k) * (y.approx (m + k) - g m) + (x.approx (m + k) - f m) * g m := by grind
  rw [hsplit]
  have hxB : (x.approx (m + k)).abs ≤ (B : Rat) := by
    have := Rat.natCast_le_natCast.mpr (Nat.le_max_left (2 ^ x.boundExp) (max Bf Bg))
    rw [Rat.natCast_pow] at this; exact Rat.le_trans (x.abs_le_pow_boundExp _) this
  have hgB : (g m).abs ≤ (B : Rat) :=
    Rat.le_trans (hBg m) (Rat.natCast_le_natCast.mpr
      (Nat.le_trans (Nat.le_max_right Bf Bg) (Nat.le_max_right _ _)))
  have hdx : (x.approx (m + k) - f m).abs ≤ ((Cx + 2 : Nat) : Rat) * twoPowInv m := by
    have := rat_abs_sub_le (x.approx (m + k)) (x.approx m) (f m)
    have := x.regular (m + k) m; have := hCx m
    have := twoPowInv_anti (show m ≤ m + k by omega); simp only [Rat.natCast_add]; grind
  have hdy : (y.approx (m + k) - g m).abs ≤ ((Cy + 2 : Nat) : Rat) * twoPowInv m := by
    have := rat_abs_sub_le (y.approx (m + k)) (y.approx m) (g m)
    have := y.regular (m + k) m; have := hCy m
    have := twoPowInv_anti (show m ≤ m + k by omega); simp only [Rat.natCast_add]; grind
  have ht1 : (x.approx (m + k) * (y.approx (m + k) - g m)).abs ≤
      (B : Rat) * (((Cy + 2 : Nat) : Rat) * twoPowInv m) := by
    rw [rat_abs_mul]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hxB Rat.abs_nonneg)
      (Rat.mul_le_mul_of_nonneg_left hdy Rat.natCast_nonneg)
  have ht2 : ((x.approx (m + k) - f m) * g m).abs ≤
      (B : Rat) * (((Cx + 2 : Nat) : Rat) * twoPowInv m) := by
    rw [rat_abs_mul, Rat.mul_comm]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hgB Rat.abs_nonneg)
      (Rat.mul_le_mul_of_nonneg_left hdx Rat.natCast_nonneg)
  have := rat_abs_add_le (x.approx (m + k) * (y.approx (m + k) - g m))
    ((x.approx (m + k) - f m) * g m)
  simp only [Rat.natCast_mul, Rat.natCast_add] at ht1 ht2 ⊢; grind

private theorem RegSeq.equiv_of_close {x y : RegSeq} {f : Nat → Rat}
    (hx : x.Close f) (hy : y.Close f) : x.Equiv y := by
  obtain ⟨Cx, hCx⟩ := hx; obtain ⟨Cy, hCy⟩ := hy; intro n
  apply le_of_forall_add_twoPowInv (2 + Cx + Cy); intro m
  have := x.regular n m; have := hCx m; have := hCy m; have := y.regular m n
  have := rat_abs_sub_le (x.approx n) (x.approx m) (y.approx n)
  have := rat_abs_sub_le (x.approx m) (f m) (y.approx n)
  have := rat_abs_sub_le (f m) (y.approx m) (y.approx n)
  have : (f m - y.approx m).abs = (y.approx m - f m).abs := Rat.abs_sub_comm
  simp only [Rat.natCast_add]; grind

private theorem RegSeq.le_refl (x : RegSeq) : x.Le x := fun n => by
  have := twoPowInv_nonneg n; grind

private theorem RegSeq.le_trans {x y z : RegSeq} (hxy : x.Le y) (hyz : y.Le z) : x.Le z := by
  intro n; apply le_of_forall_add_twoPowInv 6; intro k
  have := (rat_abs_le_iff.mp (x.regular n k)).2; have := hxy k; have := hyz k
  have := (rat_abs_le_iff.mp (z.regular k n)).2; grind

private theorem RegSeq.equiv_iff_le (x y : RegSeq) : x.Equiv y ↔ x.Le y ∧ y.Le x := by
  unfold RegSeq.Equiv RegSeq.Le
  constructor
  · intro h; constructor <;> intro n <;> have := rat_abs_le_iff.mp (h n) <;> grind
  · rintro ⟨h1, h2⟩ n; rw [rat_abs_le_iff]; have := h1 n; have := h2 n; grind

public theorem RegSeq.equiv_refl (x : RegSeq) : x.Equiv x :=
  (RegSeq.equiv_iff_le x x).mpr ⟨RegSeq.le_refl x, RegSeq.le_refl x⟩

public theorem RegSeq.equiv_symm {x y : RegSeq} (h : x.Equiv y) : y.Equiv x :=
  (RegSeq.equiv_iff_le y x).mpr ((RegSeq.equiv_iff_le x y).mp h).symm

public theorem RegSeq.equiv_trans {x y z : RegSeq} (hxy : x.Equiv y) (hyz : y.Equiv z) :
    x.Equiv z := by
  have ⟨h1, h2⟩ := (RegSeq.equiv_iff_le x y).mp hxy
  have ⟨h3, h4⟩ := (RegSeq.equiv_iff_le y z).mp hyz
  exact (RegSeq.equiv_iff_le x z).mpr ⟨RegSeq.le_trans h1 h3, RegSeq.le_trans h4 h2⟩

private theorem RegSeq.close_of_equiv {x y : RegSeq} (h : x.Equiv y) : x.Close y.approx :=
  ⟨2, fun m => by have := h m; grind⟩

private theorem RegSeq.neg_congr {x y : RegSeq} (h : x.Equiv y) : x.neg.Equiv y.neg := fun n => by
  have heq : -x.approx n - -y.approx n = -(x.approx n - y.approx n) := by grind
  change (-x.approx n - -y.approx n).abs ≤ _; rw [heq, Rat.abs_neg]; exact h n

private theorem RegSeq.add_congr {x1 x2 y1 y2 : RegSeq}
    (hx : x1.Equiv x2) (hy : y1.Equiv y2) : (x1.add y1).Equiv (x2.add y2) :=
  RegSeq.equiv_of_close
    (RegSeq.close_of_close_add (RegSeq.close_of_equiv hx) (RegSeq.close_of_equiv hy))
    (RegSeq.close_of_close_add x2.close_self y2.close_self)

private theorem RegSeq.mul_congr {x1 x2 y1 y2 : RegSeq}
    (hx : x1.Equiv x2) (hy : y1.Equiv y2) : (x1.mul y1).Equiv (x2.mul y2) :=
  RegSeq.equiv_of_close
    (RegSeq.close_of_close_mul (RegSeq.close_of_equiv hx) (RegSeq.close_of_equiv hy)
      x2.exists_bound y2.exists_bound)
    (RegSeq.close_of_close_mul x2.close_self y2.close_self x2.exists_bound y2.exists_bound)

private theorem RegSeq.le_congr {x1 x2 y1 y2 : RegSeq}
    (hx : x1.Equiv x2) (hy : y1.Equiv y2) : x1.Le y1 = x2.Le y2 := by
  have ⟨hx1, hx2⟩ := (RegSeq.equiv_iff_le x1 x2).mp hx
  have ⟨hy1, hy2⟩ := (RegSeq.equiv_iff_le y1 y2).mp hy
  exact propext ⟨fun h => RegSeq.le_trans hx2 (RegSeq.le_trans h hy1),
    fun h => RegSeq.le_trans hx1 (RegSeq.le_trans h hy2)⟩

@[expose] public section

instance RegSeq.setoid : Setoid RegSeq where
  r := RegSeq.Equiv
  iseqv := ⟨RegSeq.equiv_refl, RegSeq.equiv_symm, RegSeq.equiv_trans⟩

/-- Exact Cauchy real numbers `ℝ` constructed purely over `Init.Data.Rat`. -/
abbrev CReal : Type := Quotient RegSeq.setoid

def CReal.ofRat (q : Rat) : CReal := Quotient.mk RegSeq.setoid (RegSeq.ofRat q)

instance (n : Nat) : OfNat CReal n := ⟨CReal.ofRat n⟩
instance : IntCast CReal := ⟨fun z => CReal.ofRat z⟩
instance : NatCast CReal := ⟨fun n => CReal.ofRat n⟩

end

public section

def CReal.neg : CReal → CReal :=
  Quotient.lift (fun x => Quotient.mk RegSeq.setoid x.neg)
    (fun _ _ h => Quotient.sound (RegSeq.neg_congr h))

def CReal.add : CReal → CReal → CReal :=
  Quotient.lift₂ (fun x y => Quotient.mk RegSeq.setoid (x.add y))
    (fun _ _ _ _ hx hy => Quotient.sound (RegSeq.add_congr hx hy))

def CReal.sub (x y : CReal) : CReal := CReal.add x (CReal.neg y)

def CReal.mul : CReal → CReal → CReal :=
  Quotient.lift₂ (fun x y => Quotient.mk RegSeq.setoid (x.mul y))
    (fun _ _ _ _ hx hy => Quotient.sound (RegSeq.mul_congr hx hy))

def CReal.le : CReal → CReal → Prop :=
  Quotient.lift₂ RegSeq.Le (fun _ _ _ _ hx hy => RegSeq.le_congr hx hy)

instance : Neg CReal := ⟨CReal.neg⟩
instance : Add CReal := ⟨CReal.add⟩
instance : Sub CReal := ⟨CReal.sub⟩
instance : Mul CReal := ⟨CReal.mul⟩
instance : LE CReal := ⟨CReal.le⟩
instance : LT CReal := ⟨fun x y => x ≤ y ∧ x ≠ y⟩

end

@[expose] public section

def CReal.inBall (x : CReal) (b : RatBall) : Prop :=
  CReal.ofRat (b.mid - b.rad) ≤ x ∧ x ≤ CReal.ofRat (b.mid + b.rad)

abbrev CComplex : Type := CReal × CReal

def CComplex.re (z : CComplex) : CReal := z.1
def CComplex.im (z : CComplex) : CReal := z.2
def CComplex.cAdd (z w : CComplex) : CComplex := (z.1 + w.1, z.2 + w.2)
def CComplex.cSub (z w : CComplex) : CComplex := (z.1 - w.1, z.2 - w.2)
def CComplex.cMul (z w : CComplex) : CComplex := (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)
def CComplex.cConj (z : CComplex) : CComplex := (z.1, -z.2)
def CComplex.inBox (z : CComplex) (b : RatBox) : Prop :=
  CReal.inBall z.1 b.re ∧ CReal.inBall z.2 b.im

end

private noncomputable def CReal.rep (x : CReal) : RegSeq :=
  Classical.choose (Quotient.exists_rep x)

private theorem CReal.mk_rep (x : CReal) : Quotient.mk RegSeq.setoid (CReal.rep x) = x :=
  Classical.choose_spec (Quotient.exists_rep x)

/-! ## 6. Ordered Field & Ball-Inclusion Theorems on `CReal` & `CComplex` -/

public theorem CReal.le_refl (x : CReal) : x ≤ x := by
  induction x using Quotient.ind with | _ a =>
  exact RegSeq.le_refl a

public theorem CReal.le_trans {x y z : CReal} : x ≤ y → y ≤ z → x ≤ z := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  induction z using Quotient.ind with | _ c =>
  exact RegSeq.le_trans

public theorem CReal.le_antisymm {x y : CReal} : x ≤ y → y ≤ x → x = y := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  intro h1 h2; exact Quotient.sound ((RegSeq.equiv_iff_le a b).mpr ⟨h1, h2⟩)

public theorem CReal.le_total (x y : CReal) : x ≤ y ∨ y ≤ x := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  apply Classical.byContradiction; intro hnot
  have hex1 : ∃ n1, b.approx n1 + twoPowInv n1 + twoPowInv n1 < a.approx n1 := by
    apply Classical.byContradiction; intro hall; apply hnot; left; intro n
    apply Classical.byContradiction; intro hlt; exact hall ⟨n, Rat.not_le.mp hlt⟩
  have hex2 : ∃ n2, a.approx n2 + twoPowInv n2 + twoPowInv n2 < b.approx n2 := by
    apply Classical.byContradiction; intro hall; apply hnot; right; intro n
    apply Classical.byContradiction; intro hlt; exact hall ⟨n, Rat.not_le.mp hlt⟩
  obtain ⟨n1, hn1⟩ := hex1; obtain ⟨n2, hn2⟩ := hex2
  have := (rat_abs_le_iff.mp (a.regular n1 n2)).2
  have := (rat_abs_le_iff.mp (b.regular n2 n1)).2; grind

public theorem CReal.ofRat_le_iff (p q : Rat) : CReal.ofRat p ≤ CReal.ofRat q ↔ p ≤ q := by
  constructor
  · intro h; apply le_of_forall_add_twoPowInv 2; intro k
    have : p ≤ q + twoPowInv k + twoPowInv k := h k; grind
  · intro h n; change p ≤ q + twoPowInv n + twoPowInv n; have := twoPowInv_nonneg n; grind

public theorem CReal.ofRat_add (p q : Rat) :
    CReal.ofRat (p + q) = CReal.ofRat p + CReal.ofRat q := Quotient.sound (RegSeq.equiv_refl _)

public theorem CReal.ofRat_neg (p : Rat) : CReal.ofRat (-p) = -CReal.ofRat p :=
  Quotient.sound (RegSeq.equiv_refl _)

public theorem CReal.sub_eq_add_neg (x y : CReal) : x - y = x + -y := by
  show CReal.sub x y = CReal.add x (CReal.neg y)
  unfold CReal.sub; rfl

public theorem CReal.ofRat_sub (p q : Rat) :
    CReal.ofRat (p - q) = CReal.ofRat p - CReal.ofRat q := by
  rw [CReal.sub_eq_add_neg, Rat.sub_eq_add_neg, CReal.ofRat_add, CReal.ofRat_neg]

public theorem CReal.ofRat_mul (p q : Rat) :
    CReal.ofRat (p * q) = CReal.ofRat p * CReal.ofRat q := Quotient.sound (RegSeq.equiv_refl _)

public theorem CReal.add_comm (x y : CReal) : x + y = y + x := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  exact Quotient.sound (RegSeq.equiv_of_close
    (RegSeq.close_of_close_add a.close_self b.close_self)
    (by simpa [Rat.add_comm] using RegSeq.close_of_close_add b.close_self a.close_self))

public theorem CReal.add_assoc (x y z : CReal) : (x + y) + z = x + (y + z) := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  induction z using Quotient.ind with | _ c =>
  exact Quotient.sound (RegSeq.equiv_of_close
    (RegSeq.close_of_close_add (RegSeq.close_of_close_add a.close_self b.close_self) c.close_self)
    (by simpa [Rat.add_assoc] using
      RegSeq.close_of_close_add a.close_self (RegSeq.close_of_close_add b.close_self c.close_self)))

public theorem CReal.zero_add (x : CReal) : (0 : CReal) + x = x := by
  induction x using Quotient.ind with | _ a =>
  exact Quotient.sound fun n => by
    change ((0 + a.approx (n + 1)) - a.approx n).abs ≤ _
    rw [Rat.zero_add]; have := a.regular (n + 1) n
    have := twoPowInv_anti (show n ≤ n + 1 by omega); grind

public theorem CReal.add_zero (x : CReal) : x + (0 : CReal) = x := by
  rw [CReal.add_comm, CReal.zero_add]

public theorem CReal.add_neg_cancel (x : CReal) : x + -x = 0 := by
  induction x using Quotient.ind with | _ a =>
  exact Quotient.sound fun n => by
    change ((a.approx (n + 1) + -a.approx (n + 1)) - 0).abs ≤ _
    have := twoPowInv_nonneg n; simp [Rat.add_neg_cancel, Rat.sub_self]; grind

public theorem CReal.neg_add_cancel (x : CReal) : -x + x = 0 := by
  rw [CReal.add_comm, CReal.add_neg_cancel]

public theorem CReal.mul_comm (x y : CReal) : x * y = y * x := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  exact Quotient.sound fun n => by
    change (a.approx (n + (max a.boundExp b.boundExp + 1)) *
      b.approx (n + (max a.boundExp b.boundExp + 1)) -
      b.approx (n + (max b.boundExp a.boundExp + 1)) *
      a.approx (n + (max b.boundExp a.boundExp + 1))).abs ≤ _
    rw [Nat.max_comm b.boundExp a.boundExp, Rat.mul_comm (b.approx _), Rat.sub_self, Rat.abs_zero]
    have := twoPowInv_nonneg n; grind

public theorem CReal.one_mul (x : CReal) : (1 : CReal) * x = x := by
  induction x using Quotient.ind with | _ a =>
  exact Quotient.sound fun n => by
    change (1 * a.approx (n + (max (RegSeq.ofRat 1).boundExp a.boundExp + 1)) -
      a.approx n).abs ≤ _
    rw [Rat.one_mul]
    have := a.regular (n + (max (RegSeq.ofRat 1).boundExp a.boundExp + 1)) n
    have := twoPowInv_anti (show n ≤ n + (max (RegSeq.ofRat 1).boundExp a.boundExp + 1) by omega)
    grind

public theorem CReal.mul_one (x : CReal) : x * (1 : CReal) = x := by
  rw [CReal.mul_comm, CReal.one_mul]

public theorem CReal.mul_assoc (x y z : CReal) : (x * y) * z = x * (y * z) := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  induction z using Quotient.ind with | _ c =>
  have hmulB : ∀ u v : RegSeq, ∃ B : Nat, ∀ m, (u.approx m * v.approx m).abs ≤ (B : Rat) :=
    fun u v => ⟨2 ^ u.boundExp * 2 ^ v.boundExp, fun m => by
      rw [rat_abs_mul, Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_pow]
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (u.abs_le_pow_boundExp m) Rat.abs_nonneg)
        (Rat.mul_le_mul_of_nonneg_left (v.abs_le_pow_boundExp m)
          (Rat.le_of_lt (rat_two_pow_pos _)))⟩
  have hR := RegSeq.close_of_close_mul a.close_self
    (RegSeq.close_of_close_mul b.close_self c.close_self b.exists_bound c.exists_bound)
    a.exists_bound (hmulB b c)
  exact Quotient.sound (RegSeq.equiv_of_close
    (RegSeq.close_of_close_mul
      (RegSeq.close_of_close_mul a.close_self b.close_self a.exists_bound b.exists_bound)
      c.close_self (hmulB a b) c.exists_bound)
    (by simpa [Rat.mul_assoc] using hR))

public theorem CReal.mul_add (x y z : CReal) : x * (y + z) = x * y + x * z := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  induction z using Quotient.ind with | _ c =>
  have hbc : ∃ B : Nat, ∀ m, (b.approx m + c.approx m).abs ≤ (B : Rat) :=
    ⟨2 ^ b.boundExp + 2 ^ c.boundExp, fun m => by
      rw [Rat.natCast_add, Rat.natCast_pow, Rat.natCast_pow]
      have := rat_abs_add_le (b.approx m) (c.approx m)
      have := b.abs_le_pow_boundExp m; have := c.abs_le_pow_boundExp m; grind⟩
  have hR := RegSeq.close_of_close_add
    (RegSeq.close_of_close_mul a.close_self b.close_self a.exists_bound b.exists_bound)
    (RegSeq.close_of_close_mul a.close_self c.close_self a.exists_bound c.exists_bound)
  exact Quotient.sound (RegSeq.equiv_of_close
    (RegSeq.close_of_close_mul a.close_self
      (RegSeq.close_of_close_add b.close_self c.close_self) a.exists_bound hbc)
    (by simpa [Rat.mul_add] using hR))

public theorem CReal.add_mul (x y z : CReal) : (x + y) * z = x * z + y * z := by
  rw [CReal.mul_comm, CReal.mul_add, CReal.mul_comm z, CReal.mul_comm z]

public theorem CReal.add_le_add_left {x y : CReal} (c : CReal) (h : x ≤ y) : c + x ≤ c + y := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ d =>
  intro n; have := h (n + 1); have := twoPowInv_add_self n; have := twoPowInv_nonneg n
  change d.approx (n + 1) + a.approx (n + 1) ≤
    d.approx (n + 1) + b.approx (n + 1) + twoPowInv n + twoPowInv n; grind

public theorem CReal.add_le_add_right {x y : CReal} (c : CReal) (h : x ≤ y) : x + c ≤ y + c := by
  rw [CReal.add_comm x c, CReal.add_comm y c]; exact CReal.add_le_add_left c h

public theorem CReal.neg_le_neg {x y : CReal} (h : x ≤ y) : -y ≤ -x := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  intro n; have := h n; change -b.approx n ≤ -a.approx n + twoPowInv n + twoPowInv n; grind

public theorem CReal.mul_nonneg {x y : CReal} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  intro n; let k := max a.boundExp b.boundExp + 1; let j := n + k
  change (0 : Rat) ≤ a.approx j * b.approx j + twoPowInv n + twoPowInv n
  have h2 : twoPowInv j + twoPowInv j = twoPowInv (j - 1) := by
    have hj : j = (j - 1) + 1 := by omega
    rw [hj]; exact twoPowInv_add_self (j - 1)
  have ha0 : 0 ≤ a.approx j + twoPowInv (j - 1) := by have := hx j; change 0 ≤ _ at this; grind
  have hb0 : 0 ≤ b.approx j + twoPowInv (j - 1) := by have := hy j; change 0 ≤ _ at this; grind
  have hnn := twoPowInv_nonneg n
  have hstep : (2 : Rat) ^ (k - 1) * twoPowInv (j - 1) = twoPowInv n := by
    have : j - 1 = n + (k - 1) := by omega
    rw [this, twoPowInv_mul_pow]
  by_cases ha : 0 ≤ a.approx j <;> by_cases hb : 0 ≤ b.approx j
  · have := Rat.mul_nonneg ha hb; grind
  · have haB : a.approx j ≤ (2 : Rat) ^ (k - 1) :=
      Rat.le_trans (rat_abs_le_iff.mp Rat.le_refl).2
        (Rat.le_trans (a.abs_le_pow_boundExp j) (rat_pow_mono (by decide) (by omega)))
    have := Rat.mul_le_mul_of_nonneg_left (show -b.approx j ≤ twoPowInv (j - 1) by grind) ha
    have := Rat.mul_le_mul_of_nonneg_right haB (twoPowInv_nonneg (j - 1)); grind
  · have hbB : b.approx j ≤ (2 : Rat) ^ (k - 1) :=
      Rat.le_trans (rat_abs_le_iff.mp Rat.le_refl).2
        (Rat.le_trans (b.abs_le_pow_boundExp j) (rat_pow_mono (by decide) (by omega)))
    have := Rat.mul_le_mul_of_nonneg_right (show -a.approx j ≤ twoPowInv (j - 1) by grind) hb
    have := Rat.mul_le_mul_of_nonneg_left hbB (twoPowInv_nonneg (j - 1)); grind
  · have := Rat.mul_nonneg (show 0 ≤ -a.approx j by grind) (show 0 ≤ -b.approx j by grind); grind

public theorem CReal.mul_le_mul_of_nonneg_left {x y c : CReal} (h : x ≤ y) (hc : 0 ≤ c) :
    c * x ≤ c * y := by
  have hsub : 0 ≤ y - x := by
    have := CReal.add_le_add_right (-x) h; rwa [CReal.add_neg_cancel] at this
  have hmul_neg : c * -x = -(c * x) := by
    have h0 : c * 0 = 0 := by
      have hz : c * 0 + c * 0 = c * 0 := by rw [← CReal.mul_add, CReal.add_zero]
      simpa [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero] using congrArg (· + -(c * 0)) hz
    have hs : c * -x + c * x = 0 := by rw [← CReal.mul_add, CReal.neg_add_cancel, h0]
    simpa [CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero, CReal.zero_add] using
      congrArg (· + -(c * x)) hs
  have hprod := CReal.mul_nonneg hc hsub
  rw [CReal.sub_eq_add_neg, CReal.mul_add, hmul_neg] at hprod
  have := CReal.add_le_add_right (c * x) hprod
  rwa [CReal.zero_add, CReal.add_assoc, CReal.neg_add_cancel, CReal.add_zero] at this

public theorem CReal.mul_le_mul_of_nonneg_right {x y c : CReal} (h : x ≤ y) (hc : 0 ≤ c) :
    x * c ≤ y * c := by
  rw [CReal.mul_comm x c, CReal.mul_comm y c]; exact CReal.mul_le_mul_of_nonneg_left h hc

/-! ### Multiplicative Inverse on `CReal` -/

private theorem RegSeq.exists_sep_of_ne_zero {a : RegSeq} (h : ¬ a.Equiv (RegSeq.ofRat 0)) :
    ∃ m : Nat, ∀ k : Nat, m ≤ k → twoPowInv m ≤ (a.approx k).abs := by
  have hex : ∃ n : Nat, twoPowInv n + twoPowInv n < (a.approx n).abs := by
    apply Classical.byContradiction; intro hall; apply h; intro n
    apply Classical.byContradiction; intro hgt
    have hlt := Rat.not_le.mp hgt
    have hsub : a.approx n - (RegSeq.ofRat 0).approx n = a.approx n := by
      change a.approx n - 0 = a.approx n; grind
    rw [hsub] at hlt; exact hall ⟨n, hlt⟩
  obtain ⟨n, hn⟩ := hex
  have hpos : 0 < (a.approx n).abs - (twoPowInv n + twoPowInv n) := by grind
  obtain ⟨p, hp⟩ := twoPowInv_le_of_pos hpos 2
  refine ⟨max (n + 1) (p + 1), fun k hk => ?_⟩
  have hreg := a.regular n k
  have htri : (a.approx n).abs ≤ (a.approx k).abs + (a.approx n - a.approx k).abs := by
    have heq : a.approx n = a.approx k + (a.approx n - a.approx k) := by grind
    calc
      (a.approx n).abs = (a.approx k + (a.approx n - a.approx k)).abs := congrArg Rat.abs heq
      _ ≤ (a.approx k).abs + (a.approx n - a.approx k).abs := rat_abs_add_le _ _
  have := twoPowInv_anti (show n ≤ k by omega)
  have := twoPowInv_anti (show p ≤ max (n + 1) (p + 1) by omega)
  have := twoPowInv_nonneg p; grind

private def RegSeq.invOfSep (a : RegSeq) (m : Nat)
    (hm : ∀ k, m ≤ k → twoPowInv m ≤ (a.approx k).abs) : RegSeq where
  approx n := (a.approx (n + 2 * m + 1))⁻¹
  regular i j := by
    let ui := a.approx (i + 2 * m + 1); let uj := a.approx (j + 2 * m + 1)
    have hui : twoPowInv m ≤ ui.abs := hm (i + 2 * m + 1) (by omega)
    have huj : twoPowInv m ≤ uj.abs := hm (j + 2 * m + 1) (by omega)
    have hui0 : ui ≠ 0 := fun h0 => by
      change ui.abs ≥ _ at hui; rw [h0, Rat.abs_zero] at hui; have := twoPowInv_pos m; grind
    have huj0 : uj ≠ 0 := fun h0 => by
      change uj.abs ≥ _ at huj; rw [h0, Rat.abs_zero] at huj; have := twoPowInv_pos m; grind
    have hdiff : ui⁻¹ - uj⁻¹ = (uj - ui) / (ui * uj) := by
      have c1 := Rat.mul_inv_cancel ui hui0; have c2 := Rat.mul_inv_cancel uj huj0
      rw [Rat.div_def, Rat.inv_mul_rev]; grind
    change (ui⁻¹ - uj⁻¹).abs ≤ _
    rw [hdiff, rat_abs_div, rat_abs_mul, Rat.abs_sub_comm]
    have hden : twoPowInv (2 * m) ≤ ui.abs * uj.abs := by
      rw [Nat.two_mul, twoPowInv_add]
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hui (twoPowInv_nonneg m))
        (Rat.mul_le_mul_of_nonneg_left huj Rat.abs_nonneg)
    have h1 := rat_div_le_div_left (a := (ui - uj).abs) Rat.abs_nonneg (twoPowInv_pos (2 * m)) hden
    have h2 := rat_div_le_div_right (a.regular (i + 2 * m + 1) (j + 2 * m + 1))
      (twoPowInv_nonneg (2 * m))
    have hinv : ∀ r : Rat, r / twoPowInv (2 * m) = (2 : Rat) ^ (2 * m) * r := fun r => by
      unfold twoPowInv; rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.inv_inv]; grind
    rw [hinv, hinv, Rat.mul_add] at h2
    have ha : (2 : Rat) ^ (2 * m) * twoPowInv (i + 2 * m + 1) = twoPowInv (i + 1) := by
      have : i + 2 * m + 1 = (i + 1) + 2 * m := by omega
      rw [this, twoPowInv_mul_pow]
    have hb : (2 : Rat) ^ (2 * m) * twoPowInv (j + 2 * m + 1) = twoPowInv (j + 1) := by
      have : j + 2 * m + 1 = (j + 1) + 2 * m := by omega
      rw [this, twoPowInv_mul_pow]
    have := twoPowInv_anti (show i ≤ i + 1 by omega)
    have := twoPowInv_anti (show j ≤ j + 1 by omega); grind

public noncomputable def CReal.inv (x : CReal) : CReal :=
  haveI := Classical.propDecidable
  if hx : x = 0 then 0
  else
    let a := CReal.rep x
    have hne : ¬ a.Equiv (RegSeq.ofRat 0) := fun heq =>
      hx (by rw [← CReal.mk_rep x]; exact Quotient.sound heq)
    Quotient.mk RegSeq.setoid (RegSeq.invOfSep a
      (Classical.choose (RegSeq.exists_sep_of_ne_zero hne))
      (Classical.choose_spec (RegSeq.exists_sep_of_ne_zero hne)))

public noncomputable def CReal.div (x y : CReal) : CReal := x * CReal.inv y
public noncomputable instance : Inv CReal := ⟨CReal.inv⟩
public noncomputable instance : Div CReal := ⟨CReal.div⟩

public theorem CReal.mul_inv_cancel {x : CReal} (hx : x ≠ 0) : x * x⁻¹ = 1 := by
  change x * CReal.inv x = 1; unfold CReal.inv
  rw [dite_eq_right_of_eq_false (eq_false hx)]
  let a := CReal.rep x
  have hne : ¬ a.Equiv (RegSeq.ofRat 0) := fun heq =>
    hx (by rw [← CReal.mk_rep x]; exact Quotient.sound heq)
  let m := Classical.choose (RegSeq.exists_sep_of_ne_zero hne)
  have hm := Classical.choose_spec (RegSeq.exists_sep_of_ne_zero hne)
  conv => lhs; arg 1; rw [← CReal.mk_rep x]
  apply Quotient.sound
  let b := RegSeq.invOfSep a m hm
  have h1 := RegSeq.close_of_close_mul (a.close_shift (2 * m + 1)) b.close_self
    ⟨2 ^ a.boundExp, fun n => by rw [Rat.natCast_pow]; exact a.abs_le_pow_boundExp _⟩
    b.exists_bound
  have h2 : (fun n => a.approx (n + (2 * m + 1)) * b.approx n) = (fun _ => (1 : Rat)) := by
    funext n
    have hidx : n + (2 * m + 1) = n + 2 * m + 1 := by omega
    rw [hidx]
    have hnz : a.approx (n + 2 * m + 1) ≠ 0 := fun h0 => by
      have hge := hm (n + 2 * m + 1) (by omega); rw [h0, Rat.abs_zero] at hge
      have := twoPowInv_pos m; grind
    exact Rat.mul_inv_cancel _ hnz
  rw [h2] at h1
  exact RegSeq.equiv_of_close h1 (RegSeq.ofRat 1).close_self

public theorem CReal.inv_zero : (0 : CReal)⁻¹ = 0 := by
  change CReal.inv 0 = 0; unfold CReal.inv; rw [dite_eq_left_of_eq_true (eq_true rfl)]

public theorem CReal.div_eq_mul_inv (x y : CReal) : x / y = x * y⁻¹ := by
  change CReal.div x y = x * CReal.inv y; unfold CReal.div; rfl

/-! ### `CReal` & `CComplex` Ball Inclusion via Clamped Representatives -/

private def RegSeq.clampBall (a : RegSeq) (b : RatBall) : RegSeq where
  approx n := clampRat (b.mid - b.rad) (b.mid + b.rad) (a.approx n)
  regular m n := Rat.le_trans
    (clampRat_lip (show b.mid - b.rad ≤ b.mid + b.rad by have := b.rad_nonneg; grind) _ _)
    (a.regular m n)

private theorem RegSeq.clampBall_inBall (a : RegSeq) (b : RatBall) (n : Nat) :
    inBall ((a.clampBall b).approx n) b :=
  clampRat_bounds (show b.mid - b.rad ≤ b.mid + b.rad by have := b.rad_nonneg; grind) _

private theorem RegSeq.equiv_clampBall {a : RegSeq} {b : RatBall}
    (h : CReal.inBall (Quotient.mk RegSeq.setoid a) b) : a.Equiv (a.clampBall b) := by
  intro n
  have hlo : b.mid - b.rad ≤ a.approx n + twoPowInv n + twoPowInv n := h.1 n
  have hhi : a.approx n ≤ b.mid + b.rad + twoPowInv n + twoPowInv n := h.2 n
  have hr := b.rad_nonneg; have := twoPowInv_nonneg n
  change (a.approx n - clampRat (b.mid - b.rad) (b.mid + b.rad) (a.approx n)).abs ≤ _
  unfold clampRat Rat.abs; split <;> grind

public theorem CReal.inBall_of_approx (x : RegSeq) (b : RatBall)
    (h : ∀ n : Nat, (x.approx n - b.mid).abs ≤ b.rad + twoPowInv n) :
    CReal.inBall (Quotient.mk RegSeq.setoid x) b := by
  constructor
  · intro n
    have := rat_abs_le_iff.mp (h n); have := twoPowInv_nonneg n
    change b.mid - b.rad ≤ x.approx n + twoPowInv n + twoPowInv n; grind
  · intro n
    have := rat_abs_le_iff.mp (h n); have := twoPowInv_nonneg n
    change x.approx n ≤ b.mid + b.rad + twoPowInv n + twoPowInv n; grind

public theorem CReal.inBall_of_forall_inBall {x : RegSeq} {b : RatBall}
    (h : ∀ n : Nat, Ref.inBall (x.approx n) b) : CReal.inBall (Quotient.mk RegSeq.setoid x) b :=
  CReal.inBall_of_approx x b fun n => by
    have := inBall_iff_abs.mp (h n); have := twoPowInv_nonneg n; grind

public theorem CReal.inBall_ofRat {x : Rat} {b : RatBall} :
    CReal.inBall (CReal.ofRat x) b ↔ Ref.inBall x b := by
  unfold CReal.inBall Ref.inBall; rw [CReal.ofRat_le_iff, CReal.ofRat_le_iff]

public theorem CReal.inBall_widen {x : CReal} {b : RatBall} {δ : Rat} (hδ : 0 ≤ δ)
    (hx : CReal.inBall x b) : CReal.inBall x (b.widen δ hδ) :=
  ⟨CReal.le_trans (CReal.ofRat_le_iff _ _ |>.mpr (by dsimp [RatBall.widen]; grind)) hx.1,
   CReal.le_trans hx.2 (CReal.ofRat_le_iff _ _ |>.mpr (by dsimp [RatBall.widen]; grind))⟩

public theorem CReal.inBall_neg {x : CReal} {b : RatBall} (hx : CReal.inBall x b) :
    CReal.inBall (-x) b.neg := by
  induction x using Quotient.ind with | _ a =>
  have heq : -(Quotient.mk RegSeq.setoid a) = Quotient.mk RegSeq.setoid (a.clampBall b).neg :=
    Quotient.sound (RegSeq.neg_congr (RegSeq.equiv_clampBall hx))
  rw [heq]; exact CReal.inBall_of_forall_inBall fun n => Ref.inBall_neg (a.clampBall_inBall b n)

public theorem CReal.inBall_add {x y : CReal} {a b : RatBall}
    (hx : CReal.inBall x a) (hy : CReal.inBall y b) : CReal.inBall (x + y) (a.add b) := by
  induction x using Quotient.ind with | _ u =>
  induction y using Quotient.ind with | _ v =>
  have heq : Quotient.mk RegSeq.setoid u + Quotient.mk RegSeq.setoid v =
      Quotient.mk RegSeq.setoid ((u.clampBall a).add (v.clampBall b)) :=
    Quotient.sound (RegSeq.add_congr (RegSeq.equiv_clampBall hx) (RegSeq.equiv_clampBall hy))
  rw [heq]
  exact CReal.inBall_of_forall_inBall fun n =>
    Ref.inBall_add (u.clampBall_inBall a (n + 1)) (v.clampBall_inBall b (n + 1))

public theorem CReal.inBall_sub {x y : CReal} {a b : RatBall}
    (hx : CReal.inBall x a) (hy : CReal.inBall y b) : CReal.inBall (x - y) (a.sub b) := by
  rw [CReal.sub_eq_add_neg]
  simpa [RatBall.add, RatBall.sub, RatBall.neg, Rat.sub_eq_add_neg] using
    CReal.inBall_add hx (CReal.inBall_neg hy)

public theorem CReal.inBall_mul {x y : CReal} {a b : RatBall}
    (hx : CReal.inBall x a) (hy : CReal.inBall y b) : CReal.inBall (x * y) (a.mul b) := by
  induction x using Quotient.ind with | _ u =>
  induction y using Quotient.ind with | _ v =>
  have heq : Quotient.mk RegSeq.setoid u * Quotient.mk RegSeq.setoid v =
      Quotient.mk RegSeq.setoid ((u.clampBall a).mul (v.clampBall b)) :=
    Quotient.sound (RegSeq.mul_congr (RegSeq.equiv_clampBall hx) (RegSeq.equiv_clampBall hy))
  rw [heq]
  exact CReal.inBall_of_forall_inBall fun n =>
    Ref.inBall_mul (u.clampBall_inBall a _) (v.clampBall_inBall b _)

public theorem CComplex.inBox_add {z w : CComplex} {a b : RatBox}
    (hz : CComplex.inBox z a) (hw : CComplex.inBox w b) :
    CComplex.inBox (CComplex.cAdd z w) (a.add b) :=
  ⟨CReal.inBall_add hz.1 hw.1, CReal.inBall_add hz.2 hw.2⟩

public theorem CComplex.inBox_sub {z w : CComplex} {a b : RatBox}
    (hz : CComplex.inBox z a) (hw : CComplex.inBox w b) :
    CComplex.inBox (CComplex.cSub z w) (a.sub b) :=
  ⟨CReal.inBall_sub hz.1 hw.1, CReal.inBall_sub hz.2 hw.2⟩

public theorem CComplex.inBox_conj {z : CComplex} {a : RatBox} (hz : CComplex.inBox z a) :
    CComplex.inBox (CComplex.cConj z) a.conj := ⟨hz.1, CReal.inBall_neg hz.2⟩

public theorem CComplex.inBox_mul {z w : CComplex} {a b : RatBox}
    (hz : CComplex.inBox z a) (hw : CComplex.inBox w b) :
    CComplex.inBox (CComplex.cMul z w) (a.mul b) :=
  ⟨CReal.inBall_sub (CReal.inBall_mul hz.1 hw.1) (CReal.inBall_mul hz.2 hw.2),
   CReal.inBall_add (CReal.inBall_mul hz.1 hw.2) (CReal.inBall_mul hz.2 hw.1)⟩

/-! ## 7. Transcendental & Algebraic Real Functions (`cLog2`, `cPi`, `cSqrt`, `cExp`, ...) -/

private def RegSeq.ofUnitSeries (f : Nat → Rat)
    (hf : ∀ k : Nat, (f k).abs ≤ twoPowInv (k + 1)) : RegSeq where
  approx n := ratSum f n
  regular m n := by
    by_cases hmn : m ≤ n
    · rw [Rat.abs_sub_comm]
      have := ratSum_sub_abs_le f (fun k => twoPowInv (k + 1)) hf hmn
      have := ratSum_twoPowInv_tail hmn; have := twoPowInv_nonneg n; grind
    · have := ratSum_sub_abs_le f (fun k => twoPowInv (k + 1)) hf (show n ≤ m by omega)
      have := ratSum_twoPowInv_tail (show n ≤ m by omega); have := twoPowInv_nonneg m; grind

/-- Exact natural logarithm of 2: `ln 2 = ∑_{k=0}^∞ 1 / ((k + 1) * 2^(k + 1))`. -/
public def cLog2 : CReal :=
  Quotient.mk RegSeq.setoid <|
    RegSeq.ofUnitSeries (fun k => (1 : Rat) / (((k + 1 : Nat) : Rat) * (2 : Rat) ^ (k + 1)))
      (fun k => by
        have hpos : (0 : Rat) < ((k + 1 : Nat) : Rat) * (2 : Rat) ^ (k + 1) :=
          Rat.mul_pos (Rat.natCast_pos.mpr (Nat.succ_pos k)) (rat_two_pow_pos _)
        rw [Rat.abs_of_nonneg (rat_div_nonneg (by decide) (Rat.le_of_lt hpos))]
        have hge : (2 : Rat) ^ (k + 1) ≤ ((k + 1 : Nat) : Rat) * (2 : Rat) ^ (k + 1) := by
          have := Rat.mul_le_mul_of_nonneg_right
            (Rat.natCast_le_natCast.mpr (Nat.succ_le_succ (Nat.zero_le k)))
            (Rat.le_of_lt (rat_two_pow_pos (k + 1)))
          simpa using this
        exact rat_div_le_div_left (by decide) (rat_two_pow_pos _) hge)

/-- Unified lifting of any Lipschitz tail-bounded rational power series on `ℝ` to `CReal`. -/
private def RegSeq.ofLipSeries (term : Rat → Nat → Rat) (bound : Nat → Nat)
    (htail : ∀ B : Nat, 1 ≤ B → ∀ q : Rat, q.abs ≤ (B : Rat) → ∀ k,
      (term q k).abs ≤ (bound B : Rat) * twoPowInv (k + 1))
    (hlip : ∀ B : Nat, 1 ≤ B → ∀ a b : Rat, a.abs ≤ (B : Rat) → b.abs ≤ (B : Rat) → ∀ k,
      (term a k - term b k).abs ≤ ((a - b).abs * (bound B : Rat)) * twoPowInv (k + 1))
    (x : RegSeq) : RegSeq where
  approx n :=
    let s := bound (2 ^ x.boundExp) + 1
    ratSum (term (x.approx (n + s + 1))) (n + s + 1)
  regular m n := by
    dsimp only; let B := 2 ^ x.boundExp; let M := bound B; let s := M + 1
    have hB1 : 1 ≤ B := Nat.one_le_two_pow
    have hM_le : (M : Rat) ≤ (2 : Rat) ^ (s - 1) := by
      simpa [Rat.natCast_pow, s] using Rat.natCast_le_natCast.mpr (Nat.le_of_lt (nat_lt_two_pow M))
    have hxB : ∀ i, (x.approx i).abs ≤ (B : Rat) := fun i => by
      rw [Rat.natCast_pow]; exact x.abs_le_pow_boundExp i
    have htb : ∀ q, q.abs ≤ (B : Rat) → ∀ i j, i ≤ j →
        (ratSum (term q) (j + s + 1) - ratSum (term q) (i + s + 1)).abs ≤ twoPowInv (i + 1) := by
      intro q hq i j hij
      have h1 := ratSum_sub_abs_le (term q) (fun k => (M : Rat) * twoPowInv (k + 1))
        (htail B hB1 q hq) (m := i + s + 1) (n := j + s + 1) (by omega)
      rw [ratSum_scale, ratSum_scale] at h1
      have h2 := Rat.mul_le_mul_of_nonneg_left (c := (M : Rat))
        (ratSum_twoPowInv_tail (m := i + s + 1) (n := j + s + 1) (by omega)) Rat.natCast_nonneg
      have h3 := Rat.mul_le_mul_of_nonneg_right hM_le (twoPowInv_nonneg (i + s + 1))
      have h4 : (2 : Rat) ^ (s - 1) * twoPowInv (i + s + 1) = twoPowInv (i + 2) := by
        have : i + s + 1 = (i + 2) + (s - 1) := by omega
        rw [this, twoPowInv_mul_pow]
      have := twoPowInv_anti (show i + 1 ≤ i + 2 by omega); grind
    have hdist : (x.approx (m + s + 1) - x.approx (n + s + 1)).abs * (M : Rat) ≤
        twoPowInv (m + 1) + twoPowInv (n + 1) := by
      have h1 := Rat.mul_le_mul_of_nonneg_right (c := (M : Rat))
        (x.regular (m + s + 1) (n + s + 1)) Rat.natCast_nonneg
      have h2 := Rat.mul_le_mul_of_nonneg_left hM_le
        (Rat.add_nonneg (twoPowInv_nonneg (m + s + 1)) (twoPowInv_nonneg (n + s + 1)))
      have ha : (2 : Rat) ^ (s - 1) * twoPowInv (m + s + 1) = twoPowInv (m + 2) := by
        have : m + s + 1 = (m + 2) + (s - 1) := by omega
        rw [this, twoPowInv_mul_pow]
      have hb : (2 : Rat) ^ (s - 1) * twoPowInv (n + s + 1) = twoPowInv (n + 2) := by
        have : n + s + 1 = (n + 2) + (s - 1) := by omega
        rw [this, twoPowInv_mul_pow]
      have := twoPowInv_anti (show m + 1 ≤ m + 2 by omega)
      have := twoPowInv_anti (show n + 1 ≤ n + 2 by omega); grind
    have hlip_s : ∀ N, (ratSum (term (x.approx (m + s + 1))) N -
        ratSum (term (x.approx (n + s + 1))) N).abs ≤
        (x.approx (m + s + 1) - x.approx (n + s + 1)).abs * (M : Rat) := fun N => by
      rw [ratSum_sub_eq]
      exact ratSum_lip_bound _ _ (Rat.mul_nonneg Rat.abs_nonneg Rat.natCast_nonneg)
        (hlip B hB1 _ _ (hxB _) (hxB _)) N
    by_cases hmn : m ≤ n
    · have := rat_abs_sub_le (ratSum (term (x.approx (m + s + 1))) (m + s + 1))
        (ratSum (term (x.approx (n + s + 1))) (m + s + 1))
        (ratSum (term (x.approx (n + s + 1))) (n + s + 1))
      have ht := htb (x.approx (n + s + 1)) (hxB (n + s + 1)) m n hmn; rw [Rat.abs_sub_comm] at ht
      have := hlip_s (m + s + 1); have := twoPowInv_add_self m
      have := twoPowInv_anti (show n ≤ n + 1 by omega); grind
    · have := rat_abs_sub_le (ratSum (term (x.approx (m + s + 1))) (m + s + 1))
        (ratSum (term (x.approx (m + s + 1))) (n + s + 1))
        (ratSum (term (x.approx (n + s + 1))) (n + s + 1))
      have ht := htb (x.approx (m + s + 1)) (hxB (m + s + 1)) n m (by omega)
      have := hlip_s (n + s + 1); have := twoPowInv_add_self n
      have := twoPowInv_anti (show m ≤ m + 1 by omega); grind

private theorem RegSeq.ofLipSeries_congr (term : Rat → Nat → Rat) (bound : Nat → Nat)
    (htail : ∀ B : Nat, 1 ≤ B → ∀ q : Rat, q.abs ≤ (B : Rat) → ∀ k,
      (term q k).abs ≤ (bound B : Rat) * twoPowInv (k + 1))
    (hlip : ∀ B : Nat, 1 ≤ B → ∀ a b : Rat, a.abs ≤ (B : Rat) → b.abs ≤ (B : Rat) → ∀ k,
      (term a k - term b k).abs ≤ ((a - b).abs * (bound B : Rat)) * twoPowInv (k + 1))
    {x y : RegSeq} (hxy : x.Equiv y) :
    (RegSeq.ofLipSeries term bound htail hlip x).Equiv
      (RegSeq.ofLipSeries term bound htail hlip y) := by
  let B := max (2 ^ x.boundExp) (2 ^ y.boundExp); let M := bound B
  have hB1 : 1 ≤ B := Nat.le_trans Nat.one_le_two_pow (Nat.le_max_left _ _)
  have hxB : ∀ i, (x.approx i).abs ≤ (B : Rat) := fun i =>
    Rat.le_trans (x.abs_le_pow_boundExp i) (by
      have := Rat.natCast_le_natCast.mpr (Nat.le_max_left (2 ^ x.boundExp) (2 ^ y.boundExp))
      rwa [Rat.natCast_pow] at this)
  have hyB : ∀ i, (y.approx i).abs ≤ (B : Rat) := fun i =>
    Rat.le_trans (y.abs_le_pow_boundExp i) (by
      have := Rat.natCast_le_natCast.mpr (Nat.le_max_right (2 ^ x.boundExp) (2 ^ y.boundExp))
      rwa [Rat.natCast_pow] at this)
  have hclose : ∀ (z : RegSeq), (∀ i, (z.approx i).abs ≤ (B : Rat)) →
      (RegSeq.ofLipSeries term bound htail hlip z).Close
        (fun m => ratSum (term (z.approx m)) m) := by
    intro z hzB; let sz := bound (2 ^ z.boundExp) + 1
    refine ⟨3 * M, fun m => ?_⟩
    dsimp only [RegSeq.ofLipSeries]
    have htri := rat_abs_sub_le (ratSum (term (z.approx (m + sz + 1))) (m + sz + 1))
      (ratSum (term (z.approx (m + sz + 1))) m) (ratSum (term (z.approx m)) m)
    have ht1 : (ratSum (term (z.approx (m + sz + 1))) (m + sz + 1) -
        ratSum (term (z.approx (m + sz + 1))) m).abs ≤ (M : Rat) * twoPowInv m := by
      have h1 := ratSum_sub_abs_le (term (z.approx (m + sz + 1)))
        (fun k => (M : Rat) * twoPowInv (k + 1)) (htail B hB1 _ (hzB _))
        (m := m) (n := m + sz + 1) (by omega)
      rw [ratSum_scale, ratSum_scale] at h1
      have := Rat.mul_le_mul_of_nonneg_left (c := (M : Rat))
        (ratSum_twoPowInv_tail (show m ≤ m + sz + 1 by omega)) Rat.natCast_nonneg; grind
    have ht2 : (ratSum (term (z.approx (m + sz + 1))) m - ratSum (term (z.approx m)) m).abs ≤
        (z.approx (m + sz + 1) - z.approx m).abs * (M : Rat) := by
      rw [ratSum_sub_eq]
      exact ratSum_lip_bound _ _ (Rat.mul_nonneg Rat.abs_nonneg Rat.natCast_nonneg)
        (hlip B hB1 _ _ (hzB _) (hzB _)) m
    have hzreg := z.regular (m + sz + 1) m
    have hanti := twoPowInv_anti (show m ≤ m + sz + 1 by omega)
    have := Rat.mul_le_mul_of_nonneg_right
      (show (z.approx (m + sz + 1) - z.approx m).abs ≤ twoPowInv m + twoPowInv m by grind)
      (show (0 : Rat) ≤ (M : Rat) from Rat.natCast_nonneg)
    dsimp only [RegSeq.ofLipSeries, sz] at *
    simp only [Rat.natCast_mul]; grind
  obtain ⟨Cx, hCx⟩ := hclose x hxB
  have hxy_sum : (RegSeq.ofLipSeries term bound htail hlip x).Close
      (fun m => ratSum (term (y.approx m)) m) := by
    refine ⟨Cx + 2 * M, fun m => ?_⟩
    have htri := rat_abs_sub_le ((RegSeq.ofLipSeries term bound htail hlip x).approx m)
      (ratSum (term (x.approx m)) m) (ratSum (term (y.approx m)) m)
    have hlip_m : (ratSum (term (x.approx m)) m - ratSum (term (y.approx m)) m).abs ≤
        (x.approx m - y.approx m).abs * (M : Rat) := by
      rw [ratSum_sub_eq]
      exact ratSum_lip_bound _ _ (Rat.mul_nonneg Rat.abs_nonneg Rat.natCast_nonneg)
        (hlip B hB1 _ _ (hxB _) (hyB _)) m
    have := Rat.mul_le_mul_of_nonneg_right (hxy m)
      (show (0 : Rat) ≤ (M : Rat) from Rat.natCast_nonneg)
    have := hCx m; simp only [Rat.natCast_add, Rat.natCast_mul]; grind
  exact RegSeq.equiv_of_close hxy_sum (hclose y hyB)

private theorem half_pow_eq (n : Nat) : (1 / 2 : Rat) ^ n = twoPowInv n := by
  unfold twoPowInv
  induction n with
  | zero => rw [Rat.pow_zero, Rat.pow_zero, Rat.div_def, rat_inv_one, Rat.mul_one]
  | succ j ih =>
    rw [Rat.pow_succ, ih, Rat.pow_succ, Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]
    grind

private def atanClampedTerm (alt : Bool) (q : Rat) (k : Nat) : Rat :=
  let c := clampRat (-(1 / 2 : Rat)) (1 / 2 : Rat) q
  (if alt && k % 2 == 1 then (-1 : Rat) else 1) * c ^ (2 * k + 1) / ((2 * k + 1 : Nat) : Rat)

private theorem atanClamped_tail (alt : Bool) (B : Nat) (_ : 1 ≤ B) (q : Rat) (_ : q.abs ≤ B)
    (k : Nat) : (atanClampedTerm alt q k).abs ≤ ((2 : Nat) : Rat) * twoPowInv (k + 1) := by
  unfold atanClampedTerm
  have hs : (if alt && k % 2 == 1 then (-1 : Rat) else 1).abs = 1 := by split <;> decide
  have hc : (clampRat (-(1 / 2 : Rat)) (1 / 2 : Rat) q).abs ≤ (1 / 2 : Rat) := by
    have := clampRat_bounds (show -(1 / 2 : Rat) ≤ 1 / 2 by grind) q; rw [rat_abs_le_iff]; grind
  rw [rat_abs_div, rat_abs_mul, hs, Rat.one_mul, rat_abs_pow, Rat.abs_of_nonneg Rat.natCast_nonneg]
  have h1 : (clampRat (-(1 / 2 : Rat)) (1 / 2 : Rat) q).abs ^ (2 * k + 1) /
      ((2 * k + 1 : Nat) : Rat) ≤
      (clampRat (-(1 / 2 : Rat)) (1 / 2 : Rat) q).abs ^ (2 * k + 1) := by
    have hinv1 : (1 : Rat)⁻¹ = 1 := rat_inv_one
    simpa [Rat.div_def, hinv1] using rat_div_le_div_left
      (a := (clampRat (-(1 / 2 : Rat)) (1 / 2 : Rat) q).abs ^ (2 * k + 1))
      (Rat.pow_nonneg Rat.abs_nonneg)
      (by decide : (0 : Rat) < 1) (Rat.natCast_le_natCast.mpr (show 1 ≤ 2 * k + 1 by omega))
  have h2 := rat_pow_le_pow Rat.abs_nonneg hc (2 * k + 1); rw [half_pow_eq] at h2
  have := twoPowInv_anti (show k + 1 ≤ 2 * k + 1 by omega); have := twoPowInv_nonneg (k + 1); grind

private theorem atanClamped_lip (alt : Bool) (B : Nat) (_ : 1 ≤ B) (a b : Rat)
    (_ : a.abs ≤ B) (_ : b.abs ≤ B) (k : Nat) :
    (atanClampedTerm alt a k - atanClampedTerm alt b k).abs ≤
      ((a - b).abs * ((2 : Nat) : Rat)) * twoPowInv (k + 1) := by
  unfold atanClampedTerm
  let ca := clampRat (-(1 / 2 : Rat)) (1 / 2 : Rat) a
  let cb := clampRat (-(1 / 2 : Rat)) (1 / 2 : Rat) b
  let s : Rat := if alt && k % 2 == 1 then -1 else 1
  have hsub : s * ca ^ (2 * k + 1) / ((2 * k + 1 : Nat) : Rat) -
      s * cb ^ (2 * k + 1) / ((2 * k + 1 : Nat) : Rat) =
      s * ((ca ^ (2 * k + 1) - cb ^ (2 * k + 1)) / ((2 * k + 1 : Nat) : Rat)) := by
    rw [Rat.div_def, Rat.div_def, Rat.div_def]; grind
  change (s * ca ^ (2 * k + 1) / ((2 * k + 1 : Nat) : Rat) -
    s * cb ^ (2 * k + 1) / ((2 * k + 1 : Nat) : Rat)).abs ≤ _
  rw [hsub, rat_abs_mul]
  have hs : s.abs = 1 := by dsimp only [s]; split <;> decide
  have hca : ca.abs ≤ (1 / 2 : Rat) := by
    have := clampRat_bounds (show -(1 / 2 : Rat) ≤ 1 / 2 by grind) a; rw [rat_abs_le_iff]; grind
  have hcb : cb.abs ≤ (1 / 2 : Rat) := by
    have := clampRat_bounds (show -(1 / 2 : Rat) ≤ 1 / 2 by grind) b; rw [rat_abs_le_iff]; grind
  rw [hs, Rat.one_mul, rat_abs_div, Rat.abs_of_nonneg Rat.natCast_nonneg]
  have h1 := rat_div_le_div_right (c := ((2 * k + 1 : Nat) : Rat))
    (rat_pow_sub_abs_le hca hcb (2 * k + 1)) Rat.natCast_nonneg
  simp only [Nat.add_sub_cancel] at h1
  have hne : ((2 * k + 1 : Nat) : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr (by omega))
  have hc : ((2 * k + 1 : Nat) : Rat) * (ca - cb).abs * (1 / 2 : Rat) ^ (2 * k) /
      ((2 * k + 1 : Nat) : Rat) = (ca - cb).abs * twoPowInv (2 * k) := by
    rw [half_pow_eq, Rat.div_def]
    have := Rat.mul_inv_cancel ((2 * k + 1 : Nat) : Rat) hne; grind
  have hanti : twoPowInv (2 * k) ≤ 2 * twoPowInv (k + 1) := by
    have hm : (2 : Rat) * twoPowInv (k + 1) = twoPowInv k := by simpa using twoPowInv_mul_pow 1 k
    rw [hm]; exact twoPowInv_anti (by omega)
  have h2 := Rat.mul_le_mul_of_nonneg_left (c := (ca - cb).abs) hanti Rat.abs_nonneg
  have hnn2 : (0 : Rat) ≤ 2 * twoPowInv (k + 1) :=
    Rat.mul_nonneg (by decide) (twoPowInv_nonneg (k + 1))
  have h3 := Rat.mul_le_mul_of_nonneg_right
    (clampRat_lip (show -(1 / 2 : Rat) ≤ 1 / 2 by grind) a b) hnn2
  rw [hc] at h1; grind

private theorem twoPowInv_le_mul4 {j k : Nat} (h : k ≤ j + 1) :
    twoPowInv j ≤ 4 * twoPowInv (k + 1) := by
  cases k with
  | zero =>
    have h4 : (4 : Rat) * twoPowInv 1 = 2 := by
      unfold twoPowInv; rw [Rat.pow_one, Rat.div_def, Rat.one_mul]
      have : (4 : Rat) = 2 * 2 := by grind
      rw [this, Rat.mul_assoc, Rat.mul_inv_cancel 2 (by decide), Rat.mul_one]
    rw [h4]; exact Rat.le_trans (twoPowInv_zero ▸ twoPowInv_anti (Nat.zero_le j)) (by decide)
  | succ r =>
    have hm : (4 : Rat) * twoPowInv (r + 2) = twoPowInv r := by
      have : (4 : Rat) = (2 : Rat) ^ 2 := by rw [Rat.pow_succ, Rat.pow_one]; grind
      rw [this]; exact twoPowInv_mul_pow 2 r
    rw [hm]; exact twoPowInv_anti (by omega)

private def entireTerm (alt : Bool) (deg : Nat → Nat) (q : Rat) (k : Nat) : Rat :=
  (if alt && k % 2 == 1 then (-1 : Rat) else 1) * q ^ (deg k) / (natFact (deg k) : Rat)

private def entireBound (B : Nat) : Nat := 4 * (2 * B) ^ (2 * B)

private theorem entireTerm_tail (alt : Bool) (deg : Nat → Nat) (hdeg : ∀ k, k ≤ deg k)
    (B : Nat) (hB : 1 ≤ B) (q : Rat) (hq : q.abs ≤ (B : Rat)) (k : Nat) :
    (entireTerm alt deg q k).abs ≤ (entireBound B : Rat) * twoPowInv (k + 1) := by
  unfold entireTerm entireBound
  have hs : (if alt && k % 2 == 1 then (-1 : Rat) else 1).abs = 1 := by split <;> decide
  rw [rat_abs_div, rat_abs_mul, hs, Rat.one_mul, rat_abs_pow, Rat.abs_of_nonneg Rat.natCast_nonneg]
  have h1 := rat_div_le_div_right (c := (natFact (deg k) : Rat))
    (rat_pow_le_pow Rat.abs_nonneg hq (deg k)) Rat.natCast_nonneg
  have h2 := pow_div_fact_le B hB (deg k)
  have h3 := Rat.mul_le_mul_of_nonneg_left (c := (((2 * B) ^ (2 * B) : Nat) : Rat))
    (twoPowInv_le_mul4 (show k ≤ deg k + 1 by have := hdeg k; omega)) Rat.natCast_nonneg
  simp only [Rat.natCast_mul]; grind

private theorem entireTerm_lip (alt : Bool) (deg : Nat → Nat) (hdeg : ∀ k, k ≤ deg k)
    (B : Nat) (hB : 1 ≤ B) (a b : Rat) (ha : a.abs ≤ (B : Rat)) (hb : b.abs ≤ (B : Rat))
    (k : Nat) :
    (entireTerm alt deg a k - entireTerm alt deg b k).abs ≤
      ((a - b).abs * (entireBound B : Rat)) * twoPowInv (k + 1) := by
  unfold entireTerm entireBound
  let s : Rat := if alt && k % 2 == 1 then -1 else 1
  cases hd : deg k with
  | zero =>
    simp only [Rat.pow_zero, Rat.sub_self, Rat.abs_zero]
    exact Rat.mul_nonneg (Rat.mul_nonneg Rat.abs_nonneg Rat.natCast_nonneg) (twoPowInv_nonneg _)
  | succ j =>
    have hsub : s * a ^ (j + 1) / (natFact (j + 1) : Rat) -
        s * b ^ (j + 1) / (natFact (j + 1) : Rat) =
        s * ((a ^ (j + 1) - b ^ (j + 1)) / (natFact (j + 1) : Rat)) := by
      rw [Rat.div_def, Rat.div_def, Rat.div_def]; grind
    change (s * a ^ (j + 1) / (natFact (j + 1) : Rat) -
      s * b ^ (j + 1) / (natFact (j + 1) : Rat)).abs ≤ _
    rw [hsub, rat_abs_mul]
    have hs : s.abs = 1 := by dsimp only [s]; split <;> decide
    rw [hs, Rat.one_mul, rat_abs_div, Rat.abs_of_nonneg Rat.natCast_nonneg]
    have h1 := rat_div_le_div_right (c := (natFact (j + 1) : Rat))
      (rat_pow_sub_abs_le ha hb (j + 1)) Rat.natCast_nonneg
    simp only [Nat.add_sub_cancel] at h1
    have hne : ((j + 1 : Nat) : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.succ_pos j))
    have hc : ((j + 1 : Nat) : Rat) * (a - b).abs * (B : Rat) ^ j / (natFact (j + 1) : Rat) =
        (a - b).abs * ((B : Rat) ^ j / (natFact j : Rat)) := by
      rw [natFact, Rat.natCast_mul, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]
      have := Rat.mul_inv_cancel ((j + 1 : Nat) : Rat) hne; grind
    have h2 := Rat.le_trans (pow_div_fact_le B hB j)
      (Rat.mul_le_mul_of_nonneg_left
        (twoPowInv_le_mul4 (show k ≤ j + 1 by have := hdeg k; omega)) Rat.natCast_nonneg)
    have h3 := Rat.mul_le_mul_of_nonneg_left (c := (a - b).abs) h2 Rat.abs_nonneg
    rw [hc] at h1; simp only [Rat.natCast_mul]; grind

public section

/-- Exact `atan(x)` on `[-1/2, 1/2]` (`∑ (-1)^k x^(2k+1)/(2k+1)`, clamped outside). -/
def cAtanHalf : CReal → CReal :=
  Quotient.lift
    (fun x => Quotient.mk RegSeq.setoid (RegSeq.ofLipSeries (atanClampedTerm true) (fun _ => 2)
      (atanClamped_tail true) (atanClamped_lip true) x))
    (fun _ _ h => Quotient.sound (RegSeq.ofLipSeries_congr (atanClampedTerm true) (fun _ => 2)
      (atanClamped_tail true) (atanClamped_lip true) h))

/-- Exact `atanh(x)` on `[-1/2, 1/2]` (`∑ x^(2k+1)/(2k+1)`, clamped outside). -/
def cAtanhHalf : CReal → CReal :=
  Quotient.lift
    (fun x => Quotient.mk RegSeq.setoid (RegSeq.ofLipSeries (atanClampedTerm false) (fun _ => 2)
      (atanClamped_tail false) (atanClamped_lip false) x))
    (fun _ _ h => Quotient.sound (RegSeq.ofLipSeries_congr (atanClampedTerm false) (fun _ => 2)
      (atanClamped_tail false) (atanClamped_lip false) h))

/-- Exact `π` via Machin's identity `π = 16 * atan(1/5) - 4 * atan(1/239)`. -/
def cPi : CReal :=
  CReal.ofRat 16 * cAtanHalf (CReal.ofRat (1 / 5)) -
    CReal.ofRat 4 * cAtanHalf (CReal.ofRat (1 / 239))

/-- Exact real exponential `exp(x) = ∑_{k=0}^∞ x^k / k!`. -/
def cExp : CReal → CReal :=
  Quotient.lift
    (fun x => Quotient.mk RegSeq.setoid (RegSeq.ofLipSeries (entireTerm false id) entireBound
      (entireTerm_tail false id (fun _ => Nat.le_refl _))
      (entireTerm_lip false id (fun _ => Nat.le_refl _)) x))
    (fun _ _ h => Quotient.sound (RegSeq.ofLipSeries_congr (entireTerm false id) entireBound
      (entireTerm_tail false id (fun _ => Nat.le_refl _))
      (entireTerm_lip false id (fun _ => Nat.le_refl _)) h))

/-- Exact real sine `sin(x) = ∑_{k=0}^∞ (-1)^k x^(2k+1) / (2k+1)!`. -/
def cSin : CReal → CReal :=
  Quotient.lift
    (fun x => Quotient.mk RegSeq.setoid (RegSeq.ofLipSeries (entireTerm true (fun k => 2 * k + 1))
      entireBound (entireTerm_tail true (fun k => 2 * k + 1) (fun k => by omega))
      (entireTerm_lip true (fun k => 2 * k + 1) (fun k => by omega)) x))
    (fun _ _ h => Quotient.sound (RegSeq.ofLipSeries_congr (entireTerm true (fun k => 2 * k + 1))
      entireBound (entireTerm_tail true (fun k => 2 * k + 1) (fun k => by omega))
      (entireTerm_lip true (fun k => 2 * k + 1) (fun k => by omega)) h))

/-- Exact real cosine `cos(x) = ∑_{k=0}^∞ (-1)^k x^(2k) / (2k)!`. -/
def cCos : CReal → CReal :=
  Quotient.lift
    (fun x => Quotient.mk RegSeq.setoid (RegSeq.ofLipSeries (entireTerm true (fun k => 2 * k))
      entireBound (entireTerm_tail true (fun k => 2 * k) (fun k => by omega))
      (entireTerm_lip true (fun k => 2 * k) (fun k => by omega)) x))
    (fun _ _ h => Quotient.sound (RegSeq.ofLipSeries_congr (entireTerm true (fun k => 2 * k))
      entireBound (entireTerm_tail true (fun k => 2 * k) (fun k => by omega))
      (entireTerm_lip true (fun k => 2 * k) (fun k => by omega)) h))

end

/-- Rational lower-approximating square root `m / 2^n` via `Nat.sqrt`. -/
@[expose] public def sqrtRat (q : Rat) (n : Nat) : Rat :=
  if q.num ≤ 0 then 0 else (Nat.sqrt (q.num.toNat * 4 ^ n / q.den) : Rat) / (2 : Rat) ^ n

private theorem sqrtRat_nonneg (q : Rat) (n : Nat) : 0 ≤ sqrtRat q n := by
  unfold sqrtRat; split
  · exact Rat.le_refl
  · exact rat_div_nonneg Rat.natCast_nonneg (Rat.le_of_lt (rat_two_pow_pos n))

private theorem sqrtRat_sq_bounds {q : Rat} (hq : 0 ≤ q) (n : Nat) :
    sqrtRat q n * sqrtRat q n ≤ q ∧
    q < (sqrtRat q n + twoPowInv n) * (sqrtRat q n + twoPowInv n) := by
  unfold sqrtRat
  by_cases h0 : q.num ≤ 0
  · have hq0 : q = 0 := Rat.num_eq_zero.mp (by have := Rat.num_nonneg.mpr hq; omega)
    rw [ite_eq_left_of_eq_true _ _ (eq_true h0), hq0, Rat.zero_mul, Rat.zero_add]
    exact ⟨Rat.le_refl, Rat.mul_pos (twoPowInv_pos n) (twoPowInv_pos n)⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]
    have hnum_eq : (q.num.toNat : Int) = q.num := by omega
    let k := Nat.sqrt (q.num.toNat * 4 ^ n / q.den)
    have h4 : (2 : Rat) ^ n * (2 : Rat) ^ n = ((4 ^ n : Nat) : Rat) := by
      have h2 : ((2 : Nat) : Rat) = (2 : Rat) := rfl
      rw [← h2, ← Rat.natCast_pow, ← Rat.natCast_mul, ← Nat.mul_pow]
    have h4pos : (0 : Rat) < ((4 ^ n : Nat) : Rat) :=
      Rat.natCast_pos.mpr (Nat.pow_pos (by decide))
    have hq_eq : q = (q.num.toNat : Rat) / (q.den : Rat) := by
      rw [← Rat.intCast_natCast, hnum_eq, ← Rat.mkRat_eq_div, Rat.mkRat_self]
    have hdpos : (0 : Rat) < (q.den : Rat) := Rat.natCast_pos.mpr q.den_pos
    have hsq_div : ∀ (a : Rat), (a / (2 : Rat) ^ n) * (a / (2 : Rat) ^ n) =
        (a * a) / ((4 ^ n : Nat) : Rat) := fun a => by
      rw [Rat.div_def, Rat.div_def, ← h4, Rat.inv_mul_rev]; grind
    have hdiv_mul : ∀ (a b c : Rat), (a / b) * c = (a * c) / b := fun a b c => by
      rw [Rat.div_def, Rat.div_def]; grind
    constructor
    · change ((k : Rat) / (2 : Rat) ^ n) * ((k : Rat) / (2 : Rat) ^ n) ≤ q
      rw [hsq_div, rat_div_le_iff h4pos, hq_eq, hdiv_mul, rat_le_div_iff hdpos]
      have hnat : k * k * q.den ≤ q.num.toNat * 4 ^ n :=
        Nat.le_trans (Nat.mul_le_mul_right q.den (Nat.sqrt_le _)) (Nat.div_mul_le_self _ _)
      simpa [Rat.natCast_mul] using Rat.natCast_le_natCast.mpr hnat
    · change q < ((k : Rat) / (2 : Rat) ^ n + twoPowInv n) *
        ((k : Rat) / (2 : Rat) ^ n + twoPowInv n)
      unfold twoPowInv
      have hsum : (k : Rat) / (2 : Rat) ^ n + 1 / (2 : Rat) ^ n =
          ((k + 1 : Nat) : Rat) / (2 : Rat) ^ n := by
        rw [Rat.natCast_add, Rat.div_def, Rat.div_def, Rat.div_def]; grind
      rw [hsum, hsq_div, Rat.lt_div_iff h4pos, hq_eq, hdiv_mul, Rat.div_lt_iff hdpos]
      have hnat : q.num.toNat * 4 ^ n < (k + 1) * (k + 1) * q.den := by
        have hrem : q.num.toNat * 4 ^ n < (q.num.toNat * 4 ^ n / q.den + 1) * q.den := by
          have := Nat.div_add_mod (q.num.toNat * 4 ^ n) q.den
          have := Nat.mod_lt (q.num.toNat * 4 ^ n) q.den_pos
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm _ q.den]; omega
        exact Nat.lt_of_lt_of_le hrem (Nat.mul_le_mul_right q.den (Nat.lt_succ_sqrt _))
      simpa [Rat.natCast_mul] using Rat.natCast_lt_natCast.mpr hnat

private theorem sqrtRat_dist_le {u v : Rat} (hu : 0 ≤ u) (hv : 0 ≤ v) {m n : Nat}
    (huv : (u - v).abs ≤ twoPowInv (2 * m + 2) + twoPowInv (2 * n + 2)) :
    (sqrtRat u (m + 1) - sqrtRat v (n + 1)).abs ≤ twoPowInv m + twoPowInv n := by
  have hhalf : ∀ a b : Rat, 0 ≤ a → 0 ≤ b → ∀ i j : Nat,
      (a - b).abs ≤ twoPowInv (2 * i + 2) + twoPowInv (2 * j + 2) →
      sqrtRat a (i + 1) - sqrtRat b (j + 1) ≤ twoPowInv i + twoPowInv j := by
    intro a b ha hb i j hab
    let ra := sqrtRat a (i + 1); let rb := sqrtRat b (j + 1)
    have hrb0 := sqrtRat_nonneg b (j + 1)
    have ha_sq := (sqrtRat_sq_bounds ha (i + 1)).1
    have hb_sq := (sqrtRat_sq_bounds hb (j + 1)).2
    let ε := twoPowInv (i + 1) + twoPowInv (j + 1)
    have hε0 : 0 ≤ ε := Rat.add_nonneg (twoPowInv_nonneg _) (twoPowInv_nonneg _)
    by_cases hle : ra ≤ rb + twoPowInv (j + 1)
    · have := twoPowInv_anti (show j ≤ j + 1 by omega); have := twoPowInv_nonneg i; grind
    · let d := ra - (rb + twoPowInv (j + 1))
      have hd0 : 0 < d := by grind
      have hsq : d * d ≤ ra * ra - (rb + twoPowInv (j + 1)) * (rb + twoPowInv (j + 1)) := by
        have hfac : ra * ra - (rb + twoPowInv (j + 1)) * (rb + twoPowInv (j + 1)) =
            d * (ra + (rb + twoPowInv (j + 1))) := by grind
        rw [hfac]; have := twoPowInv_nonneg (j + 1)
        exact Rat.mul_le_mul_of_nonneg_left (by grind) (Rat.le_of_lt hd0)
      have hε_sq : twoPowInv (2 * i + 2) + twoPowInv (2 * j + 2) ≤ ε * ε := by
        rw [show 2 * i + 2 = (i + 1) + (i + 1) by omega,
          show 2 * j + 2 = (j + 1) + (j + 1) by omega,
          twoPowInv_add (i + 1) (i + 1), twoPowInv_add (j + 1) (j + 1)]
        have hcross : 0 ≤ twoPowInv (i + 1) * twoPowInv (j + 1) :=
          Rat.mul_nonneg (twoPowInv_nonneg (i + 1)) (twoPowInv_nonneg (j + 1))
        have hexp : ε * ε = twoPowInv (i + 1) * twoPowInv (i + 1) +
            twoPowInv (j + 1) * twoPowInv (j + 1) +
            (twoPowInv (i + 1) * twoPowInv (j + 1) +
              twoPowInv (i + 1) * twoPowInv (j + 1)) := by dsimp only [ε]; grind
        have hcross2 : 0 ≤ twoPowInv (i + 1) * twoPowInv (j + 1) +
            twoPowInv (i + 1) * twoPowInv (j + 1) := Rat.add_nonneg hcross hcross
        rw [hexp]
        have := (Rat.add_le_add_left (c := twoPowInv (i + 1) * twoPowInv (i + 1) +
          twoPowInv (j + 1) * twoPowInv (j + 1))).mpr hcross2
        simpa [Rat.add_zero] using this
      have hd_le : d ≤ ε := by
        by_cases hde : d ≤ ε
        · exact hde
        · have hgt : ε < d := by grind
          have := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hgt) hε0
          have := Rat.mul_lt_mul_of_pos_right hgt hd0
          have := (rat_abs_le_iff.mp hab).2; grind
      have := twoPowInv_add_self j; have := twoPowInv_anti (show i ≤ i + 1 by omega); grind
  rw [rat_abs_le_iff]
  have := hhalf u v hu hv m n huv
  have := hhalf v u hv hu n m (by rw [Rat.abs_sub_comm, Rat.add_comm]; exact huv); grind

private theorem rat_max_zero_lip (a b : Rat) :
    (max (0 : Rat) a - max (0 : Rat) b).abs ≤ (a - b).abs := by
  unfold Rat.abs; split <;> split <;> grind

private def RegSeq.sqrt (x : RegSeq) : RegSeq where
  approx n := sqrtRat (max (0 : Rat) (x.approx (2 * n + 2))) (n + 1)
  regular m n := by
    have hnn : ∀ q : Rat, 0 ≤ max (0 : Rat) q := fun q => by grind
    exact sqrtRat_dist_le (hnn _) (hnn _)
      (Rat.le_trans (rat_max_zero_lip _ _) (x.regular (2 * m + 2) (2 * n + 2)))

private theorem RegSeq.sqrt_congr {x y : RegSeq} (hxy : x.Equiv y) : x.sqrt.Equiv y.sqrt :=
  fun n => by
    have hnn : ∀ q : Rat, 0 ≤ max (0 : Rat) q := fun q => by grind
    exact sqrtRat_dist_le (hnn _) (hnn _)
      (Rat.le_trans (rat_max_zero_lip _ _) (hxy (2 * n + 2)))

/-- Exact principal square root `√x` on `CReal` (`cSqrt x = 0` for `x ≤ 0`). -/
public def cSqrt : CReal → CReal :=
  Quotient.lift (fun x => Quotient.mk RegSeq.setoid x.sqrt)
    (fun _ _ h => Quotient.sound (RegSeq.sqrt_congr h))

public theorem cSqrt_nonneg (x : CReal) : 0 ≤ cSqrt x := by
  induction x using Quotient.ind with | _ a =>
  intro n
  have := sqrtRat_nonneg (max (0 : Rat) (a.approx (2 * n + 2))) (n + 1)
  have := twoPowInv_nonneg n; change 0 ≤ sqrtRat _ (n + 1) + twoPowInv n + twoPowInv n; grind

public theorem cSqrt_mul_self {x : CReal} (hx : 0 ≤ x) : cSqrt x * cSqrt x = x := by
  induction x using Quotient.ind with | _ a =>
  apply Quotient.sound
  have hsq := RegSeq.close_of_close_mul a.sqrt.close_self a.sqrt.close_self
    a.sqrt.exists_bound a.sqrt.exists_bound
  obtain ⟨B, hB⟩ := a.sqrt.exists_bound
  have ha_close : a.Close (fun n => a.sqrt.approx n * a.sqrt.approx n) := by
    refine ⟨2 * B + 5, fun n => ?_⟩
    let u := max (0 : Rat) (a.approx (2 * n + 2))
    have hu0 : 0 ≤ u := by grind
    have hbounds := sqrtRat_sq_bounds hu0 (n + 1)
    have hsr : (u - a.sqrt.approx n * a.sqrt.approx n).abs ≤
        ((2 * B + 1 : Nat) : Rat) * twoPowInv n := by
      change (u - sqrtRat u (n + 1) * sqrtRat u (n + 1)).abs ≤ _
      rw [Rat.abs_of_nonneg (by grind)]
      let r := sqrtRat u (n + 1)
      have hrB : r ≤ (B : Rat) := Rat.le_trans (rat_abs_le_iff.mp Rat.le_refl).2 (hB n)
      have h1 : twoPowInv (n + 1) ≤ 1 := twoPowInv_zero ▸ twoPowInv_anti (Nat.zero_le _)
      have hmul := Rat.mul_le_mul_of_nonneg_right
        (show r + r + twoPowInv (n + 1) ≤ (B : Rat) + (B : Rat) + 1 by grind)
        (twoPowInv_nonneg (n + 1))
      have ha' := Rat.mul_le_mul_of_nonneg_left (twoPowInv_anti (show n ≤ n + 1 by omega))
        (show 0 ≤ (B : Rat) + (B : Rat) + 1 by
          have : (0 : Rat) ≤ (B : Rat) := Rat.natCast_nonneg; grind)
      simp only [Rat.natCast_add, Rat.natCast_mul]; grind
    have hmax : (a.approx (2 * n + 2) - u).abs ≤ twoPowInv n + twoPowInv n := by
      have hge : 0 ≤ a.approx (2 * n + 2) + twoPowInv (2 * n + 2) + twoPowInv (2 * n + 2) :=
        hx (2 * n + 2)
      have := twoPowInv_anti (show n ≤ 2 * n + 2 by omega); have := twoPowInv_nonneg n
      change (a.approx (2 * n + 2) - max (0 : Rat) (a.approx (2 * n + 2))).abs ≤ _
      unfold Rat.abs; split <;> grind
    have := a.regular n (2 * n + 2); have := twoPowInv_anti (show n ≤ 2 * n + 2 by omega)
    have := rat_abs_sub_le (a.approx n) (a.approx (2 * n + 2)) (a.sqrt.approx n * a.sqrt.approx n)
    have := rat_abs_sub_le (a.approx (2 * n + 2)) u (a.sqrt.approx n * a.sqrt.approx n)
    simp only [Rat.natCast_add, Rat.natCast_mul] at hsr ⊢; grind
  exact RegSeq.equiv_of_close hsq ha_close

/-! ### Global `cAtan`, `cLog`, and `cAtanh` -/

private noncomputable def atanHalve (x : CReal) : CReal := x / (1 + cSqrt (1 + x * x))

/-- Exact `atan(x)` on all of `ℝ` via double half-angle reduction into `[-1/2, 1/2]`. -/
public noncomputable def cAtan (x : CReal) : CReal :=
  CReal.ofRat 4 * cAtanHalf (atanHalve (atanHalve x))

private theorem exists_int_step (P : Int → Prop) (a : Int) (d : Nat)
    (ha : P a) (hnd : ¬ P (a + d)) : ∃ k : Int, P k ∧ ¬ P (k + 1) := by
  induction d with
  | zero => exact absurd (by simpa using ha) hnd
  | succ r ih =>
    by_cases hr : P (a + r)
    · exact ⟨a + r, hr, by simpa [Int.add_assoc] using hnd⟩
    · exact ih hr

private theorem exists_binary_scale {x : CReal} (hx : (0 : CReal) < x) :
    ∃ k : Int, CReal.ofRat (1 / 2) ≤ x * CReal.ofRat ((2 : Rat) ^ (-k)) ∧
      x * CReal.ofRat ((2 : Rat) ^ (-k)) ≤ CReal.ofRat 2 := by
  let a := CReal.rep x; have hxa : Quotient.mk RegSeq.setoid a = x := CReal.mk_rep x
  have hne : ¬ a.Equiv (RegSeq.ofRat 0) := fun heq =>
    hx.2 (Eq.symm (by rw [← hxa]; exact Quotient.sound heq))
  obtain ⟨m, hm⟩ := RegSeq.exists_sep_of_ne_zero hne
  have hlo : CReal.ofRat ((2 : Rat) ^ (-(m + 1 : Int))) ≤ x := by
    rw [← hxa]; intro n
    have hpow : (2 : Rat) ^ (-(m + 1 : Int)) = twoPowInv (m + 1) := by
      rw [show (-(m + 1 : Int)) = -((m + 1 : Nat) : Int) by omega, Rat.zpow_neg, Rat.zpow_natCast]
      unfold twoPowInv; rw [Rat.div_def, Rat.one_mul]
    change (2 : Rat) ^ (-(m + 1 : Int)) ≤ a.approx n + twoPowInv n + twoPowInv n; rw [hpow]
    let k := max n (m + 2); have habs := hm k (by omega)
    have hpos : twoPowInv m ≤ a.approx k := by
      by_cases ha0 : 0 ≤ a.approx k
      · rwa [Rat.abs_of_nonneg ha0] at habs
      · rw [Rat.abs_of_nonpos (by grind)] at habs
        have h0 := (hxa.symm ▸ hx.1 : (0 : CReal) ≤ Quotient.mk RegSeq.setoid a) k
        change 0 ≤ a.approx k + twoPowInv k + twoPowInv k at h0
        have := twoPowInv_anti (show m + 2 ≤ k by omega)
        have := twoPowInv_add_self (m + 1); have := twoPowInv_add_self m
        have := twoPowInv_pos (m + 1); grind
    have := (rat_abs_le_iff.mp (a.regular k n)).2
    have := twoPowInv_anti (show m ≤ m + 1 by omega)
    have := twoPowInv_anti (show n ≤ k by omega); grind
  have hhi : ¬ CReal.ofRat ((2 : Rat) ^ ((a.boundExp + 1 : Nat) : Int)) ≤ x := by
    rw [← hxa]; intro hle; have h0 := hle 2
    change (2 : Rat) ^ ((a.boundExp + 1 : Nat) : Int) ≤ a.approx 2 + twoPowInv 2 + twoPowInv 2 at h0
    rw [Rat.zpow_natCast, Rat.pow_succ] at h0
    have h2 : twoPowInv 2 + twoPowInv 2 = (1 / 2 : Rat) := by
      rw [twoPowInv_add_self]; unfold twoPowInv; rw [Rat.pow_one]
    rw [Rat.add_assoc, h2] at h0
    have h2' : (1 / 2 : Rat) < 1 := by grind
    have := Rat.le_trans (rat_abs_le_iff.mp Rat.le_refl).2 (a.abs_le_pow_boundExp 2)
    have : (1 : Rat) ≤ (2 : Rat) ^ a.boundExp := by
      simpa using rat_pow_mono (a := (2 : Rat)) (by decide) (Nat.zero_le a.boundExp)
    grind
  let lo : Int := -(m + 1 : Int); let d : Nat := a.boundExp + m + 2
  have hd_eq : lo + (d : Int) = ((a.boundExp + 1 : Nat) : Int) := by omega
  obtain ⟨k, hk1, hk2⟩ := exists_int_step (fun j => CReal.ofRat ((2 : Rat) ^ j) ≤ x) lo d hlo
    (hd_eq ▸ hhi)
  have hk2' : x ≤ CReal.ofRat ((2 : Rat) ^ (k + 1)) := (CReal.le_total x _).resolve_right hk2
  have hpos2 : (0 : CReal) ≤ CReal.ofRat ((2 : Rat) ^ (-k)) :=
    CReal.ofRat_le_iff 0 _ |>.mpr (Rat.le_of_lt (Rat.zpow_pos (by decide)))
  refine ⟨k, ?_, ?_⟩
  · have h1 := CReal.mul_le_mul_of_nonneg_right hk1 hpos2
    rw [← CReal.ofRat_mul, ← Rat.zpow_add (by decide), Int.add_right_neg, Rat.zpow_zero] at h1
    exact CReal.le_trans (CReal.ofRat_le_iff _ _ |>.mpr (show (1 / 2 : Rat) ≤ 1 by grind)) h1
  · have h2 := CReal.mul_le_mul_of_nonneg_right hk2' hpos2
    rw [← CReal.ofRat_mul, ← Rat.zpow_add (by decide)] at h2
    have heq : k + 1 + -k = 1 := by omega
    rwa [heq, Rat.zpow_one] at h2

/-- Exact natural logarithm `ln(x)` on `ℝ_{>0}` via binary reduction into `[1/2, 2]`
and `ln(m) = 2 * atanh((m - 1) / (m + 1))` (returning `0` for `x ≤ 0`). -/
public noncomputable def cLog (x : CReal) : CReal :=
  haveI := Classical.propDecidable
  if hx : (0 : CReal) < x then
    let k := Classical.choose (exists_binary_scale hx)
    let m := x * CReal.ofRat ((2 : Rat) ^ (-k))
    CReal.ofRat 2 * cAtanhHalf ((m - 1) / (m + 1)) + CReal.ofRat (k : Rat) * cLog2
  else 0

/-- Exact inverse hyperbolic tangent `atanh(x) = (1/2) * ln((1 + x) / (1 - x))` on `(-1, 1)`
(returning `0` outside `(-1, 1)`). -/
public noncomputable def cAtanh (x : CReal) : CReal :=
  haveI := Classical.propDecidable
  if (-(1 : CReal) < x) ∧ (x < 1) then
    CReal.ofRat (1 / 2) * cLog ((1 + x) / (1 - x))
  else 0

/-! ## 8. Transcendental Series Approximation, Lipschitz, & Unfolding Lemmas -/

private theorem RegSeq.ofLipSeries_ofRat_approx
    (term : Rat → Nat → Rat) (bound : Nat → Nat)
    (htail : ∀ B : Nat, 1 ≤ B → ∀ q : Rat, q.abs ≤ (B : Rat) → ∀ k,
      (term q k).abs ≤ (bound B : Rat) * twoPowInv (k + 1))
    (hlip : ∀ B : Nat, 1 ≤ B → ∀ a b : Rat, a.abs ≤ (B : Rat) → b.abs ≤ (B : Rat) → ∀ k,
      (term a k - term b k).abs ≤ ((a - b).abs * (bound B : Rat)) * twoPowInv (k + 1))
    {q : Rat} {B : Nat} (hB : 1 ≤ B) (hq : q.abs ≤ (B : Rat)) (N : Nat) :
    let u := RegSeq.ofLipSeries term bound htail hlip (RegSeq.ofRat q)
    let M : Rat := (bound B : Rat)
    CReal.ofRat (ratSum (term q) N - M * twoPowInv N) ≤ Quotient.mk RegSeq.setoid u ∧
    Quotient.mk RegSeq.setoid u ≤ CReal.ofRat (ratSum (term q) N + M * twoPowInv N) := by
  dsimp only
  let u := RegSeq.ofLipSeries term bound htail hlip (RegSeq.ofRat q)
  let M : Rat := (bound B : Rat)
  let s := bound (2 ^ (RegSeq.ofRat q).boundExp) + 1
  have hrad : 0 ≤ M * twoPowInv N := Rat.mul_nonneg Rat.natCast_nonneg (twoPowInv_nonneg N)
  have hball : CReal.inBall (Quotient.mk RegSeq.setoid u)
      ⟨ratSum (term q) N, M * twoPowInv N, hrad⟩ := by
    apply CReal.inBall_of_approx
    intro n
    apply le_of_forall_add_twoPowInv 1
    intro k
    let m := N + k
    have htri := rat_abs_sub_le (u.approx n) (u.approx m) (ratSum (term q) N)
    have hreg := u.regular n m
    have htail_m : (u.approx m - ratSum (term q) N).abs ≤ M * twoPowInv N := by
      change (ratSum (term q) (m + s + 1) - ratSum (term q) N).abs ≤ M * twoPowInv N
      have h1 := ratSum_sub_abs_le (term q) (fun j => M * twoPowInv (j + 1))
        (htail B hB q hq) (m := N) (n := m + s + 1) (by omega)
      rw [ratSum_scale, ratSum_scale] at h1
      have h2 := Rat.mul_le_mul_of_nonneg_left (c := M)
        (ratSum_twoPowInv_tail (show N ≤ m + s + 1 by omega)) Rat.natCast_nonneg
      grind
    have hanti := twoPowInv_anti (show k ≤ m by omega)
    have h1 : ((1 : Nat) : Rat) * twoPowInv k = twoPowInv k := by
      change (1 : Rat) * twoPowInv k = twoPowInv k; rw [Rat.one_mul]
    rw [h1]; grind
  exact hball

private theorem RegSeq.ofLipSeries_lip
    (term : Rat → Nat → Rat) (bound : Nat → Nat)
    (htail : ∀ B : Nat, 1 ≤ B → ∀ q : Rat, q.abs ≤ (B : Rat) → ∀ k,
      (term q k).abs ≤ (bound B : Rat) * twoPowInv (k + 1))
    (hlip : ∀ B : Nat, 1 ≤ B → ∀ a b : Rat, a.abs ≤ (B : Rat) → b.abs ≤ (B : Rat) → ∀ k,
      (term a k - term b k).abs ≤ ((a - b).abs * (bound B : Rat)) * twoPowInv (k + 1))
    {B : Nat} (hB : 1 ≤ B) {x y : RegSeq}
    (hxB : ∀ m, (x.approx m).abs ≤ (B : Rat))
    (hyB : ∀ m, (y.approx m).abs ≤ (B : Rat))
    {δ : Rat} (_hδ : 0 ≤ δ)
    (hxy : CReal.ofRat (-δ) ≤ Quotient.mk RegSeq.setoid x - Quotient.mk RegSeq.setoid y ∧
           Quotient.mk RegSeq.setoid x - Quotient.mk RegSeq.setoid y ≤ CReal.ofRat δ) :
    let fx := Quotient.mk RegSeq.setoid (RegSeq.ofLipSeries term bound htail hlip x)
    let fy := Quotient.mk RegSeq.setoid (RegSeq.ofLipSeries term bound htail hlip y)
    CReal.ofRat (-((bound B : Rat) * δ)) ≤ fx - fy ∧
    fx - fy ≤ CReal.ofRat ((bound B : Rat) * δ) := by
  dsimp only
  let ux := RegSeq.ofLipSeries term bound htail hlip x
  let uy := RegSeq.ofLipSeries term bound htail hlip y
  let M : Rat := (bound B : Rat)
  have hclose : ∀ (z : RegSeq), (∀ i, (z.approx i).abs ≤ (B : Rat)) →
      ∀ m : Nat, ((RegSeq.ofLipSeries term bound htail hlip z).approx m -
        ratSum (term (z.approx m)) m).abs ≤ ((3 * bound B : Nat) : Rat) * twoPowInv m := by
    intro z hzB m
    let sz := bound (2 ^ z.boundExp) + 1
    dsimp only [RegSeq.ofLipSeries]
    have htri := rat_abs_sub_le (ratSum (term (z.approx (m + sz + 1))) (m + sz + 1))
      (ratSum (term (z.approx (m + sz + 1))) m) (ratSum (term (z.approx m)) m)
    have ht1 : (ratSum (term (z.approx (m + sz + 1))) (m + sz + 1) -
        ratSum (term (z.approx (m + sz + 1))) m).abs ≤ M * twoPowInv m := by
      have h1 := ratSum_sub_abs_le (term (z.approx (m + sz + 1)))
        (fun k => M * twoPowInv (k + 1)) (htail B hB _ (hzB _))
        (m := m) (n := m + sz + 1) (by omega)
      rw [ratSum_scale, ratSum_scale] at h1
      have := Rat.mul_le_mul_of_nonneg_left (c := M)
        (ratSum_twoPowInv_tail (show m ≤ m + sz + 1 by omega)) Rat.natCast_nonneg
      grind
    have ht2 : (ratSum (term (z.approx (m + sz + 1))) m - ratSum (term (z.approx m)) m).abs ≤
        (z.approx (m + sz + 1) - z.approx m).abs * M := by
      rw [ratSum_sub_eq]
      exact ratSum_lip_bound _ _ (Rat.mul_nonneg Rat.abs_nonneg Rat.natCast_nonneg)
        (hlip B hB _ _ (hzB _) (hzB _)) m
    have hzreg := z.regular (m + sz + 1) m
    have hanti := twoPowInv_anti (show m ≤ m + sz + 1 by omega)
    have := Rat.mul_le_mul_of_nonneg_right
      (show (z.approx (m + sz + 1) - z.approx m).abs ≤ twoPowInv m + twoPowInv m by grind)
      (show (0 : Rat) ≤ M from Rat.natCast_nonneg)
    simp only [Rat.natCast_mul]; grind
  have hxy_m : ∀ m : Nat, (x.approx m - y.approx m).abs ≤ δ + 6 * twoPowInv m := by
    intro m
    have hlo : -δ ≤ (x.approx (m + 1) + -y.approx (m + 1)) + twoPowInv m + twoPowInv m := hxy.1 m
    have hhi : (x.approx (m + 1) + -y.approx (m + 1)) ≤ δ + twoPowInv m + twoPowInv m := hxy.2 m
    have hxreg := rat_abs_le_iff.mp (x.regular m (m + 1))
    have hyreg := rat_abs_le_iff.mp (y.regular m (m + 1))
    have hanti := twoPowInv_anti (show m ≤ m + 1 by omega)
    rw [rat_abs_le_iff]; grind
  have hmain : ∀ n : Nat,
      (ux.approx (n + 1) - uy.approx (n + 1)).abs ≤ M * δ + twoPowInv n := by
    intro n
    apply le_of_forall_add_twoPowInv (12 * bound B + 2)
    intro m
    have hrx := ux.regular (n + 1) m
    have hry := uy.regular m (n + 1)
    have hcx := hclose x hxB m
    have hcy := hclose y hyB m
    have hlip_m : (ratSum (term (x.approx m)) m - ratSum (term (y.approx m)) m).abs ≤
        (x.approx m - y.approx m).abs * M := by
      rw [ratSum_sub_eq]
      exact ratSum_lip_bound _ _ (Rat.mul_nonneg Rat.abs_nonneg Rat.natCast_nonneg)
        (hlip B hB _ _ (hxB _) (hyB _)) m
    have hdm := Rat.mul_le_mul_of_nonneg_right (hxy_m m)
      (show (0 : Rat) ≤ M from Rat.natCast_nonneg)
    have h1 := rat_abs_sub_le (ux.approx (n + 1)) (ux.approx m) (uy.approx (n + 1))
    have h2 := rat_abs_sub_le (ux.approx m) (ratSum (term (x.approx m)) m) (uy.approx (n + 1))
    have h3 := rat_abs_sub_le (ratSum (term (x.approx m)) m)
      (ratSum (term (y.approx m)) m) (uy.approx (n + 1))
    have h4 := rat_abs_sub_le (ratSum (term (y.approx m)) m) (uy.approx m) (uy.approx (n + 1))
    have hcomm : (ratSum (term (y.approx m)) m - uy.approx m).abs =
        (uy.approx m - ratSum (term (y.approx m)) m).abs := Rat.abs_sub_comm
    have h2n := twoPowInv_add_self n
    simp only [Rat.natCast_add, Rat.natCast_mul] at hcx hcy ⊢; grind
  constructor
  · intro n
    have h1 := (rat_abs_le_iff.mp (hmain n)).1
    have hnn := twoPowInv_nonneg n
    change -(M * δ) ≤ (ux.approx (n + 1) + -uy.approx (n + 1)) + twoPowInv n + twoPowInv n
    grind
  · intro n
    have h1 := (rat_abs_le_iff.mp (hmain n)).2
    have hnn := twoPowInv_nonneg n
    change (ux.approx (n + 1) + -uy.approx (n + 1)) ≤ M * δ + twoPowInv n + twoPowInv n
    grind

private theorem RegSeq.ofLipSeries_lip_box
    (term : Rat → Nat → Rat) (bound : Nat → Nat)
    (htail : ∀ B : Nat, 1 ≤ B → ∀ q : Rat, q.abs ≤ (B : Rat) → ∀ k,
      (term q k).abs ≤ (bound B : Rat) * twoPowInv (k + 1))
    (hlip : ∀ B : Nat, 1 ≤ B → ∀ a b : Rat, a.abs ≤ (B : Rat) → b.abs ≤ (B : Rat) → ∀ k,
      (term a k - term b k).abs ≤ ((a - b).abs * (bound B : Rat)) * twoPowInv (k + 1))
    (B : Nat) (hB : 1 ≤ B) {x y : CReal} {δ : Rat} (hδ : 0 ≤ δ)
    (hx : CReal.ofRat (-(B : Rat)) ≤ x ∧ x ≤ CReal.ofRat (B : Rat))
    (hy : CReal.ofRat (-(B : Rat)) ≤ y ∧ y ≤ CReal.ofRat (B : Rat))
    (hxy : CReal.ofRat (-δ) ≤ x - y ∧ x - y ≤ CReal.ofRat δ) :
    let F : CReal → CReal := Quotient.lift
      (fun u => Quotient.mk RegSeq.setoid (RegSeq.ofLipSeries term bound htail hlip u))
      (fun _ _ h => Quotient.sound (RegSeq.ofLipSeries_congr term bound htail hlip h))
    CReal.ofRat (-((bound B : Rat) * δ)) ≤ F x - F y ∧
    F x - F y ≤ CReal.ofRat ((bound B : Rat) * δ) := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  let box : RatBall := ⟨0, (B : Rat), Rat.natCast_nonneg⟩
  have hax : CReal.inBall (Quotient.mk RegSeq.setoid a) box := by
    unfold CReal.inBall; dsimp only [box]
    have h1 : (0 : Rat) - (B : Rat) = -(B : Rat) := by grind
    have h2 : (0 : Rat) + (B : Rat) = (B : Rat) := by grind
    rw [h1, h2]; exact hx
  have hby : CReal.inBall (Quotient.mk RegSeq.setoid b) box := by
    unfold CReal.inBall; dsimp only [box]
    have h1 : (0 : Rat) - (B : Rat) = -(B : Rat) := by grind
    have h2 : (0 : Rat) + (B : Rat) = (B : Rat) := by grind
    rw [h1, h2]; exact hy
  have hae : Quotient.mk RegSeq.setoid a = Quotient.mk RegSeq.setoid (a.clampBall box) :=
    Quotient.sound (RegSeq.equiv_clampBall hax)
  have hbe : Quotient.mk RegSeq.setoid b = Quotient.mk RegSeq.setoid (b.clampBall box) :=
    Quotient.sound (RegSeq.equiv_clampBall hby)
  rw [hae, hbe] at hxy ⊢
  exact RegSeq.ofLipSeries_lip term bound htail hlip hB
    (fun m => by
      have := inBall_iff_abs.mp (a.clampBall_inBall box m)
      dsimp only [box] at this
      have hsub : (a.clampBall box).approx m - 0 = (a.clampBall box).approx m := by grind
      rwa [hsub] at this)
    (fun m => by
      have := inBall_iff_abs.mp (b.clampBall_inBall box m)
      dsimp only [box] at this
      have hsub : (b.clampBall box).approx m - 0 = (b.clampBall box).approx m := by grind
      rwa [hsub] at this)
    hδ hxy

public theorem cLog2_approx (n : Nat) :
    CReal.ofRat (ratSum (fun k => (1 : Rat) / (((k + 1 : Nat) : Rat) * (2 : Rat) ^ (k + 1))) n -
      twoPowInv n) ≤ cLog2 ∧
    cLog2 ≤ CReal.ofRat
      (ratSum (fun k => (1 : Rat) / (((k + 1 : Nat) : Rat) * (2 : Rat) ^ (k + 1))) n +
        twoPowInv n) := by
  let f : Nat → Rat := fun k => (1 : Rat) / (((k + 1 : Nat) : Rat) * (2 : Rat) ^ (k + 1))
  have hball : CReal.inBall cLog2 ⟨ratSum f n, twoPowInv n, twoPowInv_nonneg n⟩ := by
    unfold cLog2
    apply CReal.inBall_of_approx
    intro m
    rw [Rat.add_comm]
    exact RegSeq.regular _ m n
  exact hball

public theorem cAtanHalf_ofRat_approx {q : Rat} (hq : q.abs ≤ 1 / 2) (N : Nat) :
    let term : Nat → Rat := fun k =>
      (if k % 2 = 1 then (-1 : Rat) else 1) * q ^ (2 * k + 1) / ((2 * k + 1 : Nat) : Rat)
    CReal.ofRat (ratSum term N - 2 * twoPowInv N) ≤ cAtanHalf (CReal.ofRat q) ∧
    cAtanHalf (CReal.ofRat q) ≤ CReal.ofRat (ratSum term N + 2 * twoPowInv N) := by
  have hq1 : q.abs ≤ ((1 : Nat) : Rat) := by grind
  have h := RegSeq.ofLipSeries_ofRat_approx (atanClampedTerm true) (fun _ => 2)
    (atanClamped_tail true) (atanClamped_lip true) (Nat.le_refl 1) hq1 N
  have hclamp : clampRat (-(1 / 2 : Rat)) (1 / 2 : Rat) q = q := by
    unfold clampRat; have := rat_abs_le_iff.mp hq; grind
  have hterm : atanClampedTerm true q = fun k =>
      (if k % 2 = 1 then (-1 : Rat) else 1) * q ^ (2 * k + 1) / ((2 * k + 1 : Nat) : Rat) := by
    funext k; unfold atanClampedTerm; rw [hclamp]
    by_cases hk : k % 2 = 1 <;> simp [hk]
  rw [hterm] at h
  exact h

public theorem cAtanHalf_lip {x y : CReal} {δ : Rat} (hδ : 0 ≤ δ)
    (hxy : CReal.ofRat (-δ) ≤ x - y ∧ x - y ≤ CReal.ofRat δ) :
    CReal.ofRat (-(2 * δ)) ≤ cAtanHalf x - cAtanHalf y ∧
    cAtanHalf x - cAtanHalf y ≤ CReal.ofRat (2 * δ) := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  let B := max (2 ^ a.boundExp) (2 ^ b.boundExp)
  have hB : 1 ≤ B := Nat.le_trans Nat.one_le_two_pow (Nat.le_max_left _ _)
  have haB : ∀ m, (a.approx m).abs ≤ (B : Rat) := fun m =>
    Rat.le_trans (a.abs_le_pow_boundExp m) (by
      have := Rat.natCast_le_natCast.mpr (Nat.le_max_left (2 ^ a.boundExp) (2 ^ b.boundExp))
      rwa [Rat.natCast_pow] at this)
  have hbB : ∀ m, (b.approx m).abs ≤ (B : Rat) := fun m =>
    Rat.le_trans (b.abs_le_pow_boundExp m) (by
      have := Rat.natCast_le_natCast.mpr (Nat.le_max_right (2 ^ a.boundExp) (2 ^ b.boundExp))
      rwa [Rat.natCast_pow] at this)
  exact RegSeq.ofLipSeries_lip (atanClampedTerm true) (fun _ => 2)
    (atanClamped_tail true) (atanClamped_lip true) hB haB hbB hδ hxy

public theorem cAtanhHalf_ofRat_approx {q : Rat} (hq : q.abs ≤ 1 / 2) (N : Nat) :
    let term : Nat → Rat := fun k => q ^ (2 * k + 1) / ((2 * k + 1 : Nat) : Rat)
    CReal.ofRat (ratSum term N - 2 * twoPowInv N) ≤ cAtanhHalf (CReal.ofRat q) ∧
    cAtanhHalf (CReal.ofRat q) ≤ CReal.ofRat (ratSum term N + 2 * twoPowInv N) := by
  have hq1 : q.abs ≤ ((1 : Nat) : Rat) := by grind
  have h := RegSeq.ofLipSeries_ofRat_approx (atanClampedTerm false) (fun _ => 2)
    (atanClamped_tail false) (atanClamped_lip false) (Nat.le_refl 1) hq1 N
  have hclamp : clampRat (-(1 / 2 : Rat)) (1 / 2 : Rat) q = q := by
    unfold clampRat; have := rat_abs_le_iff.mp hq; grind
  have hterm : atanClampedTerm false q = fun k => q ^ (2 * k + 1) / ((2 * k + 1 : Nat) : Rat) := by
    funext k; unfold atanClampedTerm; rw [hclamp]; simp [Rat.one_mul]
  rw [hterm] at h
  exact h

public theorem cAtanhHalf_lip {x y : CReal} {δ : Rat} (hδ : 0 ≤ δ)
    (hxy : CReal.ofRat (-δ) ≤ x - y ∧ x - y ≤ CReal.ofRat δ) :
    CReal.ofRat (-(2 * δ)) ≤ cAtanhHalf x - cAtanhHalf y ∧
    cAtanhHalf x - cAtanhHalf y ≤ CReal.ofRat (2 * δ) := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  let B := max (2 ^ a.boundExp) (2 ^ b.boundExp)
  have hB : 1 ≤ B := Nat.le_trans Nat.one_le_two_pow (Nat.le_max_left _ _)
  have haB : ∀ m, (a.approx m).abs ≤ (B : Rat) := fun m =>
    Rat.le_trans (a.abs_le_pow_boundExp m) (by
      have := Rat.natCast_le_natCast.mpr (Nat.le_max_left (2 ^ a.boundExp) (2 ^ b.boundExp))
      rwa [Rat.natCast_pow] at this)
  have hbB : ∀ m, (b.approx m).abs ≤ (B : Rat) := fun m =>
    Rat.le_trans (b.abs_le_pow_boundExp m) (by
      have := Rat.natCast_le_natCast.mpr (Nat.le_max_right (2 ^ a.boundExp) (2 ^ b.boundExp))
      rwa [Rat.natCast_pow] at this)
  exact RegSeq.ofLipSeries_lip (atanClampedTerm false) (fun _ => 2)
    (atanClamped_tail false) (atanClamped_lip false) hB haB hbB hδ hxy

public theorem cExp_ofRat_approx {q : Rat} {B : Nat} (hB : 1 ≤ B) (hq : q.abs ≤ (B : Rat))
    (N : Nat) :
    let term : Nat → Rat := fun k => q ^ k / (natFact k : Rat)
    let M : Rat := ((4 * (2 * B) ^ (2 * B) : Nat) : Rat)
    CReal.ofRat (ratSum term N - M * twoPowInv N) ≤ cExp (CReal.ofRat q) ∧
    cExp (CReal.ofRat q) ≤ CReal.ofRat (ratSum term N + M * twoPowInv N) := by
  have h := RegSeq.ofLipSeries_ofRat_approx (entireTerm false id) entireBound
    (entireTerm_tail false id (fun _ => Nat.le_refl _))
    (entireTerm_lip false id (fun _ => Nat.le_refl _)) hB hq N
  have hterm : entireTerm false id q = fun k => q ^ k / (natFact k : Rat) := by
    funext k; unfold entireTerm; simp [Rat.one_mul]
  rw [hterm] at h
  exact h

public theorem cExp_lip (B : Nat) (hB : 1 ≤ B) {x y : CReal} {δ : Rat} (hδ : 0 ≤ δ)
    (hx : CReal.ofRat (-(B : Rat)) ≤ x ∧ x ≤ CReal.ofRat (B : Rat))
    (hy : CReal.ofRat (-(B : Rat)) ≤ y ∧ y ≤ CReal.ofRat (B : Rat))
    (hxy : CReal.ofRat (-δ) ≤ x - y ∧ x - y ≤ CReal.ofRat δ) :
    let M : Rat := ((4 * (2 * B) ^ (2 * B) : Nat) : Rat)
    CReal.ofRat (-(M * δ)) ≤ cExp x - cExp y ∧ cExp x - cExp y ≤ CReal.ofRat (M * δ) :=
  RegSeq.ofLipSeries_lip_box (entireTerm false id) entireBound
    (entireTerm_tail false id (fun _ => Nat.le_refl _))
    (entireTerm_lip false id (fun _ => Nat.le_refl _)) B hB hδ hx hy hxy

public theorem cSin_ofRat_approx {q : Rat} {B : Nat} (hB : 1 ≤ B) (hq : q.abs ≤ (B : Rat))
    (N : Nat) :
    let term : Nat → Rat := fun k =>
      (if k % 2 = 1 then (-1 : Rat) else 1) * q ^ (2 * k + 1) / (natFact (2 * k + 1) : Rat)
    let M : Rat := ((4 * (2 * B) ^ (2 * B) : Nat) : Rat)
    CReal.ofRat (ratSum term N - M * twoPowInv N) ≤ cSin (CReal.ofRat q) ∧
    cSin (CReal.ofRat q) ≤ CReal.ofRat (ratSum term N + M * twoPowInv N) := by
  have h := RegSeq.ofLipSeries_ofRat_approx (entireTerm true (fun k => 2 * k + 1)) entireBound
    (entireTerm_tail true (fun k => 2 * k + 1) (fun k => by omega))
    (entireTerm_lip true (fun k => 2 * k + 1) (fun k => by omega)) hB hq N
  have hterm : entireTerm true (fun k => 2 * k + 1) q = fun k =>
      (if k % 2 = 1 then (-1 : Rat) else 1) * q ^ (2 * k + 1) / (natFact (2 * k + 1) : Rat) := by
    funext k; unfold entireTerm; by_cases hk : k % 2 = 1 <;> simp [hk]
  rw [hterm] at h
  exact h

public theorem cSin_lip (B : Nat) (hB : 1 ≤ B) {x y : CReal} {δ : Rat} (hδ : 0 ≤ δ)
    (hx : CReal.ofRat (-(B : Rat)) ≤ x ∧ x ≤ CReal.ofRat (B : Rat))
    (hy : CReal.ofRat (-(B : Rat)) ≤ y ∧ y ≤ CReal.ofRat (B : Rat))
    (hxy : CReal.ofRat (-δ) ≤ x - y ∧ x - y ≤ CReal.ofRat δ) :
    let M : Rat := ((4 * (2 * B) ^ (2 * B) : Nat) : Rat)
    CReal.ofRat (-(M * δ)) ≤ cSin x - cSin y ∧ cSin x - cSin y ≤ CReal.ofRat (M * δ) :=
  RegSeq.ofLipSeries_lip_box (entireTerm true (fun k => 2 * k + 1)) entireBound
    (entireTerm_tail true (fun k => 2 * k + 1) (fun k => by omega))
    (entireTerm_lip true (fun k => 2 * k + 1) (fun k => by omega)) B hB hδ hx hy hxy

public theorem cCos_ofRat_approx {q : Rat} {B : Nat} (hB : 1 ≤ B) (hq : q.abs ≤ (B : Rat))
    (N : Nat) :
    let term : Nat → Rat := fun k =>
      (if k % 2 = 1 then (-1 : Rat) else 1) * q ^ (2 * k) / (natFact (2 * k) : Rat)
    let M : Rat := ((4 * (2 * B) ^ (2 * B) : Nat) : Rat)
    CReal.ofRat (ratSum term N - M * twoPowInv N) ≤ cCos (CReal.ofRat q) ∧
    cCos (CReal.ofRat q) ≤ CReal.ofRat (ratSum term N + M * twoPowInv N) := by
  have h := RegSeq.ofLipSeries_ofRat_approx (entireTerm true (fun k => 2 * k)) entireBound
    (entireTerm_tail true (fun k => 2 * k) (fun k => by omega))
    (entireTerm_lip true (fun k => 2 * k) (fun k => by omega)) hB hq N
  have hterm : entireTerm true (fun k => 2 * k) q = fun k =>
      (if k % 2 = 1 then (-1 : Rat) else 1) * q ^ (2 * k) / (natFact (2 * k) : Rat) := by
    funext k; unfold entireTerm; by_cases hk : k % 2 = 1 <;> simp [hk]
  rw [hterm] at h
  exact h

public theorem cCos_lip (B : Nat) (hB : 1 ≤ B) {x y : CReal} {δ : Rat} (hδ : 0 ≤ δ)
    (hx : CReal.ofRat (-(B : Rat)) ≤ x ∧ x ≤ CReal.ofRat (B : Rat))
    (hy : CReal.ofRat (-(B : Rat)) ≤ y ∧ y ≤ CReal.ofRat (B : Rat))
    (hxy : CReal.ofRat (-δ) ≤ x - y ∧ x - y ≤ CReal.ofRat δ) :
    let M : Rat := ((4 * (2 * B) ^ (2 * B) : Nat) : Rat)
    CReal.ofRat (-(M * δ)) ≤ cCos x - cCos y ∧ cCos x - cCos y ≤ CReal.ofRat (M * δ) :=
  RegSeq.ofLipSeries_lip_box (entireTerm true (fun k => 2 * k)) entireBound
    (entireTerm_tail true (fun k => 2 * k) (fun k => by omega))
    (entireTerm_lip true (fun k => 2 * k) (fun k => by omega)) B hB hδ hx hy hxy

public theorem cPi_def_eq :
    cPi = CReal.ofRat 16 * cAtanHalf (CReal.ofRat (1 / 5)) -
      CReal.ofRat 4 * cAtanHalf (CReal.ofRat (1 / 239)) := by
  unfold cPi; rfl

public theorem cAtan_def_eq (x : CReal) :
    let h := fun u : CReal => u / (1 + cSqrt (1 + u * u))
    cAtan x = CReal.ofRat 4 * cAtanHalf (h (h x)) := by
  unfold cAtan atanHalve; rfl

public theorem cLog_spec {x : CReal} (hx : (0 : CReal) < x) :
    ∃ k : Int,
      CReal.ofRat (1 / 2) ≤ x * CReal.ofRat ((2 : Rat) ^ (-k)) ∧
      x * CReal.ofRat ((2 : Rat) ^ (-k)) ≤ CReal.ofRat 2 ∧
      cLog x =
        CReal.ofRat 2 * cAtanhHalf
          ((x * CReal.ofRat ((2 : Rat) ^ (-k)) - 1) /
           (x * CReal.ofRat ((2 : Rat) ^ (-k)) + 1)) +
        CReal.ofRat (k : Rat) * cLog2 := by
  unfold cLog
  rw [dite_eq_left_of_eq_true (eq_true hx)]
  exact ⟨Classical.choose (exists_binary_scale hx),
    (Classical.choose_spec (exists_binary_scale hx)).1,
    (Classical.choose_spec (exists_binary_scale hx)).2, rfl⟩

public theorem cLog_of_nonpos {x : CReal} (hx : ¬ (0 : CReal) < x) : cLog x = 0 := by
  unfold cLog; rw [dite_eq_right_of_eq_false (eq_false hx)]

public theorem cAtanh_of_mem {x : CReal} (h1 : -(1 : CReal) < x) (h2 : x < 1) :
    cAtanh x = CReal.ofRat (1 / 2) * cLog ((1 + x) / (1 - x)) := by
  unfold cAtanh; rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨h1, h2⟩)]

public theorem cAtanh_of_not_mem {x : CReal} (h : ¬ (-(1 : CReal) < x ∧ x < 1)) :
    cAtanh x = 0 := by
  unfold cAtanh; rw [ite_eq_right_of_eq_false _ _ (eq_false h)]

end LeanQbe.T.Examples.Flint.Ref
