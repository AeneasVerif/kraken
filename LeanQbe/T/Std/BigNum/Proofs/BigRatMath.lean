/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Std.BigNum.Spec
public import LeanQbe.T.Std.BigNum.Proofs.BigIntMath
import Init.Data.Rat.Lemmas

/-!
# Pure Mathematical & Algebraic Lemmas for `BigRat` & `QDelta` (`Proofs/BigRatMath.lean`)

Zero-FrameCalc, `<= std3` mathematical library supporting all `14` `br_*`/`qd_*` WP proofs:
1. Exact divisibility bridge (`Int.ediv = Int.tdiv` when `(g : Int) ∣ a` and `0 < g`)
2. `BigRat.mkNorm` reduction identities & fast-path equalities (`zero`, `den = 1`, `gcd = 1`)
3. Exact homomorphisms `BigRat.toRat` into Lean core `Rat` (`ofInt`, `mkNorm`, `neg`, `add`,
   `sub`, `mul`, `div`, `floor`, `<`, `≤`, `cmp64`)
4. `QDelta` lexicographic strict linear order & simplex floor / arithmetic properties
5. Limb-size bounds (`biLimbs`, `BigRat.size`, `QDelta.size`) for intermediate capacity accounting.
-/

set_option autoImplicit false

namespace LeanQbe.T.Std.BigNum.Proofs

open LeanQbe.T
open LeanQbe.T.Std.BigNum

private theorem d_true {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h
private theorem int_neg_lt_zero_of_not_lt_ne {d : Int} (h : ¬ d < 0) (hd : d ≠ 0) : -d < 0 := by
  rcases Int.lt_or_eq_of_le (Int.not_lt.mp h) with hpos | h0
  · exact Int.neg_lt_neg hpos
  · exact absurd h0.symm hd
private theorem le_two_max {a b c d : Nat} (h1 : a ≤ c) (h2 : b ≤ d) : a + b ≤ 2 * max c d := by
  rw [Nat.two_mul]
  exact Nat.add_le_add (Nat.le_trans h1 (Nat.le_max_left c d))
    (Nat.le_trans h2 (Nat.le_max_right c d))

public section

/-! ## 1. Exact Divisibility Bridge (`ediv = tdiv`) -/

theorem int_ediv_eq_tdiv_of_dvd {a : Int} {g : Nat} (hg : 0 < g) (hd : (g : Int) ∣ a) :
    a.ediv (g : Int) = a.tdiv (g : Int) := by
  rcases hd with ⟨k, rfl⟩
  have hne : (g : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hg)
  change ((g : Int) * k) / (g : Int) = ((g : Int) * k).tdiv (g : Int)
  rw [Int.mul_ediv_cancel_left k hne, Int.mul_tdiv_cancel_left k hne]

theorem nat_gcd_dvd_int_left (a : Int) (b : Nat) :
    ((Nat.gcd a.natAbs b : Nat) : Int) ∣ a := by
  rcases Nat.gcd_dvd_left a.natAbs b with ⟨k, hk⟩
  have hmul : (a.natAbs : Int) = ((Nat.gcd a.natAbs b : Nat) : Int) * (k : Int) := by
    have := congrArg (fun n : Nat => (n : Int)) hk
    simpa [Int.natCast_mul] using this
  by_cases ha : a < 0
  · refine ⟨-(k : Int), ?_⟩
    rw [Int.mul_neg, ← hmul, Int.ofNat_natAbs_of_nonpos (Int.le_of_lt ha), Int.neg_neg]
  · refine ⟨(k : Int), ?_⟩
    rw [← hmul, Int.natAbs_of_nonneg (Int.not_lt.mp ha)]

theorem int_ediv_natCast_eq (a b : Nat) :
    (a : Int).ediv (b : Int) = ((a / b : Nat) : Int) := rfl
theorem nat_gcd_pos_of_pos_right (a : Int) {b : Nat} (hb : 0 < b) :
    0 < Nat.gcd a.natAbs b :=
  Nat.gcd_pos_of_pos_right a.natAbs hb
theorem nat_gcd_le_right (a : Int) {b : Nat} (hb : 0 < b) :
    Nat.gcd a.natAbs b ≤ b :=
  Nat.le_of_dvd hb (Nat.gcd_dvd_right a.natAbs b)
theorem nat_gcd_le_left {a : Int} (ha : a ≠ 0) (b : Nat) :
    Nat.gcd a.natAbs b ≤ a.natAbs :=
  Nat.le_of_dvd (Int.natAbs_pos.mpr ha) (Nat.gcd_dvd_left a.natAbs b)

/-! ## 2. `BigInt.Denotes` Constants & `BigRat.mkNorm` Fast-Path Equalities -/

theorem BigInt.Denotes.zero (st : PoolState) : BigInt.Denotes st 1#64 0 :=
  Or.inl ⟨isInlineInt_zero, encodeInline_zero.symm⟩
theorem BigInt.Denotes.one (st : PoolState) : BigInt.Denotes st 3#64 1 :=
  Or.inl ⟨isInlineInt_one, encodeInline_one.symm⟩
theorem BigRat.mkNorm_zero {d : Int} (hd : d ≠ 0) :
    BigRat.mkNorm 0 d hd = BigRat.zero := by
  have h0 : (if d < 0 then -(0 : Int) else 0) = 0 := ite_self (0 : Int)
  apply BigRat.ext <;> (unfold BigRat.mkNorm BigRat.zero; dsimp only; rw [h0])
  · simp [Int.zero_tdiv]
  · simp [Nat.gcd_zero_left, Nat.div_self (Int.natAbs_pos.mpr hd)]

theorem BigRat.mkNorm_den_one (n : Int) :
    BigRat.mkNorm n 1 Int.one_ne_zero = BigRat.ofInt n := by
  have h1 : ¬ ((1 : Int) < 0) := d_true rfl
  apply BigRat.ext <;> (unfold BigRat.mkNorm BigRat.ofInt; dsimp only)
  · simp [h1, Nat.gcd_one_right, Int.tdiv_one]
  · simp [h1, Nat.gcd_one_right]

theorem BigRat.mkNorm_pos_gcd_one {n d : Int} (hd : 0 < d) (hg : Nat.gcd n.natAbs d.natAbs = 1) :
    BigRat.mkNorm n d (Int.ne_of_gt hd) = ⟨n, d.natAbs, Int.natAbs_pos.mpr (Int.ne_of_gt hd),
      hg⟩ := by
  have hnd : ¬ (d < 0) := Int.not_lt.mpr (Int.le_of_lt hd)
  apply BigRat.ext <;> (unfold BigRat.mkNorm; dsimp only)
  · simp [hnd, hg, Int.tdiv_one]
  · simp [hnd, hg]

theorem BigRat.mkNorm_pos_div {n d : Int} (hd : 0 < d) :
    let g := Nat.gcd n.natAbs d.natAbs
    (BigRat.mkNorm n d (Int.ne_of_gt hd)).num = n.ediv (g : Int) ∧
    ((BigRat.mkNorm n d (Int.ne_of_gt hd)).den : Int) = d.ediv (g : Int) := by
  dsimp only
  have hnd : ¬ (d < 0) := Int.not_lt.mpr (Int.le_of_lt hd)
  have hgPos : 0 < Nat.gcd n.natAbs d.natAbs :=
    Nat.gcd_pos_of_pos_right n.natAbs (Int.natAbs_pos.mpr (Int.ne_of_gt hd))
  constructor <;> (unfold BigRat.mkNorm; dsimp only; simp only [hnd, ↓reduceIte])
  · exact (int_ediv_eq_tdiv_of_dvd hgPos (nat_gcd_dvd_int_left n d.natAbs)).symm
  · have hdEq : d = (d.natAbs : Int) := (Int.natAbs_of_nonneg (Int.le_of_lt hd)).symm
    conv => rhs; rw [hdEq]
    exact (int_ediv_natCast_eq d.natAbs (Nat.gcd n.natAbs d.natAbs)).symm

theorem BigRat.mkNorm_neg_eq {n d : Int} (hd : d ≠ 0) :
    BigRat.mkNorm (-n) (-d) (Int.neg_ne_zero.mpr hd) = BigRat.mkNorm n d hd := by
  apply BigRat.ext <;> (unfold BigRat.mkNorm; dsimp only; by_cases hlt : d < 0)
  · simp only [hlt, Int.not_lt.mpr (Int.le_of_lt (Int.neg_pos_of_neg hlt)), ↓reduceIte,
      Int.natAbs_neg]
  · simp only [hlt, int_neg_lt_zero_of_not_lt_ne hlt hd, ↓reduceIte, Int.neg_neg, Int.natAbs_neg]
  · simp only [hlt, Int.not_lt.mpr (Int.le_of_lt (Int.neg_pos_of_neg hlt)), ↓reduceIte,
      Int.natAbs_neg]
  · simp only [hlt, int_neg_lt_zero_of_not_lt_ne hlt hd, ↓reduceIte, Int.neg_neg, Int.natAbs_neg]

theorem BigRat.add_of_den_one {a b : BigRat} (ha : a.den = 1) (hb : b.den = 1) :
    a.add b = BigRat.ofInt (a.num + b.num) := by
  unfold BigRat.add; simp only [ha, hb, Nat.mul_one, Int.ofNat_one, Int.mul_one]
  exact BigRat.mkNorm_den_one (a.num + b.num)
theorem BigRat.sub_of_den_one {a b : BigRat} (ha : a.den = 1) (hb : b.den = 1) :
    a.sub b = BigRat.ofInt (a.num - b.num) := by
  unfold BigRat.sub; simp only [ha, hb, Nat.mul_one, Int.ofNat_one, Int.mul_one]
  exact BigRat.mkNorm_den_one (a.num - b.num)
theorem BigRat.mul_zero_left {a b : BigRat} (ha : a.num = 0) : a.mul b = BigRat.zero := by
  unfold BigRat.mul; simp only [ha, Int.zero_mul]; exact BigRat.mkNorm_zero _
theorem BigRat.mul_zero_right {a b : BigRat} (hb : b.num = 0) : a.mul b = BigRat.zero := by
  unfold BigRat.mul; simp only [hb, Int.mul_zero]; exact BigRat.mkNorm_zero _
theorem BigRat.mul_of_den_one {a b : BigRat} (ha : a.den = 1) (hb : b.den = 1) :
    a.mul b = BigRat.ofInt (a.num * b.num) := by
  unfold BigRat.mul; simp only [ha, hb, Nat.mul_one, Int.ofNat_one]
  exact BigRat.mkNorm_den_one (a.num * b.num)
theorem BigRat.div_zero_left {a b : BigRat} (ha : a.num = 0) (hb : b.num ≠ 0) :
    a.div b hb = BigRat.zero := by
  unfold BigRat.div; simp only [ha, Int.zero_mul]; exact BigRat.mkNorm_zero _
theorem BigRat.cmp64_of_den_eq {a b : BigRat} (hd : a.den = b.den) :
    a.cmp64 b = cmpInt64 a.num b.num := by
  unfold BigRat.cmp64 cmpInt64; rw [hd]
  have hdPos : (0 : Int) < (b.den : Int) := Int.natCast_pos.mpr b.den_pos
  simp only [Int.mul_lt_mul_right hdPos]

theorem BigRat.floor_of_den_one {a : BigRat} (ha : a.den = 1) : a.floor = a.num := by
  unfold BigRat.floor; rw [ha, Int.ofNat_one]; exact Int.ediv_one a.num

/-! ## 3. Exact Homomorphisms `BigRat.toRat` into Lean Core `Rat` -/

theorem BigRat.toRat_zero : BigRat.zero.toRat = (0 : Rat) := rfl
theorem BigRat.toRat_one : BigRat.one.toRat = (1 : Rat) := rfl
theorem BigRat.toRat_ofInt (z : Int) : (BigRat.ofInt z).toRat = (z : Rat) := rfl
theorem BigRat.toRat_neg (q : BigRat) : q.neg.toRat = -q.toRat := by cases q; apply Rat.ext <;> rfl
private theorem mkNorm_toRat_pos (n : Int) {d : Nat} (hd : 0 < d) :
    (BigRat.mkNorm n (d : Int) (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hd))).toRat = mkRat n d := by
  let g := Nat.gcd n.natAbs d
  have hgPos : 0 < g := Nat.gcd_pos_of_pos_right n.natAbs hd
  have hgNe : g ≠ 0 := Nat.ne_of_gt hgPos
  have hnd : ¬ ((d : Int) < 0) := Int.not_lt.mpr (Int.natCast_nonneg d)
  have hnumDiv : n.ediv (g : Int) = n.tdiv (g : Int) :=
    int_ediv_eq_tdiv_of_dvd hgPos (nat_gcd_dvd_int_left n d)
  have hnumMul : n.tdiv (g : Int) * (g : Int) = n := by
    rw [← hnumDiv]
    exact Int.ediv_mul_cancel (nat_gcd_dvd_int_left n d)
  have hdenMul : (d / g) * g = d := Nat.div_mul_cancel (Nat.gcd_dvd_right n.natAbs d)
  have hmk : mkRat n d = mkRat (n.tdiv (g : Int)) (d / g) := by
    conv => lhs; rw [← hnumMul, ← hdenMul]
    exact Rat.mkRat_mul_right hgNe
  rw [hmk]
  have hdnz : d / g ≠ 0 := Nat.ne_of_gt (div_gcd_pos n.natAbs d hd)
  have hcop : (n.tdiv (g : Int)).natAbs.Coprime (d / g) := by
    rw [int_tdiv_natAbs]
    exact gcd_div_gcd_eq_one n.natAbs d hd
  rw [← Rat.normalize_eq_mkRat hdnz, Rat.normalize_eq_mk' _ _ hdnz hcop]
  unfold BigRat.mkNorm BigRat.toRat
  apply Rat.ext <;> simp [hnd, g]

theorem BigRat.toRat_mkNorm (n d : Int) (hd : d ≠ 0) :
    (BigRat.mkNorm n d hd).toRat = Rat.divInt n d := by
  cases d with
  | ofNat k =>
    cases k with
    | zero => exact absurd rfl hd
    | succ m =>
      have hpos : 0 < m + 1 := Nat.succ_pos m
      have h1 := mkNorm_toRat_pos n hpos
      have h2 : Rat.divInt n (Int.ofNat (m + 1)) = mkRat n (m + 1) := Rat.divInt_ofNat n (m + 1)
      rw [h2]; exact h1
  | negSucc m =>
    have hpos : 0 < m + 1 := Nat.succ_pos m
    have hneg : -(Int.negSucc m) = ((m + 1 : Nat) : Int) := rfl
    have heq : BigRat.mkNorm n (Int.negSucc m) hd =
        BigRat.mkNorm (-n) ((m + 1 : Nat) : Int) (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hpos)) := by
      have h1 := BigRat.mkNorm_neg_eq (n := n) (d := Int.negSucc m) hd
      simpa [hneg] using h1.symm
    rw [heq, mkNorm_toRat_pos (-n) hpos]
    have h3 : Rat.divInt n (Int.negSucc m) = mkRat (-n) (m + 1) := rfl
    exact h3.symm

theorem BigRat.toRat_add (a b : BigRat) : (a.add b).toRat = a.toRat + b.toRat := by
  unfold BigRat.add; rw [BigRat.toRat_mkNorm, Rat.add_def, Rat.normalize_eq_mkRat]
  exact Rat.divInt_ofNat _ _
theorem BigRat.toRat_sub (a b : BigRat) : (a.sub b).toRat = a.toRat - b.toRat := by
  unfold BigRat.sub
  rw [BigRat.toRat_mkNorm, Rat.sub_eq_add_neg, Rat.add_def, Rat.normalize_eq_mkRat,
    Rat.divInt_ofNat]
  congr 1;
  change a.num * (b.den : Int) - b.num * (a.den : Int) = a.num * (b.den : Int) + (-b.num) *
    (a.den : Int)
  rw [Int.neg_mul, ← Int.sub_eq_add_neg]

theorem BigRat.toRat_mul (a b : BigRat) : (a.mul b).toRat = a.toRat * b.toRat := by
  unfold BigRat.mul; rw [BigRat.toRat_mkNorm, Rat.mul_def, Rat.normalize_eq_mkRat]
  exact Rat.divInt_ofNat (a.num * b.num) (a.den * b.den)
theorem BigRat.toRat_div (a b : BigRat) (hb : b.num ≠ 0) :
  (a.div b hb).toRat = a.toRat / b.toRat := by
  unfold BigRat.div; rw [BigRat.toRat_mkNorm, Rat.div_def]
  have ha : a.toRat = Rat.divInt a.num (a.den : Int) := by
    rw [Rat.divInt_ofNat, ← Rat.normalize_eq_mkRat (Nat.ne_of_gt a.den_pos)]
    exact (Rat.normalize_eq_mk' a.num a.den (Nat.ne_of_gt a.den_pos) a.reduced).symm
  rw [ha, Rat.inv_def b.toRat, Rat.divInt_mul_divInt]; rfl

theorem BigRat.toRat_floor (a : BigRat) : a.floor = a.toRat.floor := by
  unfold BigRat.floor Rat.floor BigRat.toRat; dsimp only; by_cases h1 : a.den = 1
  · simp only [h1, ↓reduceIte, Int.ofNat_one]; exact Int.ediv_one a.num
  · simp only [h1, ↓reduceIte]; rfl
theorem BigRat.toRat_lt_iff (a b : BigRat) : a < b ↔ a.toRat < b.toRat := by
  change a.num * (b.den : Int) < b.num * (a.den : Int) ↔ a.toRat < b.toRat; rw [Rat.lt_iff]; rfl
theorem BigRat.toRat_le_iff (a b : BigRat) : a ≤ b ↔ a.toRat ≤ b.toRat := by
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int) ↔ a.toRat ≤ b.toRat; rw [Rat.le_iff]; rfl
theorem BigRat.eq_of_cross_eq {a b : BigRat}
    (h : a.num * (b.den : Int) = b.num * (a.den : Int)) : a = b := by
  have heq := Rat.le_antisymm ((BigRat.toRat_le_iff a b).mp (Int.le_of_eq h))
    ((BigRat.toRat_le_iff b a).mp (Int.le_of_eq h.symm))
  simpa [BigRat.ofRat_toRat] using congrArg BigRat.ofRat heq

theorem BigRat.cmp64_eq_neg_one_iff (a b : BigRat) : a.cmp64 b = -1#64 ↔ a < b := by
  unfold BigRat.cmp64 cmpInt64
  change (if a < b then -1#64 else if b < a then 1#64 else 0#64) = -1#64 ↔ a < b
  by_cases h : a < b
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]; by_cases h2 : b < a <;> simp only [h2, ↓reduceIte] <;>
      exact ⟨fun h1 => absurd h1 (d_true rfl), False.elim⟩

theorem BigRat.cmp64_eq_zero_iff (a b : BigRat) : a.cmp64 b = 0#64 ↔ a = b := by
  unfold BigRat.cmp64 cmpInt64; refine ⟨fun h => ?_, fun h => h ▸ by simp⟩
  by_cases h1 : a.num * (b.den : Int) < b.num * (a.den : Int)
  · simp only [h1, ↓reduceIte] at h; exact absurd h (d_true rfl)
  · by_cases h2 : b.num * (a.den : Int) < a.num * (b.den : Int)
    · simp only [h1, h2, ↓reduceIte] at h; exact absurd h (d_true rfl)
    · exact BigRat.eq_of_cross_eq (Int.le_antisymm (Int.not_lt.mp h2) (Int.not_lt.mp h1))

theorem BigRat.cmp64_eq_one_iff (a b : BigRat) : a.cmp64 b = 1#64 ↔ b < a := by
  unfold BigRat.cmp64 cmpInt64
  change (if a < b then -1#64 else if b < a then 1#64 else 0#64) = 1#64 ↔ b < a
  by_cases h1 : a < b
  · simp only [h1, ↓reduceIte]
    exact ⟨fun he => absurd he (d_true rfl), fun hb => absurd hb (Int.not_lt.mpr (Int.le_of_lt h1))⟩
  · simp only [h1, ↓reduceIte]; by_cases h2 : b < a <;> simp only [h2, ↓reduceIte]
    exact ⟨fun he => absurd he (d_true rfl), False.elim⟩

theorem BigRat.lt_irrefl (a : BigRat) : ¬ a < a := Int.lt_irrefl (a.num * (a.den : Int))
theorem BigRat.lt_trans {a b c : BigRat} (h1 : a < b) (h2 : b < c) : a < c := by
  have m1 := (Int.mul_lt_mul_right (Int.natCast_pos.mpr c.den_pos)).mpr h1
  have m2 := (Int.mul_lt_mul_right (Int.natCast_pos.mpr a.den_pos)).mpr h2
  have sw : ∀ x y z : Int, x * y * z = x * z * y := fun x y z => by
    rw [Int.mul_assoc, Int.mul_comm y z, ← Int.mul_assoc]
  exact (Int.mul_lt_mul_right (Int.natCast_pos.mpr b.den_pos)).mp
    (by rw [sw a.num c.den b.den,
      sw c.num a.den b.den]; exact Int.lt_trans m1 (sw b.num a.den c.den ▸ m2))

theorem BigRat.lt_trichotomy (a b : BigRat) : a < b ∨ a = b ∨ b < a := by
  by_cases h1 : a.num * (b.den : Int) < b.num * (a.den : Int)
  · exact Or.inl h1
  · by_cases h2 : b.num * (a.den : Int) < a.num * (b.den : Int)
    · exact Or.inr (Or.inr h2)
    · exact Or.inr (Or.inl (BigRat.eq_of_cross_eq (Int.le_antisymm (Int.not_lt.mp h2)
        (Int.not_lt.mp h1))))

/-! ## 4. `QDelta` Lexicographic Order & Simplex Invariants -/

theorem QDelta.lt_irrefl (x : QDelta) : ¬ x < x :=
  fun h => h.elim (BigRat.lt_irrefl x.rat) (fun ⟨_, hi⟩ => BigRat.lt_irrefl x.inf hi)
theorem QDelta.lt_trans {x y z : QDelta} (hxy : x < y) (hyz : y < z) : x < z := by
  rcases hxy with h1 | ⟨he1, h1⟩ <;> rcases hyz with h2 | ⟨he2, h2⟩
  · exact Or.inl (BigRat.lt_trans h1 h2)
  · exact Or.inl (he2 ▸ h1)
  · exact Or.inl (he1.symm ▸ h2)
  · exact Or.inr ⟨he1.trans he2, BigRat.lt_trans h1 h2⟩

theorem QDelta.lt_trichotomy (x y : QDelta) : x < y ∨ x = y ∨ y < x := by
  rcases BigRat.lt_trichotomy x.rat y.rat with h1 | he1 | h1
  · exact Or.inl (Or.inl h1)
  · rcases BigRat.lt_trichotomy x.inf y.inf with h2 | he2 | h2
    · exact Or.inl (Or.inr ⟨he1, h2⟩)
    · right; left; cases x; cases y; simp only [QDelta.mk.injEq]; exact ⟨he1, he2⟩
    · exact Or.inr (Or.inr (Or.inr ⟨he1.symm, h2⟩))
  · exact Or.inr (Or.inr (Or.inl h1))

theorem QDelta.cmp64_eq_neg_one_iff (x y : QDelta) : x.cmp64 y = -1#64 ↔ x < y := by
  unfold QDelta.cmp64; by_cases h0 : x.rat.cmp64 y.rat = 0#64
  · have heq := (BigRat.cmp64_eq_zero_iff x.rat y.rat).mp h0
    simp only [h0, ne_eq, not_true_eq_false, ↓reduceIte, BigRat.cmp64_eq_neg_one_iff]
    exact ⟨fun h => Or.inr ⟨heq, h⟩, fun h => h.elim (fun h1 =>
      absurd (heq ▸ h1) (BigRat.lt_irrefl _)) (·.2)⟩
  · simp only [ne_eq, h0, not_false_eq_true, ↓reduceIte, BigRat.cmp64_eq_neg_one_iff]
    exact ⟨Or.inl, fun h => h.elim id (fun ⟨heq, _⟩ =>
      absurd ((BigRat.cmp64_eq_zero_iff _ _).mpr heq) h0)⟩

theorem QDelta.cmp64_eq_zero_iff (x y : QDelta) : x.cmp64 y = 0#64 ↔ x = y := by
  unfold QDelta.cmp64; by_cases h0 : x.rat.cmp64 y.rat = 0#64
  · have heq := (BigRat.cmp64_eq_zero_iff x.rat y.rat).mp h0
    simp only [h0, ne_eq, not_true_eq_false, ↓reduceIte, BigRat.cmp64_eq_zero_iff]
    exact ⟨fun hi => by cases x; cases y; simp only [QDelta.mk.injEq]; exact ⟨heq, hi⟩, (· ▸ rfl)⟩
  · simp only [ne_eq, h0, not_false_eq_true, ↓reduceIte]
    exact ⟨False.elim, fun hxy =>
      absurd ((BigRat.cmp64_eq_zero_iff _ _).mpr (congrArg QDelta.rat hxy)) h0⟩

theorem QDelta.cmp64_eq_one_iff (x y : QDelta) : x.cmp64 y = 1#64 ↔ y < x := by
  unfold QDelta.cmp64; by_cases h0 : x.rat.cmp64 y.rat = 0#64
  · have heq := (BigRat.cmp64_eq_zero_iff x.rat y.rat).mp h0
    simp only [h0, ne_eq, not_true_eq_false, ↓reduceIte, BigRat.cmp64_eq_one_iff]
    exact ⟨fun h => Or.inr ⟨heq.symm, h⟩, fun h => h.elim (fun h1 =>
      absurd (heq ▸ h1) (BigRat.lt_irrefl _)) (·.2)⟩
  · simp only [ne_eq, h0, not_false_eq_true, ↓reduceIte, BigRat.cmp64_eq_one_iff]
    exact ⟨Or.inl, fun h => h.elim id (fun ⟨heq, _⟩ =>
      absurd ((BigRat.cmp64_eq_zero_iff _ _).mpr heq.symm) h0)⟩

/-! ## 5. Limb-Size Bounds for `BigRat` & `QDelta` Intermediates -/

theorem biLimbs_num_le_size (q : BigRat) : biLimbs q.num ≤ q.size := Nat.le_max_left _ _
theorem biLimbs_den_le_size (q : BigRat) : biLimbs (q.den : Int) ≤ q.size := Nat.le_max_right _ _
theorem BigRat.size_le_qd_rat (x : QDelta) : x.rat.size ≤ x.size := Nat.le_max_left _ _
theorem BigRat.size_le_qd_inf (x : QDelta) : x.inf.size ≤ x.size := Nat.le_max_right _ _
theorem biLimbs_cross_mul_le (qa qb : BigRat) :
    biLimbs (qa.num * (qb.den : Int)) ≤ 2 * max qa.size qb.size :=
  Nat.le_trans (biLimbs_mul_le qa.num (qb.den : Int))
    (le_two_max (biLimbs_num_le_size qa) (biLimbs_den_le_size qb))
theorem biLimbs_den_mul_le (qa qb : BigRat) :
    biLimbs ((qa.den : Int) * (qb.den : Int)) ≤ 2 * max qa.size qb.size :=
  Nat.le_trans (biLimbs_mul_le (qa.den : Int) (qb.den : Int))
    (le_two_max (biLimbs_den_le_size qa) (biLimbs_den_le_size qb))
theorem biLimbs_num_mul_le (qa qb : BigRat) :
    biLimbs (qa.num * qb.num) ≤ 2 * max qa.size qb.size :=
  Nat.le_trans (biLimbs_mul_le qa.num qb.num)
    (le_two_max (biLimbs_num_le_size qa) (biLimbs_num_le_size qb))
theorem biLimbs_den_num_mul_le (qa qb : BigRat) :
    biLimbs ((qa.den : Int) * qb.num) ≤ 2 * max qa.size qb.size :=
  Nat.le_trans (biLimbs_mul_le (qa.den : Int) qb.num)
    (le_two_max (biLimbs_den_le_size qa) (biLimbs_num_le_size qb))
theorem biLimbs_cross_add_le (qa qb : BigRat) :
    biLimbs (qa.num * (qb.den : Int) + qb.num * (qa.den : Int)) ≤ 2 * max qa.size qb.size + 1 :=
  Nat.le_trans (biLimbs_add_le _ _) (Nat.succ_le_succ (Nat.max_le.mpr
    ⟨biLimbs_cross_mul_le qa qb, Nat.max_comm qb.size qa.size ▸ biLimbs_cross_mul_le qb qa⟩))
theorem biLimbs_cross_sub_le (qa qb : BigRat) :
    biLimbs (qa.num * (qb.den : Int) - qb.num * (qa.den : Int)) ≤ 2 * max qa.size qb.size + 1 :=
  Nat.le_trans (biLimbs_sub_le _ _) (Nat.succ_le_succ (Nat.max_le.mpr
    ⟨biLimbs_cross_mul_le qa qb, Nat.max_comm qb.size qa.size ▸ biLimbs_cross_mul_le qb qa⟩))

end

end LeanQbe.T.Std.BigNum.Proofs
