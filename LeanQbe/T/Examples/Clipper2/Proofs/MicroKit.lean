/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Clipper2.Ref.Core
public import LeanQbe.T.Examples.Clipper2.Ref.CoreArith

/-!
  Shared zero-`omega`, zero-`grind` arithmetic, `Int64`/`UInt64`, and `Rat` micro-kit
  for Clipper2 proof modules. Imported privately (`import ...Proofs.MicroKit`) by proof files.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Clipper2.Proofs

open LeanQbe.T.Examples.Clipper2.Ref

public section

/-! ## 1. `Bool`, `Nat`, and `Int` Zero-Bloat Combinators -/

theorem d_true {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h
theorem d_false {p : Prop} [Decidable p] (h : decide p = false) : ¬p := of_decide_eq_false h

theorem n_lt_of_sub_succ {a b k : Nat} (h : b - a = k + 1) : a < b :=
  Nat.sub_pos_iff_lt.mp (h ▸ Nat.succ_pos k)

theorem n_eq_of_le_sub_zero {a b : Nat} (hle : a ≤ b) (h : b - a = 0) : a = b :=
  Nat.le_antisymm hle (Nat.sub_eq_zero_iff_le.mp h)

theorem n_sub_succ_eq {a b k : Nat} (h : b - a = k + 1) : b - (a + 1) = k := by
  rw [Nat.sub_add_eq, h]; rfl

theorem n_sub_succ_add1 {m r : Nat} (h : r + 1 ≤ m) : m - r = m - (r + 1) + 1 := by
  rw [Nat.sub_add_eq]
  exact (Nat.sub_add_cancel (Nat.le_sub_of_add_le' (Nat.add_comm r 1 ▸ h))).symm

theorem n_add1_comm (a b : Nat) : a + (b + 1) = a + 1 + b := by
  rw [Nat.add_comm b 1, Nat.add_assoc]

theorem n_mod_add1 (first k n : Nat) :
    ((first + k) % n + 1) % n = (first + 1 + k) % n := by
  rw [Nat.add_mod ((first + k) % n) 1 n, Nat.mod_mod, ← Nat.add_mod (first + k) 1 n,
    Nat.add_assoc first k 1, n_add1_comm]

theorem i_lt_of_le_ne {a b : Int} (h1 : a ≤ b) (h2 : a ≠ b) : a < b :=
  (Int.lt_or_eq_of_le h1).elim id (fun e => absurd e h2)

theorem i_sub_neg {a b : Int} (h : a < b) : a - b < 0 := by
  rw [← Int.neg_sub b a]; exact Int.neg_neg_of_pos (Int.sub_pos.mpr h)

theorem i_sub_nonpos {a b : Int} (h : a ≤ b) : a - b ≤ 0 := by
  rw [← Int.neg_sub b a]; exact Int.neg_nonpos_of_nonneg (Int.sub_nonneg.mpr h)

theorem i_min_le_l (a b : Int) : min a b ≤ a := by
  change (if a ≤ b then a else b) ≤ a
  by_cases h : a ≤ b
  · rw [ite_eq_left h]; exact Int.le_refl _
  · rw [ite_eq_right h]; exact Int.le_of_lt (Int.not_le.mp h)

theorem i_min_le_r (a b : Int) : min a b ≤ b := by
  change (if a ≤ b then a else b) ≤ b
  by_cases h : a ≤ b
  · rw [ite_eq_left h]; exact h
  · rw [ite_eq_right h]; exact Int.le_refl _

theorem i_le_max_l (a b : Int) : a ≤ max a b := by
  change a ≤ (if a ≤ b then b else a)
  by_cases h : a ≤ b
  · rw [ite_eq_left h]; exact h
  · rw [ite_eq_right h]; exact Int.le_refl _

theorem i_le_max_r (a b : Int) : b ≤ max a b := by
  change b ≤ (if a ≤ b then b else a)
  by_cases h : a ≤ b
  · rw [ite_eq_left h]; exact Int.le_refl _
  · rw [ite_eq_right h]; exact Int.le_of_lt (Int.not_le.mp h)

theorem i_not_min_le {a b x : Int} (ha : x < a) (hb : x < b) : ¬(min a b ≤ x) := by
  change ¬((if a ≤ b then a else b) ≤ x)
  by_cases h : a ≤ b
  · rw [ite_eq_left h]; exact Int.not_le.mpr ha
  · rw [ite_eq_right h]; exact Int.not_le.mpr hb

theorem i_not_le_max {a b x : Int} (ha : a < x) (hb : b < x) : ¬(x ≤ max a b) := by
  change ¬(x ≤ (if a ≤ b then b else a))
  by_cases h : a ≤ b
  · rw [ite_eq_left h]; exact Int.not_le.mpr hb
  · rw [ite_eq_right h]; exact Int.not_le.mpr ha

theorem i_min_le_of_le {a b x : Int} (h : a ≤ x ∨ b ≤ x) : min a b ≤ x :=
  h.elim (Int.le_trans (i_min_le_l a b)) (Int.le_trans (i_min_le_r a b))

theorem i_le_max_of_le {a b x : Int} (h : x ≤ a ∨ x ≤ b) : x ≤ max a b :=
  h.elim (fun h => Int.le_trans h (i_le_max_l a b)) (fun h => Int.le_trans h (i_le_max_r a b))

theorem i_add_pos_nn {a b : Int} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  have h1 : 0 + b < a + b ∨ 0 + b = a + b :=
    (Int.lt_or_eq_of_le ha).elim (fun h => Or.inl (Int.add_lt_add_right h b))
      (fun e => Or.inr (congrArg (· + b) e))
  rw [Int.zero_add] at h1; exact h1.elim (Int.lt_trans hb) (fun e => e ▸ hb)

theorem i_neg_add_self (c : Int) : -c + c = 0 := by
  rw [Int.add_comm, ← Int.sub_eq_add_neg, Int.sub_self]

theorem i_sub_sub_cancel (a b c : Int) : (a - c) - (b - c) = a - b := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg,
    Int.add_assoc a (-c), Int.add_left_comm (-c) (-b) c, i_neg_add_self, Int.add_zero,
    ← Int.sub_eq_add_neg]

theorem i_sub_add_sub (a b c : Int) : (a - c) + (c - b) = a - b := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc, ← Int.add_assoc (-c) c (-b),
    i_neg_add_self, Int.zero_add, ← Int.sub_eq_add_neg]

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x :=
  if hx : 0 ≤ x then Int.mul_nonneg hx hx
  else
    have hnx : x ≤ 0 := Int.le_of_lt (Int.not_le.mp hx)
    Int.mul_nonneg_of_nonpos_of_nonpos hnx hnx

theorem triSign_eq_zero {z : Int} (h : triSign z = 0) : z = 0 := by
  unfold triSign at h
  by_cases hp : z > 0
  · rw [ite_eq_left hp] at h; exact absurd h (d_false rfl)
  · rw [ite_eq_right hp] at h
    by_cases hn : z < 0
    · rw [ite_eq_left hn] at h; exact absurd h (d_false rfl)
    · exact Int.le_antisymm (Int.not_lt.mp hp) (Int.not_lt.mp hn)

theorem triSign_neg (z : Int) : triSign (-z) = -triSign z := by
  unfold triSign
  by_cases hp : z > 0
  · have hnp : ¬(-z > 0) := Int.not_lt.mpr (Int.neg_nonpos_of_nonneg (Int.le_of_lt hp))
    have hnn : -z < 0 := Int.neg_neg_of_pos hp
    rw [ite_eq_left hp, ite_eq_right hnp, ite_eq_left hnn]
  · rw [ite_eq_right hp]
    by_cases hn : z < 0
    · have hnp : -z > 0 := Int.neg_pos_of_neg hn
      rw [ite_eq_left hn, ite_eq_left hnp]; rfl
    · have hz : z = 0 := Int.le_antisymm (Int.not_lt.mp hp) (Int.not_lt.mp hn)
      subst hz; rfl

theorem validCoord_bounds {v : Int} (hv : ValidCoord v) :
    -(2^61 - 1 : Int) ≤ v ∧ v ≤ (2^61 - 1 : Int) := by
  unfold ValidCoord MIN_COORD MAX_COORD at hv
  have hmin : (-((2 ^ 63 - 1 : Int) / 4) : Int) = -(2^61 - 1 : Int) := by decide
  have hmax : ((2 ^ 63 - 1 : Int) / 4 : Int) = (2^61 - 1 : Int) := by decide
  rw [hmin] at hv; rw [hmax] at hv
  exact hv

/-! ## 2. Fixed-Width `Int64` and `UInt64` Conversion Helpers -/

theorem bmod_pow64_eq {x : Int}
    (hlo : -(2^63 : Int) ≤ x) (hhi : x < (2^63 : Int)) :
    x.bmod (2^64) = x := by
  have hm1 : -(((2^64 : Nat) : Int) / 2) = -(2^63 : Int) := by decide
  have hm2 : (((2^64 : Nat) + 1 : Nat) : Int) / 2 = (2^63 : Int) := by decide
  apply Int.bmod_eq_of_le
  · rw [hm1]; exact hlo
  · change x < (((2^64 : Nat) + 1 : Nat) : Int) / 2
    rw [hm2]; exact hhi

theorem bmod_eq_of_emod_eq {a b : Int} {m : Nat} (h : a % (m : Int) = b % (m : Int)) :
    a.bmod m = b.bmod m := by
  unfold Int.bmod; rw [h]

theorem bmod_pow64_add_left (x y : Int) :
    (x.bmod (2^64) + y).bmod (2^64) = (x + y).bmod (2^64) :=
  bmod_eq_of_emod_eq (by rw [Int.add_emod, Int.bmod_emod, ← Int.add_emod])

theorem bmod_pow64_sub_left (x y : Int) :
    (x.bmod (2^64) - y).bmod (2^64) = (x - y).bmod (2^64) :=
  bmod_eq_of_emod_eq (by rw [Int.sub_emod, Int.bmod_emod, ← Int.sub_emod])

theorem int64_ofInt_toInt_exact {x : Int}
    (hlo : -(2^63 : Int) ≤ x) (hhi : x < (2^63 : Int)) :
    (Int64.ofInt x).toInt = x := by
  rw [Int64.toInt_ofInt]
  exact bmod_pow64_eq hlo hhi

theorem uint64_ofNat_toNat_exact {n : Nat} (hn : n < 2^64) :
    (UInt64.ofNat n).toNat = n := by
  rw [UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt hn

theorem int64_toUInt64_toNat (a : Int64) :
    (a.toUInt64.toNat : Int) = if a.toInt < 0 then a.toInt + 2^64 else a.toInt := by
  have hbv : a.toUInt64.toNat = a.toBitVec.toNat := rfl
  have hti : a.toInt = a.toBitVec.toInt := rfl
  rw [hbv, hti, BitVec.toInt_eq_toNat_cond]
  have hlt : a.toBitVec.toNat < 2^64 := a.toBitVec.isLt
  by_cases h2 : 2 * a.toBitVec.toNat < 2^64
  · simp only [h2, ↓reduceIte]
    have hnn : ¬((a.toBitVec.toNat : Int) < 0) :=
      Int.not_lt.mpr (Int.natCast_nonneg a.toBitVec.toNat)
    rw [ite_eq_right hnn]
  · simp only [h2, ↓reduceIte]
    have h64 : ((2^64 : Nat) : Int) = (2^64 : Int) := by decide
    rw [h64]
    have hneg : (a.toBitVec.toNat : Int) - 2^64 < 0 :=
      i_sub_neg (h64 ▸ Int.ofNat_lt.mpr hlt)
    rw [ite_eq_left hneg, Int.sub_eq_add_neg, Int.add_assoc, i_neg_add_self, Int.add_zero]

theorem uint64_toInt64_toInt (u : UInt64) :
    u.toInt64.toInt = if u.toNat < 2^63 then (u.toNat : Int) else (u.toNat : Int) - 2^64 := by
  have hti : u.toInt64.toInt = u.toBitVec.toInt := rfl
  have htn : u.toNat = u.toBitVec.toNat := rfl
  rw [hti, BitVec.toInt_eq_toNat_cond, ← htn]
  have hiff : (2 * u.toNat < 2^64) ↔ (u.toNat < 2^63) := by
    have h64 : (2^64 : Nat) = 2 * 2^63 := by decide
    rw [h64]
    exact ⟨fun h => Nat.lt_of_mul_lt_mul_left h,
      fun h => Nat.mul_lt_mul_of_pos_left h (by decide : 0 < 2)⟩
  by_cases h : u.toNat < 2^63
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · have hn2 : ¬(2 * u.toNat < 2^64) := fun h2 => h (hiff.mp h2)
    have h64 : ((2^64 : Nat) : Int) = (2^64 : Int) := by decide
    rw [ite_eq_right hn2, ite_eq_right h, h64]

theorem i64AbsU64_toNat (a : Int64) :
    (i64AbsU64 a).toNat = a.toInt.natAbs := by
  unfold i64AbsU64
  have hu := int64_toUInt64_toNat a
  by_cases hneg : a < 0
  · have hlt : a.toInt < 0 := Int64.lt_iff_toInt_lt.mp hneg
    simp only [hneg, ↓reduceIte, hlt] at hu ⊢
    rw [UInt64.toNat_sub]
    have h0 : (0 : UInt64).toNat = 0 := rfl
    have hge : a.toUInt64.toNat > 0 :=
      Nat.pos_of_ne_zero fun hz => by
        rw [hz] at hu
        have hlo : -(2^63 : Int) ≤ a.toInt := a.le_toInt
        have hpos : (0 : Int) < a.toInt + 2^64 := by
          have h1 := Int.add_le_add_right hlo (2^64 : Int)
          have h2 : (0 : Int) < -(2^63 : Int) + 2^64 := by decide
          exact Int.lt_of_lt_of_le h2 h1
        exact Int.ne_of_lt hpos hu
    have hsub : (UInt64.size - a.toUInt64.toNat + 0) % UInt64.size =
        2^64 - a.toUInt64.toNat := by
      have hsz : UInt64.size = 2^64 := rfl
      rw [Nat.add_zero, hsz]
      exact Nat.mod_eq_of_lt (Nat.sub_lt (by decide) hge)
    rw [h0, hsub]
    apply Int.ofNat_inj.mp
    have h64 : ((2^64 : Nat) : Int) = (2^64 : Int) := by decide
    rw [Int.ofNat_sub (Nat.le_of_lt a.toUInt64.toNat_lt), h64, hu,
      Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hlt)]
    rw [Int.sub_eq_add_neg, Int.neg_add, Int.add_comm (2^64 : Int), Int.add_assoc,
      Int.add_left_neg, Int.add_zero]
  · have hnn : ¬(a.toInt < 0) := fun h => hneg (Int64.lt_iff_toInt_lt.mpr h)
    simp only [hneg, ↓reduceIte, hnn] at hu ⊢
    apply Int.ofNat_inj.mp
    rw [hu, Int.natAbs_of_nonneg (Int.not_lt.mp hnn)]

/-! ## 3. `Rat` and `ratAbs` Order & Algebraic Helpers -/

theorem rat_ne_zero_of_pos {x : Rat} (hx : 0 < x) : x ≠ 0 :=
  fun h => Rat.lt_irrefl (h ▸ hx)

theorem rat_lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  if h : a < c then h else absurd h2 (Rat.not_lt.mpr (Rat.le_trans (Rat.not_lt.mp h) h1))

theorem rat_lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  if h : a < c then h else absurd h1 (Rat.not_lt.mpr (Rat.le_trans h2 (Rat.not_lt.mp h)))

theorem rat_lt_trans {a b c : Rat} (h1 : a < b) (h2 : b < c) : a < c :=
  rat_lt_of_lt_of_le h1 (Rat.le_of_lt h2)

theorem rat_add_le_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  have h1' := (Rat.add_le_add_right (c := c)).mpr h1
  have h2' : b + c ≤ b + d := by
    rw [Rat.add_comm b c, Rat.add_comm b d]; exact (Rat.add_le_add_right (c := b)).mpr h2
  exact Rat.le_trans h1' h2'

private theorem rat_zero_sub (x : Rat) : (0 : Rat) - x = -x := by
  rw [Rat.sub_eq_add_neg, Rat.zero_add]

private theorem rat_mul_sub (c b a : Rat) : c * (b - a) = c * b - c * a := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]

private theorem rat_sub_mul (b a c : Rat) : (b - a) * c = b * c - a * c := by
  rw [Rat.mul_comm, rat_mul_sub, Rat.mul_comm c b, Rat.mul_comm c a]

private theorem rat_mul_inv {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
  have hab : a * b ≠ 0 := fun h => by
    have h1 := congrArg (· * b⁻¹) h
    simp only [Rat.zero_mul, Rat.mul_assoc, Rat.mul_inv_cancel b hb, Rat.mul_one] at h1
    exact ha h1
  have hprod : (a * b) * (a⁻¹ * b⁻¹) = 1 := by
    rw [Rat.mul_comm a b, Rat.mul_assoc b a, ← Rat.mul_assoc a a⁻¹,
      Rat.mul_inv_cancel a ha, Rat.one_mul, Rat.mul_inv_cancel b hb]
  calc (a * b)⁻¹ = (a * b)⁻¹ * 1 := (Rat.mul_one _).symm
    _ = (a * b)⁻¹ * ((a * b) * (a⁻¹ * b⁻¹)) := by rw [hprod]
    _ = ((a * b)⁻¹ * (a * b)) * (a⁻¹ * b⁻¹) := (Rat.mul_assoc _ _ _).symm
    _ = a⁻¹ * b⁻¹ := by rw [Rat.inv_mul_cancel _ hab, Rat.one_mul]

private theorem rat_inv_neg (x : Rat) : (-x)⁻¹ = -x⁻¹ := by
  by_cases hz : x = 0
  · subst hz; simp [Rat.inv_zero]
  · have hnx : -x ≠ 0 := fun h => hz (by rw [← Rat.neg_neg x, h]; rfl)
    have hprod : (-x) * (-x⁻¹) = 1 := by
      rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, Rat.mul_inv_cancel x hz]
    calc (-x)⁻¹ = (-x)⁻¹ * 1 := (Rat.mul_one _).symm
      _ = (-x)⁻¹ * ((-x) * (-x⁻¹)) := by rw [hprod]
      _ = ((-x)⁻¹ * (-x)) * (-x⁻¹) := (Rat.mul_assoc _ _ _).symm
      _ = -x⁻¹ := by rw [Rat.inv_mul_cancel _ hnx, Rat.one_mul]

private theorem rat_neg_pos_of_neg {x : Rat} (h : x < 0) : 0 < -x := by
  have hs := (Rat.lt_iff_sub_pos x 0).mp h
  rwa [rat_zero_sub] at hs

private theorem rat_neg_of_pos {x : Rat} (h : 0 < x) : -x < 0 := by
  rw [Rat.lt_iff_sub_pos, rat_zero_sub, Rat.neg_neg]; exact h

private theorem rat_neg_le_neg {a b : Rat} (h : a ≤ b) : -b ≤ -a := by
  rw [Rat.le_iff_sub_nonneg, Rat.sub_eq_add_neg, Rat.neg_neg, Rat.add_comm,
    ← Rat.sub_eq_add_neg]
  exact (Rat.le_iff_sub_nonneg a b).mp h

theorem ratAbs_nonneg (x : Rat) : 0 ≤ ratAbs x := by
  unfold ratAbs
  by_cases h : x < 0
  · simp only [h, ↓reduceIte]; exact Rat.le_of_lt (rat_neg_pos_of_neg h)
  · simp only [h, ↓reduceIte]; exact Rat.not_lt.mp h

theorem ratAbs_of_nonneg {x : Rat} (hx : 0 ≤ x) : ratAbs x = x := by
  unfold ratAbs; simp [Rat.not_lt.mpr hx]

theorem ratAbs_of_neg {x : Rat} (hx : x < 0) : ratAbs x = -x := by
  unfold ratAbs; simp [hx]

theorem ratAbs_neg (x : Rat) : ratAbs (-x) = ratAbs x := by
  by_cases h : x < 0
  · rw [ratAbs_of_neg h, ratAbs_of_nonneg (Rat.le_of_lt (rat_neg_pos_of_neg h))]
  · by_cases hz : x = 0
    · subst hz; simp [ratAbs]
    · have hp : 0 < x :=
        if hlt : 0 < x then hlt
        else absurd (Rat.le_antisymm (Rat.not_lt.mp hlt) (Rat.not_lt.mp h)) hz
      rw [ratAbs_of_neg (rat_neg_of_pos hp), ratAbs_of_nonneg (Rat.not_lt.mp h), Rat.neg_neg]

theorem ratAbs_le_iff {x b : Rat} : ratAbs x ≤ b ↔ -b ≤ x ∧ x ≤ b := by
  by_cases h : x < 0
  · rw [ratAbs_of_neg h]
    constructor
    · intro hle
      have h1 : -b ≤ -(-x) := rat_neg_le_neg hle
      rw [Rat.neg_neg] at h1
      exact ⟨h1, Rat.le_trans (Rat.le_of_lt h)
        (Rat.le_trans (Rat.le_of_lt (rat_neg_pos_of_neg h)) hle)⟩
    · intro ⟨h1, _⟩
      have h2 := rat_neg_le_neg h1
      rwa [Rat.neg_neg] at h2
  · have hx := Rat.not_lt.mp h
    rw [ratAbs_of_nonneg hx]
    constructor
    · intro hle
      have hb0 : 0 ≤ b := Rat.le_trans hx hle
      have hnb : -b ≤ 0 := by
        have h1 := rat_neg_le_neg hb0; simpa using h1
      exact ⟨Rat.le_trans hnb hx, hle⟩
    · exact (·.2)

theorem ratAbs_add_le (x y : Rat) : ratAbs (x + y) ≤ ratAbs x + ratAbs y := by
  rw [ratAbs_le_iff]
  have hx := ratAbs_le_iff.mp (Rat.le_refl (a := ratAbs x))
  have hy := ratAbs_le_iff.mp (Rat.le_refl (a := ratAbs y))
  have hlo := rat_add_le_add hx.1 hy.1
  rw [← Rat.neg_add] at hlo
  exact ⟨hlo, rat_add_le_add hx.2 hy.2⟩

theorem ratAbs_mul (x y : Rat) : ratAbs (x * y) = ratAbs x * ratAbs y := by
  by_cases hx : x < 0 <;> by_cases hy : y < 0
  · have hxy_eq : x * y = (-x) * (-y) := by rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
    have hxy : 0 ≤ x * y := by
      rw [hxy_eq]
      exact Rat.le_of_lt (Rat.mul_pos (rat_neg_pos_of_neg hx) (rat_neg_pos_of_neg hy))
    rw [ratAbs_of_nonneg hxy, ratAbs_of_neg hx, ratAbs_of_neg hy, hxy_eq]
  · have hy0 := Rat.not_lt.mp hy
    by_cases hyz : y = 0
    · subst hyz; simp [ratAbs]
    · have hp : 0 < y := if h : 0 < y then h else absurd (Rat.le_antisymm (Rat.not_lt.mp h) hy0) hyz
      have hxy : x * y < 0 := by
        have hpos : 0 < (-x) * y := Rat.mul_pos (rat_neg_pos_of_neg hx) hp
        rw [Rat.neg_mul] at hpos
        rw [Rat.lt_iff_sub_pos, rat_zero_sub]; exact hpos
      rw [ratAbs_of_neg hxy, ratAbs_of_neg hx, ratAbs_of_nonneg hy0, Rat.neg_mul]
  · have hx0 := Rat.not_lt.mp hx
    by_cases hxz : x = 0
    · subst hxz; simp [ratAbs]
    · have hp : 0 < x := if h : 0 < x then h else absurd (Rat.le_antisymm (Rat.not_lt.mp h) hx0) hxz
      have hxy : x * y < 0 := by
        have hpos : 0 < x * (-y) := Rat.mul_pos hp (rat_neg_pos_of_neg hy)
        rw [Rat.mul_neg] at hpos
        rw [Rat.lt_iff_sub_pos, rat_zero_sub]; exact hpos
      rw [ratAbs_of_neg hxy, ratAbs_of_nonneg hx0, ratAbs_of_neg hy, Rat.mul_neg]
  · have hx0 := Rat.not_lt.mp hx; have hy0 := Rat.not_lt.mp hy
    rw [ratAbs_of_nonneg (Rat.mul_nonneg hx0 hy0), ratAbs_of_nonneg hx0, ratAbs_of_nonneg hy0]

theorem ratAbs_inv (x : Rat) : ratAbs x⁻¹ = (ratAbs x)⁻¹ := by
  by_cases hx : x < 0
  · have hx' : 0 < -x := rat_neg_pos_of_neg hx
    have hinv_neg : (-x)⁻¹ = -x⁻¹ := rat_inv_neg x
    have hi : 0 < -x⁻¹ := hinv_neg ▸ Rat.inv_pos.mpr hx'
    have hinv : x⁻¹ < 0 := by rw [Rat.lt_iff_sub_pos, rat_zero_sub]; exact hi
    rw [ratAbs_of_neg hinv, ratAbs_of_neg hx, hinv_neg]
  · have hx0 := Rat.not_lt.mp hx
    by_cases hxz : x = 0
    · subst hxz; simp [ratAbs, Rat.inv_zero]
    · have hp : 0 < x := if h : 0 < x then h else absurd (Rat.le_antisymm (Rat.not_lt.mp h) hx0) hxz
      rw [ratAbs_of_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr hp)), ratAbs_of_nonneg hx0]

theorem ratAbs_div (x y : Rat) : ratAbs (x / y) = ratAbs x / ratAbs y := by
  rw [Rat.div_def, Rat.div_def, ratAbs_mul, ratAbs_inv]

theorem rat_intCast_le {a b : Int} (h : a ≤ b) : (a : Rat) ≤ (b : Rat) := by
  rw [Rat.le_iff_sub_nonneg, ← Rat.intCast_sub]; exact Rat.intCast_nonneg.mpr (Int.sub_nonneg.mpr h)

theorem rat_intCast_lt {a b : Int} (h : a < b) : (a : Rat) < (b : Rat) := by
  rw [Rat.lt_iff_sub_pos, ← Rat.intCast_sub]; exact Rat.intCast_pos.mpr (Int.sub_pos.mpr h)

theorem rat_natCast_le {a b : Nat} (h : a ≤ b) : (a : Rat) ≤ (b : Rat) := by
  rw [← Rat.intCast_natCast, ← Rat.intCast_natCast]; exact rat_intCast_le (Int.ofNat_le.mpr h)

theorem rat_le_iff_int (a b : Int) : ((a : Rat) ≤ (b : Rat)) ↔ a ≤ b :=
  ⟨fun h => Classical.byContradiction fun hna =>
      Rat.not_lt.mpr h (rat_intCast_lt (Int.lt_of_not_ge hna)),
   rat_intCast_le⟩

theorem ratAbs_intCast (n : Int) : ratAbs (n : Rat) = (n.natAbs : Rat) := by
  by_cases h : n < 0
  · have hq : (n : Rat) < 0 := by simpa using rat_intCast_lt h
    rw [ratAbs_of_neg hq, ← Rat.intCast_natCast, ← Rat.intCast_neg]
    congr 1
    exact (Int.ofNat_natAbs_of_nonpos (Int.le_of_lt h)).symm
  · have hnn : 0 ≤ n := Int.not_lt.mp h
    rw [ratAbs_of_nonneg (Rat.intCast_nonneg.mpr hnn), ← Rat.intCast_natCast]
    congr 1
    exact (Int.natAbs_of_nonneg hnn).symm

theorem rat_mul_le_mul_of_nonneg_left {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  rw [Rat.le_iff_sub_nonneg, ← rat_mul_sub]
  exact Rat.mul_nonneg hc ((Rat.le_iff_sub_nonneg a b).mp h)

theorem rat_mul_le_mul_of_nonneg_right {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [Rat.mul_comm a c, Rat.mul_comm b c]; exact rat_mul_le_mul_of_nonneg_left h hc

theorem rat_inv_le_inv {a b : Rat} (ha : 0 < a) (hab : a ≤ b) : b⁻¹ ≤ a⁻¹ := by
  have hb : 0 < b := rat_lt_of_lt_of_le ha hab
  have ha0 := rat_ne_zero_of_pos ha
  have hb0 := rat_ne_zero_of_pos hb
  rw [Rat.le_iff_sub_nonneg]
  have hid : a⁻¹ - b⁻¹ = (b - a) * (a * b)⁻¹ := by
    rw [rat_mul_inv ha0 hb0, rat_sub_mul, Rat.mul_comm b (a⁻¹ * b⁻¹),
      Rat.mul_assoc a⁻¹ b⁻¹ b, Rat.inv_mul_cancel b hb0, Rat.mul_one,
      ← Rat.mul_assoc a a⁻¹ b⁻¹, Rat.mul_inv_cancel a ha0, Rat.one_mul]
  rw [hid]
  exact Rat.mul_nonneg ((Rat.le_iff_sub_nonneg a b).mp hab)
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos ha hb)))

theorem rat_pow2_pos (k : Nat) : (0 : Rat) < ((2^k : Nat) : Rat) := by
  rw [← Rat.intCast_natCast]; exact Rat.intCast_pos.mpr (Int.natCast_pos.mpr (Nat.two_pow_pos k))

theorem rat_pow2_mul (a b : Nat) :
    ((2^(a + b) : Nat) : Rat) = ((2^a : Nat) : Rat) * ((2^b : Nat) : Rat) := by
  rw [Nat.pow_add, ← Rat.intCast_natCast, ← Rat.intCast_natCast, ← Rat.intCast_natCast,
      Int.natCast_mul, Rat.intCast_mul]

theorem rat_pow2_le {a b : Nat} (h : a ≤ b) : ((2^a : Nat) : Rat) ≤ ((2^b : Nat) : Rat) :=
  rat_natCast_le (Nat.pow_le_pow_right (by decide) h)

theorem rat_inv_pow2_le {a b : Nat} (h : a ≤ b) :
    (1 : Rat) / ((2^b : Nat) : Rat) ≤ (1 : Rat) / ((2^a : Nat) : Rat) := by
  rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul]
  exact rat_inv_le_inv (rat_pow2_pos a) (rat_pow2_le h)

theorem rat_div_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) : (0 : Rat) < (a : Rat) / (b : Rat) := by
  rw [Rat.div_def]
  exact Rat.mul_pos (Rat.intCast_pos.mpr ha) (Rat.inv_pos.mpr (Rat.intCast_pos.mpr hb))

theorem rat_div_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 < b) :
    (0 : Rat) ≤ (a : Rat) / (b : Rat) := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg (Rat.intCast_nonneg.mpr ha)
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.intCast_pos.mpr hb)))

theorem rat_div_le_div {a b c d : Int} (hb : 0 < b) (hd : 0 < d) (h : a * d ≤ c * b) :
    (a : Rat) / (b : Rat) ≤ (c : Rat) / (d : Rat) := by
  have hb0 := rat_ne_zero_of_pos (Rat.intCast_pos.mpr hb)
  have hd0 := rat_ne_zero_of_pos (Rat.intCast_pos.mpr hd)
  rw [Rat.le_iff_sub_nonneg]
  have hid : (c : Rat) / (d : Rat) - (a : Rat) / (b : Rat) =
      ((c * b - a * d : Int) : Rat) * (((b * d : Int) : Rat))⁻¹ := by
    rw [Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_mul,
      rat_mul_inv hb0 hd0, rat_sub_mul, Rat.div_def, Rat.div_def]
    have h1 : (c : Rat) * (b : Rat) * ((b : Rat)⁻¹ * (d : Rat)⁻¹) = (c : Rat) * (d : Rat)⁻¹ := by
      rw [Rat.mul_assoc (c : Rat), ← Rat.mul_assoc (b : Rat), Rat.mul_inv_cancel _ hb0, Rat.one_mul]
    have h2 : (a : Rat) * (d : Rat) * ((b : Rat)⁻¹ * (d : Rat)⁻¹) = (a : Rat) * (b : Rat)⁻¹ := by
      rw [Rat.mul_comm (b : Rat)⁻¹, Rat.mul_assoc (a : Rat), ← Rat.mul_assoc (d : Rat),
        Rat.mul_inv_cancel _ hd0, Rat.one_mul]
    rw [h1, h2]
  rw [hid]
  exact Rat.mul_nonneg (Rat.intCast_nonneg.mpr (Int.sub_nonneg.mpr h))
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.intCast_pos.mpr (Int.mul_pos hb hd))))

theorem rat_div_le_int {a b c : Int} (hb : 0 < b) (h : a ≤ c * b) :
    (a : Rat) / (b : Rat) ≤ (c : Rat) := by
  have h1 := rat_div_le_div hb (by decide : (0 : Int) < 1) (by rwa [Int.mul_one])
  have hone : ((1 : Int) : Rat)⁻¹ = 1 := by
    calc ((1 : Int) : Rat)⁻¹ = 1 * ((1 : Int) : Rat)⁻¹ := (Rat.one_mul _).symm
      _ = ((1 : Int) : Rat) * ((1 : Int) : Rat)⁻¹ := rfl
      _ = 1 := Rat.mul_inv_cancel _ (rat_ne_zero_of_pos (Rat.intCast_pos.mpr (by decide)))
  rw [Rat.div_def] at h1 ⊢
  rw [Rat.div_def, hone, Rat.mul_one] at h1
  exact h1

theorem rat_div_inv {a b : Int} (ha : a ≠ 0) (hb : b ≠ 0) :
    ((a : Rat) / (b : Rat))⁻¹ = (b : Rat) / (a : Rat) := by
  have ha0 : (a : Rat) ≠ 0 := fun h => ha (Rat.intCast_inj.mp h)
  have hb0 : (b : Rat) ≠ 0 := fun h => hb (Rat.intCast_inj.mp h)
  have hbi0 : (b : Rat)⁻¹ ≠ 0 := fun h => by
    have h1 := congrArg ((b : Rat) * ·) h
    simp only [Rat.mul_zero, Rat.mul_inv_cancel _ hb0] at h1
    exact absurd h1 (by decide)
  rw [Rat.div_def, Rat.div_def, rat_mul_inv ha0 hbi0, Rat.inv_inv, Rat.mul_comm]

theorem rat_sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases h : x < 0
  · have h1 : x * x = (-x) * (-x) := by rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
    rw [h1]
    have hp := Rat.le_of_lt (rat_neg_pos_of_neg h)
    exact Rat.mul_nonneg hp hp
  · have hp := Rat.not_lt.mp h
    exact Rat.mul_nonneg hp hp

theorem rat_inv_nonneg_of_nonneg {x : Rat} (hx : 0 ≤ x) : 0 ≤ x⁻¹ := by
  by_cases hz : x = 0
  · subst hz; simp [Rat.inv_zero]
  · have hp : 0 < x := if h : 0 < x then h else absurd (Rat.le_antisymm (Rat.not_lt.mp h) hx) hz
    exact Rat.le_of_lt (Rat.inv_pos.mpr hp)

end

end LeanQbe.T.Examples.Clipper2.Proofs
