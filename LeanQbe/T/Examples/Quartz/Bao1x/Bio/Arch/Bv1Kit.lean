/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Init.Omega

/-!
# Shared `BitVec 1` Boolean-Algebra & Pure Bit/Nat Kit (`Quartz.Bao1x.Bio.Arch.Bv1Kit`)

Zero-external-dependency (`Init.Omega`-only) `BitVec 1`/`BitVec 2`/`BitVec 32`, slice-extraction,
and modular-exponentiation helpers shared across `Quartz/Bao1x/{Bio/Arch, Bio/Verify, Verify}`
(`<= std3`, `0` Quartz/FrameCalc imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Bv1Kit

/-! ## 1. `BitVec 1` & `BitVec 2` Boolean-Algebra Kit -/

public theorem bv1_cases (b : BitVec 1) : b = 0#1 ∨ b = 1#1 := by
  have := b.isLt
  have : b.toNat = 0 ∨ b.toNat = 1 := by omega
  rcases this with h0 | h1
  · exact Or.inl (BitVec.eq_of_toNat_eq h0)
  · exact Or.inr (BitVec.eq_of_toNat_eq h1)

public theorem bv1_not_not (b : BitVec 1) : ~~~(~~~b) = b := by
  revert b; decide

public theorem bv1_ne0_eq_eq1 (b : BitVec 1) : (b != 0#1) = (b == 1#1) := by
  rcases bv1_cases b with rfl | rfl <;> rfl

public theorem bv1_eq_zero_eq_not_ne (a : BitVec 1) : (a == 0#1) = !(a != 0#1) := by
  revert a; decide

public theorem bv1_eq0_eq_not_eq1 (x : BitVec 1) : (x == 0#1) = !(x == 1#1) := by
  revert x; decide

public theorem bv1_ofBool_eq0 (b : BitVec 1) : BitVec.ofBool (b == 0#1) = ~~~b := by
  rcases bv1_cases b with rfl | rfl <;> rfl

public theorem bv1_ofBool_eq1 (b : Bool) : (BitVec.ofBool b == 1#1) = b := by
  cases b <;> rfl

public theorem bv1_ofBool_ne_zero (b : Bool) : (BitVec.ofBool b != 0#1) = b := by
  cases b <;> rfl

public theorem bv1_ofBool_eq_zero_bool (b : Bool) : (BitVec.ofBool b == 0#1) = !b := by
  cases b <;> rfl

public theorem bv1_ofBool_eq_zero_bv (b : Bool) :
    BitVec.ofBool (BitVec.ofBool b == 0#1) = BitVec.ofBool (!b) := by
  cases b <;> decide

public theorem bv1_not_ofBool (b : Bool) : ~~~(BitVec.ofBool b) = BitVec.ofBool (!b) := by
  cases b <;> rfl

public theorem bv1_not_eq1 (a : BitVec 1) : ((~~~a) == 1#1) = (a == 0#1) := by
  rcases bv1_cases a with rfl | rfl <;> rfl

public theorem bv1_isZero_spec (a : BitVec 1) :
    BitVec.ofBool (a == 0#1) = BitVec.ofBool (!(a == 1#1)) := by
  rcases bv1_cases a with rfl | rfl <;> rfl

public theorem bv1_isZero_eq1 (a : BitVec 1) :
    (BitVec.ofBool (a == 0#1) == 1#1) = (a == 0#1) := by
  rcases bv1_cases a with rfl | rfl <;> rfl

public theorem bv1_not_eq_ofBool (a : BitVec 1) :
    BitVec.ofBool (a == 0#1) = BitVec.ofBool (!(a != 0#1)) := by
  rcases bv1_cases a with rfl | rfl <;> rfl

public theorem bv1_eq0_of_not_beq1 {b : BitVec 1} (h : (!(b == 1#1)) = true) : b = 0#1 := by
  rcases bv1_cases b with rfl | rfl
  · rfl
  · cases h

public theorem bv1_and_eq_ofBool (a b : BitVec 1) :
    (a &&& b) = BitVec.ofBool ((a != 0#1) && (b != 0#1)) := by
  revert a b; decide

public theorem bv1_or_eq_ofBool (a b : BitVec 1) :
    (a ||| b) = BitVec.ofBool ((a != 0#1) || (b != 0#1)) := by
  revert a b; decide

public theorem bv1_and_spec (a b : BitVec 1) :
    (a &&& b) = BitVec.ofBool ((a == 1#1) && (b == 1#1)) := by
  revert a b; decide

public theorem bv1_or_spec (a b : BitVec 1) :
    (a ||| b) = BitVec.ofBool ((a == 1#1) || (b == 1#1)) := by
  revert a b; decide

public theorem bv1_and_ofBool_pair (a b : Bool) :
    (BitVec.ofBool a &&& BitVec.ofBool b) = BitVec.ofBool (a && b) := by
  cases a <;> cases b <;> rfl

public theorem bv1_or_ofBool_pair (a b : Bool) :
    (BitVec.ofBool a ||| BitVec.ofBool b) = BitVec.ofBool (a || b) := by
  cases a <;> cases b <;> rfl

public theorem bv1_and_ofBool_r (a : BitVec 1) (b : Bool) :
    (a &&& BitVec.ofBool b) = BitVec.ofBool ((a != 0#1) && b) := by
  rcases bv1_cases a with rfl | rfl <;> cases b <;> rfl

public theorem bv1_and_eq1 (a b : BitVec 1) :
    ((a &&& b) == 1#1) = ((a == 1#1) && (b == 1#1)) := by
  revert a b; decide

public theorem bv1_or_eq1 (a b : BitVec 1) :
    ((a ||| b) == 1#1) = ((a == 1#1) || (b == 1#1)) := by
  revert a b; decide

public theorem bv2_eq_eq0 (a b : BitVec 2) : (BitVec.ofBool (a == b) == 0#1) = (a != b) := by
  cases h : (a == b) <;> simp [bne, h]

public theorem bv2_eq_eq1 (a b : BitVec 2) : (BitVec.ofBool (a == b) == 1#1) = (a == b) := by
  cases h : (a == b) <;> rfl

public theorem bv2_ne0_eq_not (x : BitVec 2) : (x != 0#2) = !(x == 0#2) := by
  revert x; decide

public theorem bv_not_beq_bne {w : Nat} (a b : BitVec w) : (!(a == b)) = (a != b) := rfl

/-! ## 2. `BitVec` Extract / Append / Add Helpers -/

public theorem bv32_bit1_extract (pc : BitVec 32) :
    ((pc.extractLsb' 1 31).extractLsb' 0 1 != 0#1) = pc.getLsbD 1 := by
  have heq : (pc.extractLsb' 1 31).extractLsb' 0 1 = BitVec.ofBool (pc.getLsbD 1) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    simp
  rw [heq, bv1_ofBool_ne_zero]

public theorem bv32_getElem1_eq {pc : BitVec 32} {b : Bool} (h : pc.getLsbD 1 = b) :
    pc[1] = b := by
  rw [← BitVec.getLsbD_eq_getElem]; exact h

public theorem bv32_add_toNat_no_wrap {a : BitVec 32} {k : Nat} (h : a.toNat + k < 2 ^ 32) :
    (a + BitVec.ofNat 32 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left k a.toNat) h), Nat.mod_eq_of_lt h]

public theorem bv32_ofNat_toNat (x : BitVec 32) : BitVec.ofNat 32 x.toNat = x := by
  apply BitVec.eq_of_toNat_eq; simp

public theorem extract_append_ge {m n s len : Nat} (a : BitVec m) (b : BitVec n)
    (hs : n ≤ s) : (a ++ b).extractLsb' s len = a.extractLsb' (s - n) len := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hge : ¬(s + i < n) := by omega
  have heq : s + i - n = s - n + i := by omega
  simp [BitVec.getLsbD_append, hi, hge, heq]

public theorem extract_append_lt {m n s len : Nat} (a : BitVec m) (b : BitVec n)
    (h : s + len ≤ n) : (a ++ b).extractLsb' s len = b.extractLsb' s len := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hlt : s + i < n := by omega
  simp [BitVec.getLsbD_append, hi, hlt]

public theorem extract_append_eq {w s a b : Nat} (x : BitVec w) :
    x.extractLsb' (s + b) a ++ x.extractLsb' s b = x.extractLsb' s (a + b) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  by_cases h : i < b
  · simp [h]
  · have hle := Nat.le_of_not_lt h
    have hlt : i - b < a := by rw [Nat.sub_lt_iff_lt_add hle]; exact hi
    simp [h, hlt, Nat.add_assoc, Nat.add_sub_of_le hle]

/-! ## 3. Shared `Bool` / `Option` / `Fin 4` / `Nat` Arithmetic Helpers -/

public theorem es_false {b : Bool} (h : ¬b = true) : b = false := by
  cases b
  · rfl
  · exact absurd rfl h

public theorem ite_some_elim {α : Type} {c : Bool} {a b : Option α} {x : α}
    (h : (if c = true then a else b) = some x) :
    (c = true ∧ a = some x) ∨ (c = false ∧ b = some x) := by
  cases c with
  | true => exact Or.inl ⟨rfl, h⟩
  | false => exact Or.inr ⟨rfl, h⟩

public theorem fin4_cases_mk (i : Fin 4) :
    i = ⟨0, by decide⟩ ∨ i = ⟨1, by decide⟩ ∨ i = ⟨2, by decide⟩ ∨ i = ⟨3, by decide⟩ := by
  rcases i with ⟨n, hn⟩
  match n with
  | 0 => left; rfl
  | 1 => right; left; rfl
  | 2 => right; right; left; rfl
  | 3 => right; right; right; rfl
  | n + 4 => omega

public theorem shift_or_eq_add (a b m : Nat) (hb : b < 2 ^ m) :
    (a <<< m) ||| b = a * 2 ^ m + b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hb]
  by_cases hi : i < m
  · have hge : ¬(m ≤ i) := by omega
    simp [hi, hge]
  · have hge : m ≤ i := by omega
    have hb0 : b.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) hge))
    simp [hi, hge, hb0]

public theorem pow2_chunk_exp (k m : Nat) :
    (2 ^ (k * m) - 1) * 2 ^ k + (2 ^ k - 1) = 2 ^ (k * (m + 1)) - 1 := by
  have h1 : 1 ≤ 2 ^ (k * m) := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h3 : 2 ^ (k * m) * 2 ^ k = 2 ^ (k * (m + 1)) := by
    rw [← Nat.pow_add, Nat.mul_add, Nat.mul_one]
  rw [Nat.sub_mul, Nat.one_mul, h3]
  have h4 : 2 ^ k ≤ 2 ^ (k * (m + 1)) := by
    rw [← h3]; exact Nat.le_mul_of_pos_left _ (by omega)
  omega

public theorem mod_mul_pow_step (a b e p : Nat) :
    ((a ^ 2 % p * b) % p) ^ e % p = (a ^ (2 * e) * b ^ e) % p := by
  calc ((a ^ 2 % p * b) % p) ^ e % p
      = (a ^ 2 % p * b) ^ e % p := by rw [← Nat.pow_mod]
    _ = ((a ^ 2 % p) ^ e * b ^ e) % p := by rw [Nat.mul_pow]
    _ = (((a ^ 2 % p) ^ e % p) * (b ^ e % p)) % p := Nat.mul_mod _ _ _
    _ = (((a ^ 2) ^ e % p) * (b ^ e % p)) % p := by rw [← Nat.pow_mod]
    _ = ((a ^ 2) ^ e * b ^ e) % p := (Nat.mul_mod _ _ _).symm
    _ = (a ^ (2 * e) * b ^ e) % p := by rw [← Nat.pow_mul]

public theorem pow_sqr_sqr_mul_mod (z k p : Nat) :
    (((z ^ k % p) ^ 2 % p) ^ 2 % p * z) % p = z ^ (4 * k + 1) % p := by
  calc (((z ^ k % p) ^ 2 % p) ^ 2 % p * z) % p
      = ((((z ^ k % p) ^ 2 % p) ^ 2 % p % p) * (z % p)) % p := Nat.mul_mod _ _ _
    _ = ((((z ^ k % p) ^ 2 % p) ^ 2 % p) * (z % p)) % p := by rw [Nat.mod_mod]
    _ = ((((z ^ k % p) ^ 2) ^ 2 % p) * (z % p)) % p := by rw [← Nat.pow_mod]
    _ = (((z ^ k % p) ^ 4 % p) * (z % p)) % p := by rw [← Nat.pow_mul]
    _ = (((z ^ k) ^ 4 % p) * (z % p)) % p := by rw [← Nat.pow_mod]
    _ = ((z ^ k) ^ 4 * z) % p := (Nat.mul_mod _ _ _).symm
    _ = z ^ (4 * k + 1) % p := by
          rw [← Nat.pow_mul, ← Nat.pow_succ, Nat.mul_comm k 4]

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Bv1Kit
