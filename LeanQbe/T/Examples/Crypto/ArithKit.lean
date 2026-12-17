/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Init.Omega

/-!
# Shared Pure `Nat` / `BitVec` / `List` Arithmetic Kit (`LeanQbe.T.Examples.Crypto.ArithKit`)

Zero-external-dependency (`Init.Omega`-only) bitvector, division/ceiling, and list-slice helpers
shared across `Crypto/{AesGcm, CbsCbb, ChaChaPoly, DataKernels, Sha384, Sha512, Tls13}`
(`<= std3`, `0` FrameCalc/WP imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.ArithKit

/-! ## 1. `BitVec 64` / `BitVec 32` Arithmetic & Bitwise Helpers -/

public theorem bv64_toNat_ofNat {a : Nat} (h : a < 2 ^ 64) : (BitVec.ofNat 64 a).toNat = a := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

public theorem bv64_add_ofNat {a b : Nat} (_h : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  (BitVec.ofNat_add a b).symm

public theorem bv64_add_nat (a b : Nat) (hab : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  bv64_add_ofNat hab

public theorem bv64_sub_ofNat {a b : Nat} (hab : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  have hb : b < 2 ^ 64 := Nat.lt_of_le_of_lt hab ha
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by
      rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]; exact hab),
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le a b) ha)]

public theorem bv64_sub_nat (a b : Nat) (h : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) :=
  bv64_sub_ofNat h ha

public theorem bv64_ne_zero_of_pos {n : Nat} (hpos : 0 < n) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n ≠ 0#64 := fun h => by
  have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h1
  exact Nat.ne_of_gt hpos h1

public theorem bv64_or_xor_eq_zero_iff (a0 a1 b0 b1 : BitVec 64) :
    ((a0 ^^^ b0) ||| (a1 ^^^ b1)) = 0#64 ↔ a0 = b0 ∧ a1 = b1 := by
  constructor
  · intro h
    have hb : ∀ i (hi : i < 64), a0[i] = b0[i] ∧ a1[i] = b1[i] := fun i _ => by
      simpa using congrArg (fun v => v[i]) h
    exact ⟨BitVec.eq_of_getElem_eq fun i hi => (hb i hi).1,
      BitVec.eq_of_getElem_eq fun i hi => (hb i hi).2⟩
  · rintro ⟨rfl, rfl⟩; simp

public theorem sha512Ctx_trunc_nhi (hi : BitVec 32) (c : Bool) :
    BitVec.setWidth 32 (BitVec.setWidth 64 hi +
      if c = true then (1 : BitVec 64) else (0 : BitVec 64)) =
      if c = true then hi + 1#32 else hi := by
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte]
    change BitVec.setWidth 32 (BitVec.setWidth 64 hi + 0#64) = hi
    rw [BitVec.add_zero]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_trans hi.isLt (by decide)), Nat.mod_eq_of_lt hi.isLt]
  · simp only [↓reduceIte]
    change BitVec.setWidth 32 (BitVec.setWidth 64 hi + 1#64) = hi + 1#32
    apply BitVec.eq_of_toNat_eq
    have hhi : (BitVec.setWidth 64 hi).toNat = hi.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans hi.isLt (by decide))]
    have hhiLt : hi.toNat < 2 ^ 32 := hi.isLt
    rw [BitVec.toNat_setWidth, BitVec.toNat_add, hhi, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega : hi.toNat + 1 < 2 ^ 64), BitVec.toNat_add,
      show (1#32 : BitVec 32).toNat = 1 from rfl]

/-! ## 2. Pure `Nat` Stride-8 / Stride-16 / Division & `List` Helpers -/

public theorem ct_le16_64 : ((16 : Nat) ≤ 64) = True :=
  propext ⟨fun _ => trivial, fun _ => by decide⟩

public theorem n_sub_lt {a b : Nat} (h : a < b) : b - (a + 1) < b - a := by
  rw [Nat.sub_succ']; exact Nat.sub_lt (Nat.sub_pos_of_lt h) Nat.zero_lt_one

public theorem dec_sub1_lt {n k : Nat} (hk1 : k + 1 < n) : n - 1 - (k + 1) < n - 1 - k := by
  rw [Nat.sub_sub, Nat.sub_sub, Nat.add_comm 1 (k + 1), Nat.add_comm 1 k]
  exact Nat.sub_succ_lt_self n (k + 1) hk1

public theorem n_rem_dec {a n : Nat} (hn : n ≤ a) (hi : a - n < a) : a - (a - n + 1) < n := by
  rw [Nat.sub_succ', Nat.sub_sub_self hn]
  exact Nat.sub_lt (Nat.sub_sub_self hn ▸ Nat.sub_pos_of_lt hi) Nat.zero_lt_one

public theorem n_mul8_add_le {i n m : Nat} (hi : i < n) (h : 8 * n ≤ m) : 8 * i + 8 ≤ m :=
  Nat.le_trans (Nat.mul_succ 8 i ▸ Nat.mul_le_mul_left 8 (Nat.succ_le_of_lt hi)) h

public theorem n_mul8_add_lt {k j m : Nat} (hk : k < m) (hj : j < 8) : 8 * k + j < 8 * m :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _)
    (Nat.mul_succ 8 k ▸ Nat.mul_le_mul_left 8 (Nat.succ_le_of_lt hk))

public theorem n_mul8_add_div {k j : Nat} (hj : j < 8) : (8 * k + j) / 8 = k := by
  rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt hj, Nat.add_zero]

public theorem n_mul8_add_mod {k j : Nat} (hj : j < 8) : (8 * k + j) % 8 = j := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

public theorem n_add_lt {a b c d : Nat} (h : a + b ≤ c) (hd : decide (d < b) = true) : a + d < c :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left (of_decide_eq_true hd) a) h

public theorem n_div_mul_eq {a b : Nat} (h : a % b = 0) : a = b * (a / b) := by
  have hd := Nat.div_add_mod a b; rw [h, Nat.add_zero] at hd; exact hd.symm

public theorem n_sub_mul_div (a b : Nat) : a - b * (a / b) = a % b :=
  Nat.sub_eq_of_eq_add' (Nat.div_add_mod a b).symm

public theorem mul16_succ_le_of_lt_div {k n : Nat} (h : k < n / 16) : 16 * k + 16 ≤ n :=
  Nat.mul_succ 16 k ▸ Nat.le_trans (Nat.mul_le_mul_left 16 h) (Nat.mul_div_le n 16)

public theorem mul16_lt_of_lt_ceil {k n : Nat} (h : k < (n + 15) / 16) : 16 * k < n := by
  have h1 : 16 * k + 1 + 15 ≤ n + 15 := by
    rw [Nat.add_assoc, ← Nat.mul_succ]
    exact Nat.le_trans (Nat.mul_le_mul_left 16 h) (Nat.mul_div_le _ 16)
  exact Nat.le_of_add_le_add_right h1

public theorem lt_ceil_of_lt_sub {k n : Nat} (h : 16 < n - 16 * k) : k + 1 < (n + 15) / 16 := by
  have h1 : 16 * (k + 1) < n := Nat.mul_succ 16 k ▸ Nat.add_lt_of_lt_sub' h
  have h2 : (k + 2) * 16 ≤ n + 15 := by
    rw [Nat.mul_comm, Nat.mul_succ, show (16 : Nat) = 1 + 15 from rfl, ← Nat.add_assoc]
    exact Nat.add_le_add_right h1 15
  exact (Nat.le_div_iff_mul_le (by decide)).mpr h2

public theorem take_drop_len {α : Type} {a b : List α} {k : Nat}
    (hab : a.length = b.length) (hk : k ≤ b.length) :
    (a.take k ++ b.drop k).length = b.length := by
  rw [List.length_append, List.length_take_of_le (hab ▸ hk), List.length_drop, Nat.add_sub_of_le hk]

end LeanQbe.T.Examples.Crypto.ArithKit
