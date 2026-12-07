/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Shared Pure `BitVec` & `Nat` Helpers for Kissat Proofs (`Proofs.Common.BitVec`)

Zero local imports, zero `public section`. Centralizes the repeated `BitVec 8`/`32`/`64` and `Nat`
literal/shift/mask/width lemmas shared across Kissat subsystem `Basic.lean` and leaf proofs.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 1. Pure `Nat` Literal-Index & Parity Helpers -/

public theorem nat_xor1_div2 (l : Nat) : (l ^^^ 1) / 2 = l / 2 := by
  simpa using Nat.xor_div_two_pow (a := l) (b := 1) (n := 1)

public theorem nat_xor1_xor1 (l : Nat) : (l ^^^ 1) ^^^ 1 = l := by
  rw [Nat.xor_assoc, show (1 ^^^ 1 : Nat) = 0 by decide, Nat.xor_zero]

public theorem nat_xor1_lt {l n : Nat} (hl : l < 2 * n) : l ^^^ 1 < 2 * n := by
  have hd : (l ^^^ 1) / 2 = l / 2 := nat_xor1_div2 l
  omega

public theorem litNeg_lt_two_mul {l n : Nat} (hl : l < 2 * n) : (l ^^^ 1) < 2 * n :=
  nat_xor1_lt hl

public theorem nat_two_mul_xor_one (n : Nat) : (2 * n) ^^^ 1 = 2 * n + 1 := by
  apply Nat.eq_of_testBit_eq; intro i; cases i <;> grind

public theorem nat_two_mul_add_one_xor_one (n : Nat) : (2 * n + 1) ^^^ 1 = 2 * n := by
  apply Nat.eq_of_testBit_eq; intro i; cases i <;> grind

public theorem idx_mul4_div4 {n : Nat} (hn : 4 * n < 2 ^ 64) :
    n * (4 % 2 ^ 64) % 2 ^ 64 / 4 = n := by
  rw [show (4 : Nat) % 2 ^ 64 = 4 from rfl, Nat.mod_eq_of_lt (by omega)]
  omega

/-! ## 2. `BitVec 32` & `BitVec 64` Width, Cast, Shift & Arithmetic Helpers -/

public theorem bv32_setWidth64_toNat (x : BitVec 32) :
    (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

public theorem bv64_setWidth32_toNat {x : BitVec 64} (hx : x.toNat < 2 ^ 32) :
    (x.setWidth 32).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hx]

public theorem bv32_ofNat_toNat {n : Nat} (hn : n < 2 ^ 32) :
    (BitVec.ofNat 32 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

public theorem bv64_ofNat_toNat {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

public theorem bv32_xor1_toNat (x : BitVec 32) :
    (x ^^^ 1#32).toNat = x.toNat ^^^ 1 := by
  simp [BitVec.toNat_xor]

public theorem bv32_xor1_div2 (x : BitVec 32) :
    (x ^^^ 1#32).toNat / 2 = x.toNat / 2 := by
  rw [bv32_xor1_toNat]; exact nat_xor1_div2 x.toNat

public theorem bv32_lshr1_toNat (x : BitVec 32) :
    (x >>> 1#32).toNat = x.toNat / 2 := by
  have h1 : x >>> 1#32 = x >>> (1 : Nat) := rfl
  rw [h1, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]

public theorem bv32_lshr_1 (x : BitVec 32) :
    (x >>> 1#32).toNat = x.toNat / 2 :=
  bv32_lshr1_toNat x

public theorem bv32_shr1_toNat (x : BitVec 32) :
    (x >>> (1 : Nat)).toNat = x.toNat / 2 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]

public theorem bv32_add1_bv_toNat {x : BitVec 32} (h : x.toNat + 1 < 2 ^ 32) :
    (x + 1#32).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt h]

public theorem bv64_add_toNat {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

public theorem bv64_add1_toNat {a : BitVec 64} (h : a.toNat + 1 < 2 ^ 64) :
    (a + 1#64).toNat = a.toNat + 1 :=
  bv64_add_toNat (by simpa using h)

public theorem bv64_add1_toNat_lt {x y : BitVec 64} (h : x.toNat < y.toNat) :
    (x + 1#64).toNat = x.toNat + 1 :=
  bv64_add1_toNat (Nat.lt_of_le_of_lt h y.isLt)

public theorem bv64_add2_toNat {a : BitVec 64} (h : a.toNat + 2 < 2 ^ 64) :
    (a + 2#64).toNat = a.toNat + 2 :=
  bv64_add_toNat (by simpa using h)

public theorem bv64_add3_toNat {a : BitVec 64} (h : a.toNat + 3 < 2 ^ 64) :
    (a + 3#64).toNat = a.toNat + 3 :=
  bv64_add_toNat (by simpa using h)

public theorem bv64_add4_toNat {a : BitVec 64} (h : a.toNat + 4 < 2 ^ 64) :
    (a + 4#64).toNat = a.toNat + 4 :=
  bv64_add_toNat (by simpa using h)

public theorem bv64_sub_toNat {a b : BitVec 64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)

public theorem bv64_shl1_lt63_toNat {x : BitVec 64} (hx : x.toNat < 2 ^ 63) :
    (x <<< (1 : Nat)).toNat = 2 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]

public theorem bv64_shl1_bv_lt63_toNat {x : BitVec 64} (hx : x.toNat < 2 ^ 63) :
    (x <<< 1#64).toNat = 2 * x.toNat :=
  bv64_shl1_lt63_toNat hx

public theorem bv64_shl1_add1_toNat {x : BitVec 64} (h : 2 * x.toNat + 1 < 2 ^ 64) :
    (x <<< 1#64 + 1#64).toNat = 2 * x.toNat + 1 := by
  grind

public theorem bv64_shl1_add2_toNat {x : BitVec 64} (h : 2 * x.toNat + 2 < 2 ^ 64) :
    (x <<< 1#64 + 1#64 + 1#64).toNat = 2 * x.toNat + 2 := by
  grind

public theorem bv64_shl1_or1_toNat {x : BitVec 64} (hx : x.toNat < 2 ^ 63) :
    ((x <<< (1 : Nat)) ||| 1#64).toNat = 2 * x.toNat + 1 := by
  apply Nat.eq_of_testBit_eq; intro i; cases i <;> grind

public theorem bv64_shl1_bv_or1_toNat {x : BitVec 64} (hx : x.toNat < 2 ^ 63) :
    ((x <<< 1#64) ||| 1#64).toNat = 2 * x.toNat + 1 := by
  apply Nat.eq_of_testBit_eq; intro i; cases i <;> grind

public theorem bv64_shr1_toNat (x : BitVec 64) :
    (x >>> 1#64).toNat = x.toNat / 2 := by
  grind

public theorem bv64_mul4_div4 {k : BitVec 64} (hk : k.toNat < 2 ^ 62) :
    (k * 4#64).toNat / 4 = k.toNat := by
  grind

public theorem bv64_mul4_div4_mul {x : BitVec 64} (hx : 4 * x.toNat < 2 ^ 64) :
    (x * 4#64).toNat / 4 = x.toNat := by
  grind

public theorem bv64_add3_zext_toNat {p : BitVec 64} {j : BitVec 32}
    (h : p.toNat + 3 + j.toNat < 2 ^ 64) :
    (p + 3#64 + j.setWidth 64).toNat = p.toNat + 3 + j.toNat := by
  grind

/-! ## 3. `BitVec 32` Bitmask, Watch-Flag & Garbage-Bit Helpers -/

public theorem bv32_and_lit_lt (x : BitVec 32) : (x &&& 0x7FFFFFFF#32).toNat < 2 ^ 31 := by
  rw [BitVec.toNat_and, show (0x7FFFFFFF#32 : BitVec 32).toNat = 2 ^ 31 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

public theorem bv32_and_cnt_lt (x : BitVec 32) : (x &&& 0x3FFFFFFF#32).toNat < 2 ^ 30 := by
  grind

public theorem bv32_and_perm_lt (x : BitVec 32) : (x &&& 0x1FFFFFFF#32).toNat < 2 ^ 29 := by
  grind

public theorem bv32_mask_7fffffff_props {sz : BitVec 32} (hge : 3 ≤ sz.toNat)
    (hlt : sz.toNat < 2 ^ 31) :
    ((sz &&& 0x7FFFFFFF#32) &&& 0x80000000#32) = 0#32 ∧
    (sz &&& 0x7FFFFFFF#32) ≠ 0xFFFFFFFF#32 ∧
    3 ≤ (sz &&& 0x7FFFFFFF#32).toNat := by
  have hbit : ((sz &&& 0x7FFFFFFF#32) &&& 0x80000000#32) = 0#32 := by
    rw [BitVec.and_assoc, show (0x7FFFFFFF#32 &&& 0x80000000#32) = 0#32 by decide, BitVec.and_zero]
  have hne : (sz &&& 0x7FFFFFFF#32) ≠ 0xFFFFFFFF#32 := by
    intro heq; rw [heq] at hbit; revert hbit; decide
  have hto : (sz &&& 0x7FFFFFFF#32).toNat = sz.toNat := by
    rw [BitVec.toNat_and, show (0x7FFFFFFF#32).toNat = 2 ^ 31 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]
  exact ⟨hbit, hne, by omega⟩

public theorem bv32_mask_7fffffff_basic (x : BitVec 32) :
    ((x &&& 0x7FFFFFFF#32) &&& 0x80000000#32) = 0#32 ∧
    (x &&& 0x7FFFFFFF#32) ≠ 0xFFFFFFFF#32 := by
  have hbit : ((x &&& 0x7FFFFFFF#32) &&& 0x80000000#32) = 0#32 := by
    rw [BitVec.and_assoc, show (0x7FFFFFFF#32 &&& 0x80000000#32) = 0#32 by decide, BitVec.and_zero]
  have hne : (x &&& 0x7FFFFFFF#32) ≠ 0xFFFFFFFF#32 := by
    intro heq; rw [heq] at hbit; revert hbit; decide
  exact ⟨hbit, hne⟩

public theorem bv32_lit_lo31_props {l : BitVec 32} (hl : l.toNat < 2 ^ 31) :
    (l &&& 0x7FFFFFFF#32) = l ∧ ((l &&& 0x7FFFFFFF#32) &&& 0x80000000#32) = 0#32 ∧
      (l &&& 0x7FFFFFFF#32) ≠ 0xFFFFFFFF#32 := by
  grind

public theorem bv32_lit_lo31_msb0 {l : BitVec 32} (hl : l.toNat < 2 ^ 31) :
    (l &&& 0x7FFFFFFF#32) = l ∧ ((l &&& 0x7FFFFFFF#32) &&& 0x80000000#32) = 0#32 ∧
      (l &&& 0x80000000#32) = 0#32 := by
  grind

public theorem bv32_lit_even {v : BitVec 64} (hv : v.toNat < 2 ^ 30) :
    ((v <<< (1 : Nat)).setWidth 32).toNat = 2 * v.toNat := by
  grind

public theorem bv32_lit_odd {v : BitVec 64} (hv : v.toNat < 2 ^ 30) :
    (((v <<< (1 : Nat)).setWidth 32) ||| 1#32).toNat = 2 * v.toNat + 1 := by
  apply Nat.eq_of_testBit_eq; intro i; cases i <;> grind

public theorem bv32_lit_bv_even {v : BitVec 64} (hv : v.toNat < 2 ^ 30) :
    ((v <<< 1#64).setWidth 32).toNat = 2 * v.toNat := by
  grind

public theorem bv32_lit_bv_odd {v : BitVec 64} (hv : v.toNat < 2 ^ 30) :
    (((v <<< 1#64).setWidth 32) ||| 1#32).toNat = 2 * v.toNat + 1 := by
  apply Nat.eq_of_testBit_eq; intro i; cases i <;> grind

public theorem bv32_or_garb_bits (hdr : BitVec 32) :
    let h' := hdr ||| 0x00080000#32
    (h' &&& 0x00080000#32) ≠ 0#32 ∧
    (h' &&& 0x00200000#32) = (hdr &&& 0x00200000#32) ∧
    (h' &&& 0x00800000#32) = (hdr &&& 0x00800000#32) := by
  intro h'
  have h19 : (h' &&& 0x00080000#32) ≠ 0#32 := by
    intro h0; have := congrArg (·[19]) h0
    revert this; simp [h', show (0x00080000#32)[19] = true from rfl]
  have hdisj : ∀ mask : BitVec 32, (0x00080000#32 &&& mask) = 0#32 →
      (h' &&& mask) = (hdr &&& mask) := fun mask hm => by
    ext i hi
    have hi0 := congrArg (·[i]) hm
    simp only [BitVec.getElem_and, BitVec.getElem_zero] at hi0
    simp only [h', BitVec.getElem_and, BitVec.getElem_or]
    rw [Bool.and_or_distrib_right, hi0, Bool.or_false]
  exact ⟨h19, hdisj 0x00200000#32 (by decide), hdisj 0x00800000#32 (by decide)⟩

public theorem bv32_and_garb_red_eq_zero {hdr : BitVec 32}
    (h : (hdr &&& 0x00480000#32) = 0#32) : (hdr &&& 0x00080000#32) = 0#32 := by
  ext i hi
  have hi0 := congrArg (·[i]) h
  simp only [BitVec.getElem_and, BitVec.getElem_zero] at hi0 ⊢
  by_cases h19 : i = 19
  · subst h19
    have h48 : (0x00480000#32 : BitVec 32).toNat.testBit 19 = true := by decide
    have h08 : (0x00080000#32 : BitVec 32).toNat.testBit 19 = true := by decide
    rw [BitVec.getElem_eq_testBit_toNat, BitVec.getElem_eq_testBit_toNat, h48, Bool.and_true]
      at hi0
    rw [BitVec.getElem_eq_testBit_toNat, BitVec.getElem_eq_testBit_toNat, h08, Bool.and_true]
    exact hi0
  · have hz : (0x00080000#32 : BitVec 32)[i] = false := by
      have hmask : (0x00080000#32).toNat = 2 ^ 19 := by decide
      rw [BitVec.getElem_eq_testBit_toNat, hmask, Nat.testBit_two_pow]; simp [Ne.symm h19]
    rw [hz, Bool.and_false]

/-! ## 4. `BitVec 8` Sign-Extension Helpers (`values` domain `{0, 1, 0xFF}`) -/

public theorem bv8_sext32_sgt0_iff {b : BitVec 8} (hb : b = 0#8 ∨ b = 1#8 ∨ b = 0xFF#8) :
    ((0#32 : BitVec 32).slt (b.signExtend 32) = true) ↔ b = 1#8 := by
  rcases hb with rfl | rfl | rfl <;> decide

public theorem bv8_sext32_slt0_iff {b : BitVec 8} (hb : b = 0#8 ∨ b = 1#8 ∨ b = 0xFF#8) :
    ((b.signExtend 32).slt 0#32 = true) ↔ b = 0xFF#8 := by
  rcases hb with rfl | rfl | rfl <;> decide

public theorem bv8_sext32_sge0_iff {b : BitVec 8} (hb : b = 0#8 ∨ b = 1#8 ∨ b = 0xFF#8) :
    ((b.signExtend 32).slt 0#32 = false) ↔ (b = 0#8 ∨ b = 1#8) := by
  rcases hb with rfl | rfl | rfl <;> decide

public theorem bv8_sext32_eq0_iff {b : BitVec 8} (hb : b = 0#8 ∨ b = 1#8 ∨ b = 0xFF#8) :
    b.signExtend 32 = 0#32 ↔ b = 0#8 := by
  rcases hb with rfl | rfl | rfl <;> decide

public theorem bv8_sext32_eq0_iff_all : ∀ x : BitVec 8, x.signExtend 32 = 0#32 ↔ x = 0#8 := by
  decide

public theorem bv8_sext32_eq0_of_eq0 {x : BitVec 8} (h : x.signExtend 32 = 0#32) : x = 0#8 :=
  (bv8_sext32_eq0_iff_all x).mp h

public theorem bv8_dom_neg_of_not_pos_ne0 {b : BitVec 8} (hb : b = 0#8 ∨ b = 1#8 ∨ b = 0xFF#8)
    (hnp : ¬ ((0#32 : BitVec 32).slt (b.signExtend 32) = true))
    (hnz : b.signExtend 32 ≠ 0#32) : b = 0xFF#8 := by
  rcases hb with rfl | rfl | rfl
  · exact absurd rfl hnz
  · exact absurd (by decide) hnp
  · rfl

public theorem bv8_dom_zero_of_not_pos_neg {b : BitVec 8} (hb : b = 0#8 ∨ b = 1#8 ∨ b = 0xFF#8)
    (hnp : ¬ ((0#32 : BitVec 32).slt (b.signExtend 32) = true))
    (hnn : ¬ ((b.signExtend 32).slt 0#32 = true)) : b = 0#8 := by
  rcases hb with rfl | rfl | rfl
  · rfl
  · exact absurd (by decide) hnp
  · exact absurd (by decide) hnn

end LeanQbe.T.Examples.Kissat.Proofs.Common
