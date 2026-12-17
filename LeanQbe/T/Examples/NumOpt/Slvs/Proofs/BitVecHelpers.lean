/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Shared Pure `BitVec` / `Nat` / `Bool` / `List` Helpers (`NumOpt.Slvs.Proofs.BitVecHelpers`)

Zero-external-dependency bitvector arithmetic, pointer-offset algebra,
flag-bit decoding, and `List.getD`/`List.finRange` lemmas shared across `KrawczykCheck*Wp` and
`Slvs2Check*Wp` (`<= std3`, `0` FrameCalc/C0Grind imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.NumOpt.Slvs.Proofs.BitVecHelpers

/-! ## 1. `BitVec 32` / `BitVec 64` Conversion, Width & Comparison Helpers -/

public theorem bv32_setWidth64_ofNat (n : Nat) (hn : n < 2 ^ 32) :
    (BitVec.ofNat 32 n).setWidth 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  have hn64 : n < 2 ^ 64 := Nat.lt_trans hn (by decide)
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hn64]

public theorem slvsKraw_zext32_64_of_le {n : Nat} (hn : n ≤ 65536) :
    (BitVec.ofNat 32 n).setWidth 64 = BitVec.ofNat 64 n :=
  bv32_setWidth64_ofNat n (Nat.lt_of_le_of_lt hn (by decide))

public theorem slvsKraw_lt_of_mod32_64 {a b : Nat} (hb : b ≤ 65536)
    (h : a < b % 2 ^ 32 % 2 ^ 64) : a < b := by
  have hb32 : b < 2 ^ 32 := Nat.lt_of_le_of_lt hb (by decide)
  have hb64 : b < 2 ^ 64 := Nat.lt_of_le_of_lt hb (by decide)
  rwa [Nat.mod_eq_of_lt hb32, Nat.mod_eq_of_lt hb64] at h

public theorem slvsKraw_eq_of_le_not_mod32_64 {a b : Nat} (hb : b ≤ 65536) (hle : a ≤ b)
    (hnot : ¬(a < b % 2 ^ 32 % 2 ^ 64)) : a = b := by
  have hb32 : b < 2 ^ 32 := Nat.lt_of_le_of_lt hb (by decide)
  have hb64 : b < 2 ^ 64 := Nat.lt_of_le_of_lt hb (by decide)
  rw [Nat.mod_eq_of_lt hb32, Nat.mod_eq_of_lt hb64] at hnot
  exact Nat.le_antisymm hle (Nat.not_lt.mp hnot)

public theorem slvsKraw_bv64_step {g : BitVec 64} {n : Nat} (hlt : g.toNat < n) (hn : n ≤ 65536) :
    (g + 1).toNat = g.toNat + 1 ∧ n - (g + 1).toNat < n - g.toNat ∧ (g + 1).toNat ≤ n := by
  have hg1 : (g + 1).toNat = g.toNat + 1 := by
    rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hlt)
        (Nat.lt_of_le_of_lt hn (by decide)))]
  refine ⟨hg1, ?_, hg1 ▸ Nat.succ_le_of_lt hlt⟩
  rw [hg1]; exact Nat.sub_succ_lt_self n g.toNat hlt

public theorem bv64_setWidth32_eq (c : BitVec 64) :
    BitVec.setWidth 32 c = BitVec.ofNat 32 c.toNat := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]

public theorem bv32_ofNat_eq_zero {n : Nat} (hn : n < 2 ^ 32) (h : BitVec.ofNat 32 n = 0) :
    n = 0 := by
  have h2 := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at h2; exact h2

public theorem bv64_ofNat_eq_zero {n : Nat} (hn : n < 2 ^ 64) (h : BitVec.ofNat 64 n = 0) :
    n = 0 := by
  have h2 := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at h2; exact h2

public theorem bv32_ofNat_ne_max {c : Nat} (hc : c < 2048) :
    BitVec.ofNat 32 c ≠ 0xFFFFFFFF#32 := by
  intro h; have h2 := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hc (by decide))] at h2
  exact Nat.ne_of_lt (Nat.lt_trans hc (by decide : 2048 < 4294967295)) h2

public theorem bv64_add1_toNat {x : BitVec 64} (hx : x.toNat + 1 < 2 ^ 64) :
    (x + 1).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hx]

public theorem dof_bv_eq {nVars mEqs : Nat} (hNv : nVars < 2 ^ 32) (hMe : mEqs ≤ nVars) :
    (BitVec.ofNat 32 nVars).setWidth 64 - (BitVec.ofNat 32 mEqs).setWidth 64 =
      BitVec.ofNat 64 (nVars - mEqs) := by
  have hMe32 : mEqs < 2 ^ 32 := Nat.lt_of_le_of_lt hMe hNv
  have hNv64 : nVars < 2 ^ 64 := Nat.lt_trans hNv (by decide)
  have hMe64 : mEqs < 2 ^ 64 := Nat.lt_trans hMe32 (by decide)
  have hSub64 : nVars - mEqs < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hNv64
  rw [bv32_setWidth64_ofNat nVars hNv, bv32_setWidth64_ofNat mEqs hMe32]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by
        rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hMe64, Nat.mod_eq_of_lt hNv64]; exact hMe),
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hNv64, Nat.mod_eq_of_lt hMe64, Nat.mod_eq_of_lt hSub64]

public theorem bv64_sle_eq_not_slt (a b : BitVec 64) : a.sle b = !b.slt a := by
  cases h : a.sle b
  · have hlt : b.toInt < a.toInt :=
      Int.lt_of_not_ge fun hle =>
        Bool.false_ne_true (h.symm.trans (BitVec.sle_iff_toInt_le.mpr hle))
    simp [BitVec.slt_iff_toInt_lt.mpr hlt]
  · have hle := BitVec.sle_iff_toInt_le.mp h
    have hnf : b.slt a = false := Bool.eq_false_iff.mpr fun hlt =>
      Int.not_lt.mpr hle (BitVec.slt_iff_toInt_lt.mp hlt)
    simp [hnf]

public theorem slvs_bv64_abs_toNat (x : BitVec 64) (_hx : x.toInt.natAbs < 2 ^ 63) :
    (if x.toInt < 0 then 0#64 - x else x).toNat = x.toInt.natAbs := by
  have h263 : (2 ^ 63 : Nat) = 9223372036854775808 := by decide
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  have hxt := BitVec.toInt_eq_toNat_cond x
  have hlt := x.isLt
  by_cases hneg : x.toInt < 0
  · rw [ite_eq_left hneg, BitVec.zero_sub, BitVec.toNat_neg]
    have hpos : 0 < x.toNat := by split at hxt <;> grind
    rw [Nat.mod_eq_of_lt (by grind)]; split at hxt <;> grind
  · rw [ite_eq_right hneg]; split at hxt <;> grind

/-! ## 2. Bitwise Masks, Shifts & IEEE-754 Bit Packing -/

public theorem slvs_bv64_ushr_toNat (x s : BitVec 64) :
    (x >>> s).toNat = x.toNat / 2 ^ s.toNat := by
  rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem slvs_bv64_pow2_sub1_mask {s : BitVec 64} (hs : s.toNat < 64) :
    ((1#64 <<< s) - 1#64).toNat = 2 ^ s.toNat - 1 := by
  have hpow : 2 ^ s.toNat < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hs
  have hpos : 1 ≤ 2 ^ s.toNat := Nat.two_pow_pos s.toNat
  have hsh : (1#64 <<< s).toNat = 2 ^ s.toNat := by
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt hpow]
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hsh]; exact hpos), hsh]; rfl

public theorem slvs_bv64_and_mask_toNat (x : BitVec 64) {s : BitVec 64} (hs : s.toNat < 64) :
    (x &&& ((1#64 <<< s) - 1#64)).toNat = x.toNat % 2 ^ s.toNat := by
  rw [BitVec.toNat_and, slvs_bv64_pow2_sub1_mask hs, Nat.and_two_pow_sub_one_eq_mod]

public theorem nat_mod_2p64_mod_64 (n : Nat) : (n % 18446744073709551616) % 64 = n % 64 :=
  Nat.mod_mod_of_dvd n (by decide)

public theorem nat_ushr_mod_2p64 (a b : Nat) :
    ((a % 18446744073709551616) >>> b) % 18446744073709551616 =
      (a % 18446744073709551616) >>> b := by
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ (by decide)))

public theorem slvs_bits_or_shift52 {bexp sig : Nat}
    (_hbLo : 1 ≤ bexp) (hbHi : bexp ≤ 2046)
    (hsLo : 2 ^ 52 ≤ sig) (hsHi : sig < 2 ^ 53) :
    ((BitVec.ofNat 64 bexp <<< (52#64 : BitVec 64)) |||
      (BitVec.ofNat 64 sig &&& 0xFFFFFFFFFFFFF#64)) =
      BitVec.ofNat 64 (bexp * 2 ^ 52 + (sig - 2 ^ 52)) := by
  have h252 : (2 ^ 52 : Nat) = 4503599627370496 := by decide
  have h253 : (2 ^ 53 : Nat) = 9007199254740992 := by decide
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft,
    BitVec.toNat_and,
    show (0xFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 52 - 1 by decide,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 52 < 2 ^ 64 by decide),
    Nat.mod_eq_of_lt (show bexp < 2 ^ 64 by grind),
    Nat.mod_eq_of_lt (show sig < 2 ^ 64 by grind),
    Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (show bexp * 2 ^ 52 < 2 ^ 64 by grind),
    Nat.mod_eq_of_lt (show bexp * 2 ^ 52 + (sig - 2 ^ 52) < 2 ^ 64 by grind),
    Nat.and_two_pow_sub_one_eq_mod, show sig % 2 ^ 52 = sig - 2 ^ 52 by grind]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or]
  by_cases hi : i < 52
  · have h52 : 2 ^ 52 = 2 ^ (52 - i) * 2 ^ i := by rw [← Nat.pow_add]; congr 1; grind
    have hsplit : bexp * 2 ^ 52 = (bexp * 2 ^ (52 - i)) * 2 ^ i := by rw [h52, Nat.mul_assoc]
    have hev : 2 ∣ 2 ^ (52 - i) := by
      rw [show 52 - i = (51 - i) + 1 by grind, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
    have hdiv2 : 2 ∣ bexp * 2 ^ (52 - i) := Nat.dvd_mul_left_of_dvd hev bexp
    obtain ⟨q, hq⟩ := hdiv2
    have h0 : (bexp * 2 ^ 52).testBit i = false := by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      rw [hsplit, Nat.mul_div_cancel _ (Nat.two_pow_pos i), hq, Nat.and_comm 1,
        Nat.and_one_is_mod, Nat.mul_mod_right]; rfl
    rw [h0, Bool.false_or]
    have hadd : (bexp * 2 ^ 52 + (sig - 2 ^ 52)).testBit i = (sig - 2 ^ 52).testBit i := by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      rw [hsplit, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i), hq,
        Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod]
      rw [Nat.add_mul_mod_self_left]
    exact hadd.symm
  · have hlt : sig - 2 ^ 52 < 2 ^ i :=
      Nat.lt_of_lt_of_le (show sig - 2 ^ 52 < 2 ^ 52 by grind)
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi))
    rw [Nat.testBit_lt_two_pow hlt, Bool.or_false]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hp : 2 ^ i = 2 ^ 52 * 2 ^ (i - 52) := by rw [← Nat.pow_add]; congr 1; grind
    have hdiv : (bexp * 2 ^ 52 + (sig - 2 ^ 52)) / 2 ^ i = (bexp * 2 ^ 52) / 2 ^ i := by
      rw [hp, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
        Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos 52),
        Nat.div_eq_of_lt (show sig - 2 ^ 52 < 2 ^ 52 by grind), Nat.zero_add,
        Nat.mul_div_cancel _ (Nat.two_pow_pos 52)]
    rw [hdiv]

/-! ## 3. Pointer-Offset & Stride-16/8/4 `BitVec 64` Algebra -/

public theorem mul16_0 : (0 : BitVec 64) * 16 = 0#64 := rfl
public theorem mul16_1 : (1 : BitVec 64) * 16 = 16#64 := rfl
public theorem mul16_2 : (2 : BitVec 64) * 16 = 32#64 := rfl
public theorem mul16_3 : (3 : BitVec 64) * 16 = 48#64 := rfl
public theorem mul16_4 : (4 : BitVec 64) * 16 = 64#64 := rfl
public theorem mul16_5 : (5 : BitVec 64) * 16 = 80#64 := rfl
public theorem mul16_6 : (6 : BitVec 64) * 16 = 96#64 := rfl

public theorem bv_add_ofNat_eq (p : BitVec 64) (a b : Nat) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

public theorem bv64_mul16_comm (k : Nat) :
    BitVec.ofNat 64 k * 16 = BitVec.ofNat 64 (16 * k) := by
  rw [show (16 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_mul, Nat.mul_comm]

public theorem bv64_add_ofNat_mul16 (p : BitVec 64) (k : Nat) :
    p + BitVec.ofNat 64 k * 16 = p + BitVec.ofNat 64 (16 * k) := by
  rw [bv64_mul16_comm]

private theorem bv64_eq_ofNat (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt])

public theorem bv64_add_idx_mul16 (p idx : BitVec 64) :
    p + idx * 16 = p + BitVec.ofNat 64 (16 * idx.toNat) := by
  conv => lhs; rw [bv64_eq_ofNat idx]
  rw [bv64_mul16_comm]

public theorem bv64_add_mul16_eq (p : BitVec 64) (a b c : Nat) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b + BitVec.ofNat 64 c * 16#64 =
      p + BitVec.ofNat 64 (a + b) + BitVec.ofNat 64 (16 * c) := by
  rw [BitVec.add_assoc p (BitVec.ofNat 64 a) (BitVec.ofNat 64 b), ← BitVec.ofNat_add,
    show (16#64 : BitVec 64) = 16 from rfl, bv64_mul16_comm]

public theorem bv64_res_ptr_eq (p : BitVec 64) (a b n : Nat) (r : BitVec 64) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b + BitVec.ofNat 64 n * 16#64 + r * 16#64 =
      p + BitVec.ofNat 64 (a + b + 16 * n) + BitVec.ofNat 64 (16 * r.toNat) := by
  conv => lhs; rw [bv64_add_mul16_eq, BitVec.add_assoc p, ← BitVec.ofNat_add,
    show (16#64 : BitVec 64) = 16 from rfl, bv64_eq_ofNat r, bv64_mul16_comm]

public theorem bv64_const_off (nn a : Nat) :
    64#64 + 16#64 * BitVec.ofNat 64 nn + 8#64 * BitVec.ofNat 64 a =
      BitVec.ofNat 64 (8 * (8 + 2 * nn + a)) := by
  rw [show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl,
    show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
    show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
    ← BitVec.ofNat_mul, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  congr 1
  rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc 8 2 nn]

public theorem bv64_eq_root_off (nn nc : Nat) (r : BitVec 64) :
    64#64 + 16#64 * BitVec.ofNat 64 nn + 8#64 * BitVec.ofNat 64 nc + 4#64 * r =
      BitVec.ofNat 64 (8 * (8 + 2 * nn + nc) + 4 * r.toNat) := by
  conv => lhs; rw [bv64_const_off, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl,
    bv64_eq_ofNat r, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]

public theorem bv64_free_off (nn nc al8 : Nat) (col : BitVec 64) :
    64#64 + 16#64 * BitVec.ofNat 64 nn + 8#64 * BitVec.ofNat 64 nc +
      BitVec.ofNat 64 (al8 * 8) + 4#64 * col =
      BitVec.ofNat 64 (8 * (8 + 2 * nn + nc + al8) + 4 * col.toNat) := by
  conv => lhs; rw [bv64_const_off, ← BitVec.ofNat_add,
    show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl,
    bv64_eq_ofNat col, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  congr 1; rw [Nat.mul_add 8 _ al8, Nat.mul_comm al8 8]

public theorem bv64_xstar_off (nn nc al8 a : Nat) :
    64#64 + 16#64 * BitVec.ofNat 64 nn + 8#64 * BitVec.ofNat 64 nc +
      2#64 * BitVec.ofNat 64 (al8 * 8) + 8#64 * BitVec.ofNat 64 a =
      BitVec.ofNat 64 (8 * (8 + 2 * nn + nc + 2 * al8 + a)) := by
  rw [bv64_const_off, show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
    show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
    ← BitVec.ofNat_mul, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  congr 1
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm al8 8, ← Nat.mul_assoc 2 8 al8,
    show 2 * 8 = 8 * 2 from rfl, Nat.mul_assoc 8 2 al8]
  simp only [← Nat.mul_add]

public theorem bv64_brad_off_nat (nn nc al8 nv c : Nat) :
    64#64 + 16#64 * BitVec.ofNat 64 nn + 8#64 * BitVec.ofNat 64 nc +
      2#64 * BitVec.ofNat 64 (al8 * 8) + 8#64 * BitVec.ofNat 64 nv + 8#64 * BitVec.ofNat 64 c =
      BitVec.ofNat 64 (8 * (8 + 2 * nn + nc + 2 * al8 + nv + c)) := by
  rw [bv64_xstar_off, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
    ← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← Nat.mul_add]

public theorem bv64_brad_off_bv (nn nc al8 nv : Nat) (idx : BitVec 64) :
    64#64 + 16#64 * BitVec.ofNat 64 nn + 8#64 * BitVec.ofNat 64 nc +
      2#64 * BitVec.ofNat 64 (al8 * 8) + 8#64 * BitVec.ofNat 64 nv + 8#64 * idx =
      BitVec.ofNat 64 (8 * (8 + 2 * nn + nc + 2 * al8 + nv + idx.toNat)) := by
  conv => lhs; rw [bv64_eq_ofNat idx, bv64_brad_off_nat]

public theorem bv64_xrad_off (nn nc al8 nv me rm a : Nat) :
    64#64 + 16#64 * BitVec.ofNat 64 nn + 8#64 * BitVec.ofNat 64 nc +
      2#64 * BitVec.ofNat 64 (al8 * 8) + 8#64 * BitVec.ofNat 64 nv +
      8#64 * BitVec.ofNat 64 me + BitVec.ofNat 64 (8 * rm) + 8#64 * BitVec.ofNat 64 a =
      BitVec.ofNat 64 (8 * (8 + 2 * nn + nc + 2 * al8 + nv + me + rm + a)) := by
  rw [bv64_brad_off_nat, ← BitVec.ofNat_add, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
    ← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← Nat.mul_add, ← Nat.mul_add]

public theorem bv64_rmat_off (nn nc al8 nv me : Nat) (row k : BitVec 64) :
    64#64 + 16#64 * BitVec.ofNat 64 nn + 8#64 * BitVec.ofNat 64 nc +
      2#64 * BitVec.ofNat 64 (al8 * 8) + 8#64 * BitVec.ofNat 64 nv +
      8#64 * BitVec.ofNat 64 me + 8#64 * (row * BitVec.ofNat 64 me + k) =
      BitVec.ofNat 64 (8 * (8 + 2 * nn + nc + 2 * al8 + nv + me +
        (row.toNat * me + k.toNat))) := by
  conv => lhs; rw [bv64_brad_off_nat, bv64_eq_ofNat row, bv64_eq_ofNat k,
    ← BitVec.ofNat_mul, ← BitVec.ofNat_add, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
    ← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← Nat.mul_add]

public theorem bv64_guard_off0 (nn nc al8 nv me : Nat) :
    (64 : BitVec 64) + 16 * BitVec.ofNat 64 nn + 8 * BitVec.ofNat 64 nc +
      2 * BitVec.ofNat 64 (al8 * 8) + 8 * BitVec.ofNat 64 nv + 8 * BitVec.ofNat 64 me =
      BitVec.ofNat 64 (8 * (8 + 2 * nn + nc + 2 * al8 + nv + me)) :=
  bv64_brad_off_nat nn nc al8 nv me

public theorem bv64_guard_off1 (nn nc al8 nv me : Nat) :
    (64 : BitVec 64) + 16 * BitVec.ofNat 64 nn + 8 * BitVec.ofNat 64 nc +
      2 * BitVec.ofNat 64 (al8 * 8) + 8 * BitVec.ofNat 64 nv + 8 * BitVec.ofNat 64 me +
      8 * BitVec.ofNat 64 me * BitVec.ofNat 64 me =
      BitVec.ofNat 64 (8 * (8 + 2 * nn + nc + 2 * al8 + nv + me + me * me)) := by
  rw [bv64_guard_off0, show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
    ← BitVec.ofNat_mul, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, Nat.mul_assoc 8 me me,
    ← Nat.mul_add]

public theorem bv64_guard_idx (w0 nv : Nat) (g : BitVec 64) :
    BitVec.ofNat 64 (8 * w0) + 8#64 * BitVec.ofNat 64 nv + 4#64 * g =
      BitVec.ofNat 64 (8 * (w0 + nv) + 4 * g.toNat) := by
  conv => lhs; rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
    show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl,
    bv64_eq_ofNat g, ← BitVec.ofNat_mul, ← BitVec.ofNat_mul,
    ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← Nat.mul_add]

public theorem bv64_rmat_bytes (m : Nat) :
    (8 : BitVec 64) * BitVec.ofNat 64 m * BitVec.ofNat 64 m = BitVec.ofNat 64 (8 * m * m) := by
  rw [show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_mul, ← BitVec.ofNat_mul]

public theorem bv64_mul8_mm (m : Nat) :
    (8#64 * BitVec.ofNat 64 m) * BitVec.ofNat 64 m = BitVec.ofNat 64 (8 * (m * m)) := by
  rw [show (8#64 : BitVec 64) = 8 from rfl, bv64_rmat_bytes, Nat.mul_assoc]

public theorem bv64_node_offs (i : BitVec 64) (hi : i.toNat < 65536) :
    (64#64 + 16#64 * i).toNat = 8 * 8 + 4 * (4 * i.toNat) ∧
    (64#64 + 16#64 * i + 4#64).toNat = 8 * 8 + 4 * (4 * i.toNat + 1) ∧
    (64#64 + 16#64 * i + 8#64).toNat = 8 * 8 + 4 * (4 * i.toNat + 2) ∧
    (64#64 + 16#64 * i + 12#64).toNat = 8 * 8 + 4 * (4 * i.toNat + 3) := by
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  have h0 : (64#64 + 16#64 * i).toNat = 8 * 8 + 4 * (4 * i.toNat) := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, show (64#64 : BitVec 64).toNat = 64 from rfl,
      show (16#64 : BitVec 64).toNat = 16 from rfl,
      Nat.mod_eq_of_lt (by grind), Nat.mod_eq_of_lt (by grind)]; grind
  refine ⟨h0, ?_, ?_, ?_⟩
  · rw [BitVec.toNat_add, h0, show (4#64 : BitVec 64).toNat = 4 from rfl,
      Nat.mod_eq_of_lt (by grind)]; grind
  · rw [BitVec.toNat_add, h0, show (8#64 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by grind)]; grind
  · rw [BitVec.toNat_add, h0, show (12#64 : BitVec 64).toNat = 12 from rfl,
      Nat.mod_eq_of_lt (by grind)]; grind

public theorem bv64_const_idx_eq {nNodes : Nat} {k : BitVec 64}
    (hN : nNodes ≤ 65536) (hk : k.toNat < 65536) :
    (64 + 16 % 2 ^ 64 * (nNodes % 2 ^ 64) + 8 % 2 ^ 64 * k.toNat) % 2 ^ 64 / 8 =
      8 + 2 * nNodes + k.toNat := by
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  rw [Nat.mod_eq_of_lt (by decide : 16 < 2 ^ 64), Nat.mod_eq_of_lt (by grind : nNodes < 2 ^ 64),
    Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64), Nat.mod_eq_of_lt (by grind)]; grind

public theorem bv64_eqRoot_off_eq {nNodes nConsts : Nat} {r : BitVec 64}
    (hN : nNodes ≤ 65536) (hC : nConsts ≤ 65536) (hr : r.toNat < 2048) :
    (64#64 + 16#64 * BitVec.ofNat 64 nNodes + 8#64 * BitVec.ofNat 64 nConsts + 4#64 * r).toNat =
      8 * (8 + 2 * nNodes + nConsts) + 4 * r.toNat := by
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  rw [bv64_eq_root_off, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by grind)]

public theorem bv64_guard_ptr_eq (inPtr : BitVec 64) {wG nVars : Nat} {g : BitVec 64}
    (hnv : nVars ≤ wG) (_hwG : wG < 2 ^ 56) (_hg : g.toNat < 2048) :
    inPtr + (BitVec.ofNat 64 (8 * (wG - nVars)) + 8#64 * BitVec.ofNat 64 nVars + 4#64 * g) +
      0#64 * 4#64 = inPtr + BitVec.ofNat 64 (8 * wG + 4 * g.toNat) := by
  rw [show (0#64 : BitVec 64) * 4#64 = 0#64 by decide, BitVec.add_zero]
  congr 1; rw [bv64_guard_idx]; congr 1; rw [Nat.sub_add_cancel hnv]

/-! ## 4. Flag-Bit, `Bool`-Flag, Opcode & `List`/`Nat` Helpers -/

public theorem bv64_and_not3_eq_zero_iff (flags : BitVec 64) :
    (flags &&& ~~~3#64 = 0#64) ↔ flags.toNat < 4 := by
  have hsh : (flags &&& ~~~3#64) = (flags >>> (2 : Nat)) <<< (2 : Nat) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, hi]
    by_cases h2 : i < 2
    · have : i = 0 ∨ i = 1 := by grind
      rcases this with rfl | rfl
      · simp [BitVec.getLsbD]
      · simp [BitVec.getLsbD, show Nat.testBit 3 1 = true by decide]
    · have h3 : (3#64 : BitVec 64).getLsbD i = false := by
        have hlt : 3 < 2 ^ i :=
          Nat.lt_of_lt_of_le (by decide : 3 < 2 ^ 2)
            (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt h2))
        simp [BitVec.getLsbD, show (3#64 : BitVec 64).toNat = 3 from rfl,
          Nat.testBit_lt_two_pow hlt]
      simp only [h3, h2, decide_false, decide_true, Bool.not_false, Bool.and_true, Bool.true_and]
      congr 1; grind
  have htn : (flags &&& ~~~3#64).toNat = (flags.toNat / 4) * 4 := by
    rw [hsh, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 2 = 4 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ 4) flags.isLt)]
  constructor
  · intro h; have h0 := congrArg BitVec.toNat h; rw [htn] at h0
    change (flags.toNat / 4) * 4 = 0 at h0; grind
  · intro h; apply BitVec.eq_of_toNat_eq; rw [htn]
    change (flags.toNat / 4) * 4 = 0; rw [Nat.div_eq_of_lt h]

public theorem bv64_and1_ne_zero_iff (flags : BitVec 64) :
    (flags &&& 1#64 ≠ 0#64) ↔ flags.toNat % 2 = 1 := by
  have h1 : (flags &&& 1#64).toNat = flags.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
  constructor
  · intro hne
    have : (flags &&& 1#64).toNat ≠ 0 := fun h0 => hne (BitVec.eq_of_toNat_eq h0)
    grind
  · intro hmod heq
    have := congrArg BitVec.toNat heq
    change (flags &&& 1#64).toNat = 0 at this; grind

public theorem bv64_and1_odd {k : BitVec 64} (hne : k &&& 1#64 ≠ 0#64) : k.toNat % 2 = 1 :=
  (bv64_and1_ne_zero_iff k).mp hne

public theorem bv64_and1_even {k : BitVec 64} (heq : k &&& 1#64 = 0#64) : k.toNat % 2 = 0 := by
  have h := congrArg BitVec.toNat heq
  rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod] at h
  exact h

public theorem bv64_and2_ne_zero_iff (flags : BitVec 64) :
    (flags &&& 2#64 ≠ 0#64) ↔ (flags.toNat / 2) % 2 = 1 := by
  have h2 : (flags &&& 2#64).toNat = ((flags.toNat / 2) % 2) * 2 := by
    have htest : (flags &&& 2#64) = ((flags >>> (1 : Nat)) &&& 1#64) <<< (1 : Nat) := by
      apply BitVec.eq_of_getLsbD_eq; intro i _
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
      cases i with
      | zero => simp [BitVec.getLsbD]
      | succ j =>
        cases j with
        | zero => simp [BitVec.getLsbD, show Nat.testBit 2 1 = true by decide]
        | succ k =>
          have hlt2 : 2 < 2 ^ (k + 2) :=
            Nat.lt_of_lt_of_le (by decide : 2 < 2 ^ 2)
              (Nat.pow_le_pow_right (by decide) (Nat.le_add_left 2 k))
          have hlt1 : 1 < 2 ^ (k + 1) :=
            Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
              (Nat.pow_le_pow_right (by decide) (Nat.le_add_left 1 k))
          simp [BitVec.getLsbD, show (2#64 : BitVec 64).toNat = 2 from rfl,
            show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.testBit_lt_two_pow hlt2, Nat.testBit_lt_two_pow hlt1]
    rw [htest, BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq]
    have hlt : (flags.toNat / 2 ^ 1) % 2 ^ 1 * 2 ^ 1 < 2 ^ 64 := by
      have : (flags.toNat / 2 ^ 1) % 2 ^ 1 < 2 := Nat.mod_lt _ (by decide)
      have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
      grind
    rw [Nat.mod_eq_of_lt hlt]
  constructor
  · intro hne
    have : (flags &&& 2#64).toNat ≠ 0 := fun h0 => hne (BitVec.eq_of_toNat_eq h0)
    grind
  · intro hmod heq
    have := congrArg BitVec.toNat heq
    change (flags &&& 2#64).toNat = 0 at this; grind

private theorem lt4_cases {f : Nat} (hf : f < 4) : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 := by
  match f with
  | 0 => exact .inl rfl
  | 1 => exact .inr (.inl rfl)
  | 2 => exact .inr (.inr (.inl rfl))
  | 3 => exact .inr (.inr (.inr rfl))
  | n + 4 => exact absurd hf (Nat.not_lt_of_ge (Nat.le_add_left 4 n))

public theorem flags_bit1_eq_zero {f : Nat} (hf : f < 4) :
    (BitVec.ofNat 64 f &&& 1#64 = 0) ↔ (f % 2 == 1) = false := by
  rcases lt4_cases hf with rfl | rfl | rfl | rfl <;> decide

public theorem flags_bit1_ne_zero {f : Nat} (hf : f < 4)
    (hne : BitVec.ofNat 64 f &&& 1#64 ≠ 0) : (f % 2 == 1) = true := by
  rcases lt4_cases hf with rfl | rfl | rfl | rfl
  · exact absurd rfl hne
  · rfl
  · exact absurd rfl hne
  · rfl

public theorem flags_bit2_eq_zero {f : Nat} (hf : f < 4) :
    (BitVec.ofNat 64 f &&& 2#64 = 0) ↔ (f / 2 % 2 == 1) = false := by
  rcases lt4_cases hf with rfl | rfl | rfl | rfl <;> decide

public theorem flags_bit2_ne_zero {f : Nat} (hf : f < 4)
    (hne : BitVec.ofNat 64 f &&& 2#64 ≠ 0) : (f / 2 % 2 == 1) = true := by
  rcases lt4_cases hf with rfl | rfl | rfl | rfl
  · exact absurd rfl hne
  · exact absurd rfl hne
  · rfl
  · rfl

public theorem flag_bit1_resOnly {fl : Nat} (hfl : fl < 4) :
    ((BitVec.ofNat 32 fl).setWidth 64 &&& 1#64 ≠ 0 →
      (1 : BitVec 64) = if (fl % 2 == 1) = true then 1#64 else 0#64) ∧
    ((BitVec.ofNat 32 fl).setWidth 64 &&& 1#64 = 0 →
      (0 : BitVec 64) = if (fl % 2 == 1) = true then 1#64 else 0#64) := by
  rw [bv32_setWidth64_ofNat fl (Nat.lt_trans hfl (by decide))]
  rcases lt4_cases hfl with rfl | rfl | rfl | rfl <;>
    exact ⟨fun h => by revert h; decide, fun h => by revert h; decide⟩

public theorem flag_bit2_boxGdt {fl : Nat} (hfl : fl < 4) :
    ((BitVec.ofNat 32 fl).setWidth 64 &&& 2#64 ≠ 0 →
      (1 : BitVec 64) = if (fl / 2 % 2 == 1) = true then 1#64 else 0#64) ∧
    ((BitVec.ofNat 32 fl).setWidth 64 &&& 2#64 = 0 →
      (0 : BitVec 64) = if (fl / 2 % 2 == 1) = true then 1#64 else 0#64) := by
  rw [bv32_setWidth64_ofNat fl (Nat.lt_trans hfl (by decide))]
  rcases lt4_cases hfl with rfl | rfl | rfl | rfl <;>
    exact ⟨fun h => by revert h; decide, fun h => by revert h; decide⟩

public theorem bool_of_flagBV_ne {b : Bool}
    (hne : (if b = true then 1#64 else 0#64) ≠ 0#64) : b = true := by
  cases b
  · exact absurd rfl hne
  · rfl

public theorem bool_of_flagBV_eq {b : Bool}
    (hz : (if b = true then 1#64 else 0#64) = 0#64) : b = false := by
  cases b
  · rfl
  · exact absurd hz (by decide)

public theorem slvs_node_op_eq_8 {u : Nat} (hle : u ≤ 8)
    (h0 : BitVec.ofNat 32 u ≠ BitVec.ofNat 32 0) (h1 : BitVec.ofNat 32 u ≠ BitVec.ofNat 32 1)
    (h2 : BitVec.ofNat 32 u ≠ BitVec.ofNat 32 2) (h3 : BitVec.ofNat 32 u ≠ BitVec.ofNat 32 3)
    (h4 : BitVec.ofNat 32 u ≠ BitVec.ofNat 32 4) (h5 : BitVec.ofNat 32 u ≠ BitVec.ofNat 32 5)
    (h6 : BitVec.ofNat 32 u ≠ BitVec.ofNat 32 6) (h7 : BitVec.ofNat 32 u ≠ BitVec.ofNat 32 7) :
    BitVec.ofNat 32 u = BitVec.ofNat 32 8 := by
  match u with
  | 0 => exact absurd rfl h0
  | 1 => exact absurd rfl h1
  | 2 => exact absurd rfl h2
  | 3 => exact absurd rfl h3
  | 4 => exact absurd rfl h4
  | 5 => exact absurd rfl h5
  | 6 => exact absurd rfl h6
  | 7 => exact absurd rfl h7
  | 8 => rfl
  | n + 9 => exact absurd hle (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (by decide : 8 < 9)
    (Nat.le_add_left 9 n)))

public theorem slvs_node_op_trig_cases {u : Nat} (hle : u ≤ 12)
    (h0 : BitVec.ofNat 32 u ≠ BitVec.ofNat 32 0) (h1 : BitVec.ofNat 32 u ≠ BitVec.ofNat 32 1)
    (h2 : BitVec.ofNat 32 u ≠ BitVec.ofNat 32 2) (h3 : BitVec.ofNat 32 u ≠ BitVec.ofNat 32 3)
    (h4 : BitVec.ofNat 32 u ≠ BitVec.ofNat 32 4) (h5 : BitVec.ofNat 32 u ≠ BitVec.ofNat 32 5)
    (h6 : BitVec.ofNat 32 u ≠ BitVec.ofNat 32 6) (h7 : BitVec.ofNat 32 u ≠ BitVec.ofNat 32 7)
    (h8 : BitVec.ofNat 32 u ≠ BitVec.ofNat 32 8) :
    u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 12 := by
  match u with
  | 0 => exact absurd rfl h0
  | 1 => exact absurd rfl h1
  | 2 => exact absurd rfl h2
  | 3 => exact absurd rfl h3
  | 4 => exact absurd rfl h4
  | 5 => exact absurd rfl h5
  | 6 => exact absurd rfl h6
  | 7 => exact absurd rfl h7
  | 8 => exact absurd rfl h8
  | 9 => exact .inl rfl
  | 10 => exact .inr (.inl rfl)
  | 11 => exact .inr (.inr (.inl rfl))
  | 12 => exact .inr (.inr (.inr rfl))
  | n + 13 => exact absurd hle (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (by decide : 12 < 13)
    (Nat.le_add_left 13 n)))

public theorem mat_idx_lt {m r c : Nat} (hr : r < m) (hc : c < m) : r * m + c < m * m := by
  have h1 : (r + 1) * m ≤ m * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hr)
  rw [Nat.add_mul, Nat.one_mul] at h1
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc (r * m)) h1

public theorem allFin_of_forall {n : Nat} (p : Fin n → Bool)
    (h : ∀ i : Fin n, p i = true) : (List.finRange n).all p = true :=
  List.all_eq_true.mpr fun i _ => h i

public theorem getD_set_ne {α : Type} {xs : List α} {i j : Nat} {v d : α} (hne : j ≠ i) :
    (xs.set i v).getD j d = xs.getD j d := by
  by_cases hj : j < xs.length
  · simp [List.getD, hj, List.getElem_set_ne hne.symm]
  · simp [List.getD, hj]

public theorem getD_set_self {α : Type} {xs : List α} {i : Nat} {v d : α} (hi : i < xs.length) :
    (xs.set i v).getD i d = v := by
  simp [List.getD, hi]


namespace Kit

public theorem abs_bv64_clz_props {x : BitVec 64} (hne : x ≠ 0#64) :
    let k := 63 - x.clz.toNat
    x.clz.toNat ≤ 63 ∧ 2 ^ k ≤ x.toNat ∧ x.toNat < 2 ^ (k + 1) := by
  have hxpos : x.toNat ≠ 0 := fun h0 => hne (BitVec.eq_of_toNat_eq h0)
  have hclz : x.clz.toNat = 64 - (x.toNat.log2 + 1) := by
    rw [BitVec.toNat_clz]; simp [hne]
  have hlg : x.toNat.log2 < 64 := (Nat.log2_lt hxpos).mpr x.isLt
  have hkEq : 63 - x.clz.toNat = x.toNat.log2 := by grind
  refine ⟨by grind, ?_, ?_⟩
  · rw [hkEq]; exact (Nat.le_log2 hxpos).mp (Nat.le_refl _)
  · rw [hkEq]; exact (Nat.log2_lt hxpos).mp (Nat.lt_succ_self _)

end Kit

end LeanQbe.T.Examples.NumOpt.Slvs.Proofs.BitVecHelpers
