module

public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.BitVec
public import LeanQbe.T.Logic.LimbGrind

/-!
# `C0Grind` Pure `List.getD` & `BitVec` Lemmas (`Logic.C0GrindLemmas`)

Pure `<= std3` `List.getD` / `BitVec` `[grind hom]` / `[scoped grind =]` bridges and kernel
`getLsbD` / `.toNat` bit-projection theorems split out of `LeanQbe.T.Logic.C0Grind` so proof
modules share a zero-`meta` lemma surface.
-/

set_option autoImplicit false

namespace LeanQbe.T.C0Grind

public section

/-! ## 1. Curated `List.getD` & `BitVec` `grind` Bridges -/

/- Pure `List.getD` read-over-write rules live in `LeanQbe.T.Logic.BitVec`; re-export here for
backward compatibility. -/
export LeanQbe.T (list_getD_set list_getD_set_eq list_getD_set_ne)

theorem list_getD_eq_getElem {α : Type _} {xs : List α} {i : Nat} {d : α}
    (hi : i < xs.length) : xs.getD i d = xs[i]'hi := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem list_getD_of_length_le {α : Type _} {xs : List α} {i : Nat} {d : α}
    (hi : xs.length ≤ i) : xs.getD i d = d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

/- `Init.Grind.Homo.BitVec` registers `sle_eq_decide` / `slt_eq_decide` but omits `ule` / `ult`. -/
attribute [grind hom] BitVec.ult_eq_decide BitVec.ule_eq_decide

attribute [scoped grind =]
  Nat.and_two_pow_sub_one_eq_mod
  LeanQbe.T.bv_toNat_and_two_pow_sub_one
  BitVec.toNat_ofNat BitVec.toNat_setWidth BitVec.truncate_eq_setWidth BitVec.setWidth_setWidth
  BitVec.setWidth_setWidth_of_le BitVec.setWidth_add LeanQbe.T.BvHom.setWidth_sub_of_le
  BitVec.setWidth_neg_of_le BitVec.setWidth_not
  list_getD_eq_getElem list_getD_of_length_le list_getD_set_eq list_getD_set_ne
  List.getElem?_set_self List.getElem?_set_ne Option.getD_some Option.getD_none
  List.getElem?_eq_getElem

attribute [scoped grind hom]
  BitVec.toNat_not BitVec.zeroExtend_eq_setWidth BitVec.truncate_eq_setWidth
  BitVec.extractLsb'_toNat LeanQbe.T.BvHom.extractLsb'_zero_eq_setWidth
  BitVec.toNat_allOnes BitVec.toInt_ofInt BitVec.ofInt_toInt BitVec.setWidth_zero
  Int64.toBitVec_ofBitVec
  UInt8.toBitVec_ofBitVec UInt16.toBitVec_ofBitVec
  UInt32.toBitVec_ofBitVec UInt64.toBitVec_ofBitVec
  UInt8.ofBitVec_toBitVec UInt16.ofBitVec_toBitVec
  UInt32.ofBitVec_toBitVec UInt64.ofBitVec_toBitVec
  USize.toBitVec_ofBitVec

attribute [scoped grind hom_pred] LeanQbe.T.BvHom.usize_toBitVec_size_bounds

/-! ## 2. Pure-Kernel `getLsbD` Helpers for `c0_bv_bit_grind` -/

theorem bv_toNat_lt_of_lt {w : Nat} {x y : BitVec w} (h : x < y) : x.toNat < y.toNat :=
  BitVec.lt_def.mp h

theorem bv_toNat_le_of_le {w : Nat} {x y : BitVec w} (h : x ≤ y) : x.toNat ≤ y.toNat :=
  BitVec.le_def.mp h

theorem bv_toNat_lt_of_ult {w : Nat} {x y : BitVec w} (h : x.ult y = true) : x.toNat < y.toNat :=
  BitVec.ult_iff_toNat_lt.mp h

theorem bv_toNat_le_of_ule {w : Nat} {x y : BitVec w} (h : x.ule y = true) : x.toNat ≤ y.toNat :=
  BitVec.ule_iff_toNat_le.mp h

theorem bv_getLsbD_false_of_toNat_lt_two_pow {w k : Nat} {x : BitVec w}
    (hx : x.toNat < 2 ^ k) (j : Nat) (hj : k ≤ j) : x.getLsbD j = false := by
  rw [BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide : 0 < 2) hj))

theorem bv_getLsbD_false_of_toNat_lt_ble {w B k : Nat} {x : BitVec w}
    (hx : x.toNat < B) (hble : Nat.ble B (2 ^ k) = true) (j : Nat) (hj : k ≤ j) :
    x.getLsbD j = false :=
  bv_getLsbD_false_of_toNat_lt_two_pow
    (Nat.lt_of_lt_of_le hx (Nat.le_of_ble_eq_true hble)) j hj

theorem bv_getLsbD_false_of_toNat_le_ble {w B k : Nat} {x : BitVec w}
    (hx : x.toNat ≤ B) (hble : Nat.ble (B + 1) (2 ^ k) = true) (j : Nat) (hj : k ≤ j) :
    x.getLsbD j = false :=
  bv_getLsbD_false_of_toNat_lt_two_pow
    (Nat.lt_of_le_of_lt hx (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true hble))) j hj

theorem bv_getLsbD_false_of_toNat_le_two_pow_sub_one {w k : Nat} {x : BitVec w}
    (hx : x.toNat ≤ 2 ^ k - 1) (j : Nat) (hj : k ≤ j) : x.getLsbD j = false := by
  have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide : 0 < 2)
  exact bv_getLsbD_false_of_toNat_lt_two_pow (by omega) j hj

theorem bv_getLsbD_lit_zero {w : Nat} {x : BitVec w} (h : x = 0#w) (j : Nat) :
    x.getLsbD j = false := by rw [h, BitVec.getLsbD_zero]

theorem bv_getLsbD_lit_allOnes {w : Nat} {x : BitVec w} (h : x = BitVec.allOnes w) (j : Nat) :
    x.getLsbD j = decide (j < w) := by rw [h, BitVec.getLsbD_allOnes]

theorem bv_getLsbD_lit_bit {w k : Nat} {x : BitVec w}
    (h : x = BitVec.ofNat w (2 ^ k)) (hk : Nat.ble (k + 1) w = true) (j : Nat) :
    x.getLsbD j = decide (j = k) := by
  have hlt : k < w := Nat.lt_of_succ_le (Nat.le_of_ble_eq_true hk)
  rw [h, BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
  by_cases hjk : j = k
  · subst hjk; simp [hlt]
  · simp [hjk, Ne.symm hjk]

theorem bv_getLsbD_lit_low {w len : Nat} {x : BitVec w}
    (h : x = BitVec.ofNat w (2 ^ len - 1)) (hlen : Nat.ble len w = true) (j : Nat) :
    x.getLsbD j = decide (j < len) := by
  have hle : len ≤ w := Nat.le_of_ble_eq_true hlen
  rw [h, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  by_cases hj : j < len
  · simp [hj, Nat.lt_of_lt_of_le hj hle]
  · simp [hj]

theorem bv_getLsbD_lit_range {w lo len : Nat} {x : BitVec w}
    (h : x = BitVec.ofNat w ((2 ^ len - 1) <<< lo)) (hlen : Nat.ble (lo + len) w = true)
    (j : Nat) : x.getLsbD j = decide (lo ≤ j ∧ j < lo + len) := by
  have hle : lo + len ≤ w := Nat.le_of_ble_eq_true hlen
  rw [h, BitVec.getLsbD_ofNat, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
  by_cases hlo : lo ≤ j
  · by_cases hhi : j < lo + len
    · simp [hlo, hhi, Nat.lt_of_lt_of_le hhi hle, show j - lo < len by omega]
    · simp [hlo, hhi, show ¬ (j - lo < len) by omega]
  · simp [hlo]

theorem bv_getLsbD_lit_or {w a b : Nat} {x : BitVec w}
    (h : x = BitVec.ofNat w (a ||| b)) (j : Nat) :
    x.getLsbD j = ((BitVec.ofNat w a).getLsbD j || (BitVec.ofNat w b).getLsbD j) := by
  rw [h, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, Nat.testBit_or]
  by_cases hj : j < w <;> simp [hj]

/-! ## 2b. Pure-Kernel `toNat` Bit-Projection Bridges for `c0_bv_pack` -/

theorem bv_toNat_and_const_eq {w m : Nat} (x : BitVec w) :
    x.toNat &&& m = (x &&& BitVec.ofNat w m).toNat := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_mod_two_pow]
  by_cases hi : i < w
  · simp [hi]
  · have hx : x.toNat.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi)))
    simp [hx]

theorem bv_toNat_mod_two_pow_eq_and {w k : Nat} (x : BitVec w) :
    x.toNat % 2 ^ k = (x &&& BitVec.ofNat w (2 ^ k - 1)).toNat := by
  rw [← Nat.and_two_pow_sub_one_eq_mod, bv_toNat_and_const_eq]

theorem bv_toNat_mod_const_eq_and {w d k : Nat} (x : BitVec w) (hd : d = 2 ^ k) :
    x.toNat % d = (x &&& BitVec.ofNat w (d - 1)).toNat := by
  subst hd; exact bv_toNat_mod_two_pow_eq_and x

theorem bv_toNat_div_two_pow_eq_ushr {w k : Nat} (x : BitVec w) :
    x.toNat / 2 ^ k = (x >>> k).toNat := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem bv_toNat_div_const_eq_ushr {w d k : Nat} (x : BitVec w) (hd : d = 2 ^ k) :
    x.toNat / d = (x >>> k).toNat := by
  subst hd; exact bv_toNat_div_two_pow_eq_ushr x

theorem bv_toNat_eq_setWidth_toNat {w1 w2 : Nat} (x : BitVec w1)
    (h : Nat.ble w1 w2 = true) : x.toNat = (x.setWidth w2).toNat := by
  rw [BitVec.toNat_setWidth]
  exact (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt
    (Nat.pow_le_pow_right (by decide) (Nat.le_of_ble_eq_true h)))).symm

theorem bv_toNat_eq_ofNat_eq {w c : Nat} (x : BitVec w)
    (hc : Nat.ble (c + 1) (2 ^ w) = true) : (x.toNat = c) = (x = BitVec.ofNat w c) := by
  have hlt : c < 2 ^ w := Nat.le_of_ble_eq_true hc
  apply propext
  constructor
  · intro h; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, h]
  · intro h; rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

theorem bv_ofNat_eq_toNat_eq {w c : Nat} (x : BitVec w)
    (hc : Nat.ble (c + 1) (2 ^ w) = true) : (c = x.toNat) = (BitVec.ofNat w c = x) := by
  have hlt : c < 2 ^ w := Nat.le_of_ble_eq_true hc
  apply propext
  constructor
  · intro h; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, h]
  · intro h; rw [← h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

theorem uint8_toNat_eq_toBitVec_toNat (x : UInt8) : x.toNat = x.toBitVec.toNat :=
  (UInt8.toNat_toBitVec x).symm

theorem uint16_toNat_eq_toBitVec_toNat (x : UInt16) : x.toNat = x.toBitVec.toNat :=
  (UInt16.toNat_toBitVec x).symm

theorem uint32_toNat_eq_toBitVec_toNat (x : UInt32) : x.toNat = x.toBitVec.toNat :=
  (UInt32.toNat_toBitVec x).symm

theorem uint64_toNat_eq_toBitVec_toNat (x : UInt64) : x.toNat = x.toBitVec.toNat :=
  (UInt64.toNat_toBitVec x).symm


end

end LeanQbe.T.C0Grind
