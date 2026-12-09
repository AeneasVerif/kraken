/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Codecs.Spec
public import LeanQbe.T.Logic.Mem
import LeanQbe.T.Logic.FrameCalc.Std.BytesBase
import LeanQbe.T.Logic.FrameCalc.Std.Index64

/-!
# Shared Cursor, Slice & Byte-Load Proof Kit (`Codecs.ProofKit`)

Closed `BitVec 64` cursor, loop-variant, modular-subtraction, and `List.take` byte-load lemmas
for `Codecs` WP proofs (`<= std3`), avoiding inline `omega` inside large `sym` proof states.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Codecs.ProofKit

open LeanQbe.T LeanQbe.T.FC

public section

/-! ## 1. Closed `Nat` & `BitVec 64` Loop-Counter / Stride Step Lemmas -/

theorem nat_eq_of_le_not_lt {a b : Nat} (hle : a ≤ b) (hnlt : ¬ a < b) : a = b := by omega

theorem bv64_eq_ofNat_of_lt {n : Nat} (hn : n < 2 ^ 64) {x : BitVec 64} (hx : x.toNat = n) :
    x = BitVec.ofNat 64 n :=
  BitVec.eq_of_toNat_eq (by rw [hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn])

theorem bv64_step1_of_lt {i : BitVec 64} {n : Nat} (hn : n < 2 ^ 64) (hlt : i.toNat < n) :
    (i + 1#64).toNat = i.toNat + 1 ∧ (i + 1#64).toNat ≤ n ∧
    n - (i + 1#64).toNat < n - i.toNat ∧ i + 1#64 = BitVec.ofNat 64 (i.toNat + 1) := by
  have h1 : i.toNat + 1 < 2 ^ 64 := by omega
  have hadd : (i + 1#64).toNat = i.toNat + 1 := Index64.bv64_add1_toNat h1
  exact ⟨hadd, by omega, by omega, bv64_eq_ofNat_of_lt h1 hadd⟩

theorem bv64_step1_bv {i bound : BitVec 64} (hlt : i.toNat < bound.toNat) :
    (i + 1#64).toNat = i.toNat + 1 ∧ (i + 1#64).toNat ≤ bound.toNat ∧
    bound.toNat - (i + 1#64).toNat < bound.toNat - i.toNat ∧
    i + 1#64 = BitVec.ofNat 64 (i.toNat + 1) :=
  bv64_step1_of_lt bound.isLt hlt

theorem bv64_stepK_of_le {i : BitVec 64} {k n : Nat}
    (hn : n < 2 ^ 64) (hle : i.toNat + k ≤ n) (hkPos : 0 < k) :
    (i + BitVec.ofNat 64 k).toNat = i.toNat + k ∧ (i + BitVec.ofNat 64 k).toNat ≤ n ∧
    n - (i + BitVec.ofNat 64 k).toNat < n - i.toNat ∧
    i + BitVec.ofNat 64 k = BitVec.ofNat 64 (i.toNat + k) := by
  have hlt64 : i.toNat + k < 2 ^ 64 := Nat.lt_of_le_of_lt hle hn
  have hadd : (i + BitVec.ofNat 64 k).toNat = i.toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := k) (by omega),
      Nat.mod_eq_of_lt hlt64]
  exact ⟨hadd, by omega, by omega, bv64_eq_ofNat_of_lt hlt64 hadd⟩

theorem bv64_add_const_of_le {a : BitVec 64} {k n : Nat}
    (hle : a.toNat + k ≤ n) (hn : n < 2 ^ 64) :
    (a + BitVec.ofNat 64 k).toNat = a.toNat + k ∧
    a + BitVec.ofNat 64 k = BitVec.ofNat 64 (a.toNat + k) := by
  have hlt : a.toNat + k < 2 ^ 64 := Nat.lt_of_le_of_lt hle hn
  have hadd : (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := k) (by omega),
      Nat.mod_eq_of_lt hlt]
  exact ⟨hadd, bv64_eq_ofNat_of_lt hlt hadd⟩

theorem bv64_sub_of_le {a b : BitVec 64} (hle : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat ∧ a - b = BitVec.ofNat 64 (a.toNat - b.toNat) := by
  have hsub := Index64.bv64_sub_toNat hle
  exact ⟨hsub, bv64_eq_ofNat_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt) hsub⟩

theorem bv64_ite_bool {b : Bool} :
    (((if b then (1#64 : BitVec 64) else 0#64) = 0#64) → b = false) ∧
    (((if b then (1#64 : BitVec 64) else 0#64) ≠ 0#64) → b = true) := by cases b <;> simp

/-! ## 2. Raw `C0Stepper` Modular Subtraction & Range-Guard Normalizers -/

theorem raw_sub64_eq {a b : Nat} (hle : a ≤ b) (hb : b < 2 ^ 64) :
    (2 ^ 64 - a + b) % 2 ^ 64 = b - a := by omega

theorem raw_sub64_mod_eq {a b : Nat} (hle : a ≤ b) (hb : b < 2 ^ 64) :
    (2 ^ 64 - a % 2 ^ 64 + b) % 2 ^ 64 = b - a := by
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hle hb)]; omega

theorem raw_sub64_ge_iff {a b k : Nat} (hle : a ≤ b) (hb : b < 2 ^ 64) :
    k ≤ (2 ^ 64 - a + b) % 2 ^ 64 ↔ a + k ≤ b := by rw [raw_sub64_eq hle hb]; omega

theorem bv64_sub_le_const_iff {len p : BitVec 64} {k : Nat}
    (hp : p.toNat ≤ len.toNat) (hk : k < 2 ^ 64) :
    (len - p ≤ BitVec.ofNat 64 k ↔ ¬ p.toNat + k < len.toNat) ∧
    (BitVec.ofNat 64 k < len - p ↔ p.toNat + k < len.toNat) := by
  rw [BitVec.le_def, BitVec.lt_def, Index64.bv64_sub_toNat hp,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]; omega

/-! ## 3. Prefix-Slice (`src.take n`) Byte Loads, Classifiers & Store Splices -/

theorem u8_zext64_lt256 (b : BitVec 8) : (BitVec.setWidth 64 b).toNat < 256 := by
  have hb := b.isLt
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  exact hb

theorem bv8_toNat_mod64 (b : BitVec 8) : b.toNat % 2 ^ 64 = b.toNat :=
  Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide))

theorem bv64_load_u8_ofNat_eq (b : UInt8) :
    UInt8.ofNat (BitVec.setWidth 64 b.toBitVec).toNat = b := by
  apply UInt8.toNat_inj.mp
  have hb := b.toNat_lt
  simp only [UInt8.ofNat, UInt8.toNat_ofBitVec, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  simp

theorem u8_load_facts (src : List UInt8) {i : Nat} (hi : i < src.length) :
    (BitVec.ofInt 8 (Int.ofBytes ((src.drop i).take 1))).toNat = (src[i]'hi).toNat ∧
    (BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes ((src.drop i).take 1)))).toNat =
      (src[i]'hi).toNat ∧
    (BitVec.ofInt 8 (Int.ofBytes ((src.drop i).take 1))).toNat % 2 ^ 64 = (src[i]'hi).toNat ∧
    UInt8.ofNat (BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes ((src.drop i).take 1)))).toNat =
      src[i]'hi ∧
    UInt8.ofNat ((BitVec.ofInt 8 (Int.ofBytes ((src.drop i).take 1))).toNat % 2 ^ 64) =
      src[i]'hi := by
  have hraw := FC.ofInt_ofBytes_take1 src i hi
  have hlt : (src[i]'hi).toNat < 2 ^ 64 := Nat.lt_trans (src[i]'hi).toNat_lt (by decide)
  have h1 : (BitVec.ofInt 8 (Int.ofBytes ((src.drop i).take 1))).toNat = (src[i]'hi).toNat := by
    rw [hraw]; rfl
  have h2 : (BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes ((src.drop i).take 1)))).toNat =
      (src[i]'hi).toNat := by
    rw [hraw, BitVec.toNat_setWidth, UInt8.toNat_ofBitVec.symm]; exact Nat.mod_eq_of_lt hlt
  have h3 : (BitVec.ofInt 8 (Int.ofBytes ((src.drop i).take 1))).toNat % 2 ^ 64 =
      (src[i]'hi).toNat := by rw [h1, Nat.mod_eq_of_lt hlt]
  have h4 : UInt8.ofNat
      (BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes ((src.drop i).take 1)))).toNat =
      src[i]'hi := by rw [hraw, bv64_load_u8_ofNat_eq]
  exact ⟨h1, h2, h3, h4, by simpa [BitVec.toNat_setWidth] using h4⟩

theorem u8_load_eq_nat_iff (src : List UInt8) {i : Nat} (hi : i < src.length)
    (k : Nat) (hk : k < 256) :
    BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes ((src.drop i).take 1))) = BitVec.ofNat 64 k ↔
      src[i]'hi = UInt8.ofNat k := by
  have hk64 : k < 2 ^ 64 := Nat.lt_trans hk (by decide)
  refine ⟨fun h => UInt8.toNat_inj.mp ?_, fun h => bv64_eq_ofNat_of_lt hk64 ?_⟩
  · have htn := congrArg BitVec.toNat h
    rw [(u8_load_facts src hi).2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64] at htn
    simp [htn, Nat.mod_eq_of_lt hk]
  · rw [(u8_load_facts src hi).2.1, h]; simp [Nat.mod_eq_of_lt hk]

theorem u8_slice_load_eq_iff {src : List UInt8} {n i rawIdx : Nat}
    (hn : n ≤ src.length) (hi : i < n) (hraw : rawIdx = i) (v : UInt8) :
    BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes ((src.drop rawIdx).take 1))) =
        BitVec.ofNat 64 v.toNat ↔
      (src.take n)[i]'(by rw [List.length_take_of_le hn]; exact hi) = v := by
  subst hraw
  rw [u8_load_eq_nat_iff src (Nat.lt_of_lt_of_le hi hn) v.toNat v.toNat_lt, List.getElem_take,
    UInt8.ofNat_toNat]

theorem u8_slice_beq_of_load {src : List UInt8} {n i rawIdx : Nat}
    (hn : n ≤ src.length) (hi : i < n) (hraw : rawIdx = i) (v : UInt8) :
    (BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes ((src.drop rawIdx).take 1))) =
        BitVec.ofNat 64 v.toNat →
      ((src.take n)[i]'(by rw [List.length_take_of_le hn]; exact hi) == v) = true) ∧
    (BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes ((src.drop rawIdx).take 1))) ≠
        BitVec.ofNat 64 v.toNat →
      ((src.take n)[i]'(by rw [List.length_take_of_le hn]; exact hi) == v) = false) := by
  have hiff := u8_slice_load_eq_iff hn hi hraw v
  exact ⟨fun h => beq_iff_eq.mpr (hiff.mp h), fun h => beq_false_of_ne (mt hiff.mpr h)⟩

theorem u8_slice_pred_of_load {pred : UInt8 → Bool} {src : List UInt8} {n i rawIdx : Nat}
    (hn : n ≤ src.length) (hi : i < n) (hraw : rawIdx = i) :
    (((if pred (UInt8.ofNat ((BitVec.ofInt 8 (Int.ofBytes ((src.drop rawIdx).take 1))).toNat %
          2 ^ 64)) = true then (1#64 : BitVec 64) else 0#64) = 0#64) →
      pred ((src.take n)[i]'(by rw [List.length_take_of_le hn]; exact hi)) = false) ∧
    (((if pred (UInt8.ofNat ((BitVec.ofInt 8 (Int.ofBytes ((src.drop rawIdx).take 1))).toNat %
          2 ^ 64)) = true then (1#64 : BitVec 64) else 0#64) ≠ 0#64) →
      pred ((src.take n)[i]'(by rw [List.length_take_of_le hn]; exact hi)) = true) := by
  cases hraw
  rw [(u8_load_facts src (Nat.lt_of_lt_of_le hi hn)).2.2.2.2, List.getElem_take]
  exact bv64_ite_bool

theorem take_add1_splice (xs : List UInt8) (k : Nat) (b : UInt8) (hk : k ≤ xs.length) :
    (xs.take k ++ [b] ++ xs.drop (k + 1)).take (k + 1) = xs.take k ++ [b] :=
  List.take_left' (by simp [List.length_take_of_le hk])

theorem toBytes1_bv8 (x : BitVec 8) : Int.toBytes 1 x.toInt = [UInt8.ofBitVec x] := by
  have hx : x.toNat < 256 := x.isLt
  have hmod : (x.toInt % 256).toNat = x.toNat := by
    simp only [BitVec.toInt_eq_msb_cond]; split <;> omega
  simp only [Int.toBytes, Int.take, show (2 : Int) ^ 8 = 256 by decide, hmod]
  exact congrArg (· :: []) (UInt8.toNat_inj.mp (by simp))

theorem u8_setWidth_toBytes (x : BitVec 64) :
    Int.toBytes 1 (BitVec.setWidth 8 x).toInt = [UInt8.ofNat (x.toNat % 256)] := by
  rw [show (BitVec.setWidth 8 x : BitVec 8) = BitVec.ofNat 8 (x.toNat % 256) from
    BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_setWidth]), toBytes1_bv8]; rfl

theorem lit_copy_step_pref {src dstCur basePref : List UInt8}
    {srcOff dstOff i rawSrc rawDst : Nat}
    (hdstLt : dstOff + i < dstCur.length) (hsrcLt : srcOff + i < src.length)
    (hrawSrc : rawSrc = srcOff + i) (hrawDst : rawDst = dstOff + i)
    (hpref : dstCur.take (dstOff + i) = basePref ++ (src.drop srcOff).take i) :
    (dstCur.take rawDst ++
        Int.toBytes 1 (BitVec.ofInt 8 (Int.ofBytes ((src.drop rawSrc).take 1))).toInt ++
        dstCur.drop (rawDst + 1)).take (dstOff + (i + 1)) =
      basePref ++ (src.drop srcOff).take (i + 1) := by
  subst hrawSrc hrawDst
  rw [← Nat.add_assoc, toBytes1_bv8, FC.ofInt_ofBytes_take1 src _ hsrcLt,
    take_add1_splice dstCur (dstOff + i) _ (Nat.le_of_lt hdstLt), hpref]
  have hdropLt : i < (src.drop srcOff).length := by simp [List.length_drop]; omega
  rw [List.take_succ_eq_append_getElem hdropLt, List.getElem_drop, ← List.append_assoc]

end

end LeanQbe.T.Examples.Codecs.ProofKit
