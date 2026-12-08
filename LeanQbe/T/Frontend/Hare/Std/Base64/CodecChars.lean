/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Hare.Std.Base64.Spec

import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.OpsLemmas

/-!
# Verified Hare `encoding::base64` & `encoding::base32` Module (`Hare.Std.Base64`)

Implements Hare's RFC 4648 `encoding::base64` (`std` and `url`, padded and raw unpadded) and
`encoding::base32` (`std` and `hex`, padded and raw unpadded) packages in verified Hare Core PHOAS
with branchless constant-time arithmetic, zero `.rodata` lookup tables, parameterized shared core
`.letFn` helpers (`≤ 6` GPR ABI limits), zero `.rodata` LUTs, and zero aborts
(`A := fun _ _ => False`),
compiled via `ClosedModule.toT_ok <= std3`.

Proves exact round-trip and strict RFC 4648 canonicality (rejecting non-canonical trailing pad
bits, invalid lengths `% 4 == 1` / `% 8 ∈ {1, 3, 6}`, and misplaced `'='` padding).
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.Hare.Std

open LeanQbe.T (Member Tup TRel ModuleOk)
open LeanQbe.T.Frontend.Hare
open LeanQbe.T.Frontend.Hare.Builders
open scoped LeanQbe.T.Frontend.Hare.Notation

/-! ### 3b. Constant-Time Branchless 6-Bit / 5-Bit Character Encoders & Decoders -/

/-- Branchless constant-time RFC 4648 Base64 char encoder: `flags &&& 1` selects URL alphabet,
`d &&& 63` is the 6-bit value. -/
@[expose] public def b64EncCharBody {V L F retTy} (flags : V .u8) (d : V .u8) :
    Expr V L F retTy .u8 :=
  letₕ alt := Builders.bitAnd (.cast (.intCast .u8 .u16) (.var flags)) (u16 1#16);
  letₕ x := Builders.bitAnd (.cast (.intCast .u8 .u16) (.var d)) (u16 63#16);
  letₕ mAz := Builders.bitAnd ((.var x -ₕ u16 26#16) >>ₕ u32 15#32) (u16 1#16);
  letₕ maz := Builders.bitAnd
    ((Builders.bitAnd (u16 25#16 -ₕ .var x) (.var x -ₕ u16 52#16)) >>ₕ u32 15#32) (u16 1#16);
  letₕ m09 := Builders.bitAnd
    ((Builders.bitAnd (u16 51#16 -ₕ .var x) (.var x -ₕ u16 62#16)) >>ₕ u32 15#32) (u16 1#16);
  letₕ m62 := Builders.bitAnd
    (((Builders.bitXor (.var x) (u16 62#16)) -ₕ u16 1#16) >>ₕ u32 15#32) (u16 1#16);
  letₕ m63 := Builders.bitAnd
    (((Builders.bitXor (.var x) (u16 63#16)) -ₕ u16 1#16) >>ₕ u32 15#32) (u16 1#16);
  letₕ c62 := u16 43#16 +ₕ (.var alt <<ₕ u32 1#32);
  letₕ c63 := u16 47#16 +ₕ Builders.bitAnd (u16 0#16 -ₕ .var alt) (u16 48#16);
  letₕ res :=
    Builders.bitOr
      (Builders.bitOr
        (Builders.bitAnd (u16 0#16 -ₕ .var mAz) (.var x +ₕ u16 65#16))
        (Builders.bitAnd (u16 0#16 -ₕ .var maz) (.var x +ₕ u16 71#16)))
      (Builders.bitOr
        (Builders.bitAnd (u16 0#16 -ₕ .var m09) (.var x -ₕ u16 4#16))
        (Builders.bitOr
          (Builders.bitAnd (u16 0#16 -ₕ .var m62) (.var c62))
          (Builders.bitAnd (u16 0#16 -ₕ .var m63) (.var c63))));
  .cast (.intCast .u16 .u8) (.var res)

/-- Branchless constant-time RFC 4648 Base64 char decoder: returns `u16` where bit 8 (`0x100`) is
valid and bits `0..5` hold the 6-bit value (`flags &&& 1` selects URL alphabet). -/
@[expose] public def b64DecCharBody {V L F retTy} (flags : V .u8) (c : V .u8) :
    Expr V L F retTy .u16 :=
  letₕ alt := Builders.bitAnd (.cast (.intCast .u8 .u16) (.var flags)) (u16 1#16);
  letₕ x := .cast (.intCast .u8 .u16) (.var c);
  letₕ mAz := Builders.bitAnd
    ((Builders.bitAnd (u16 64#16 -ₕ .var x) (.var x -ₕ u16 91#16)) >>ₕ u32 15#32) (u16 1#16);
  letₕ maz := Builders.bitAnd
    ((Builders.bitAnd (u16 96#16 -ₕ .var x) (.var x -ₕ u16 123#16)) >>ₕ u32 15#32) (u16 1#16);
  letₕ m09 := Builders.bitAnd
    ((Builders.bitAnd (u16 47#16 -ₕ .var x) (.var x -ₕ u16 58#16)) >>ₕ u32 15#32) (u16 1#16);
  letₕ c62 := u16 43#16 +ₕ (.var alt <<ₕ u32 1#32);
  letₕ c63 := u16 47#16 +ₕ Builders.bitAnd (u16 0#16 -ₕ .var alt) (u16 48#16);
  letₕ m62 := Builders.bitAnd
    (((Builders.bitXor (.var x) (.var c62)) -ₕ u16 1#16) >>ₕ u32 15#32) (u16 1#16);
  letₕ m63 := Builders.bitAnd
    (((Builders.bitXor (.var x) (.var c63)) -ₕ u16 1#16) >>ₕ u32 15#32) (u16 1#16);
  letₕ okBit := Builders.bitOr (.var mAz) (Builders.bitOr (.var maz)
    (Builders.bitOr (.var m09) (Builders.bitOr (.var m62) (.var m63))));
  letₕ val :=
    Builders.bitOr
      (Builders.bitOr
        (Builders.bitAnd (u16 0#16 -ₕ .var mAz) (.var x -ₕ u16 65#16))
        (Builders.bitAnd (u16 0#16 -ₕ .var maz) (.var x -ₕ u16 71#16)))
      (Builders.bitOr
        (Builders.bitAnd (u16 0#16 -ₕ .var m09) (.var x +ₕ u16 4#16))
        (Builders.bitOr
          (Builders.bitAnd (u16 0#16 -ₕ .var m62) (u16 62#16))
          (Builders.bitAnd (u16 0#16 -ₕ .var m63) (u16 63#16))));
  Builders.bitOr (.var okBit <<ₕ u32 8#32) (Builders.bitAnd (.var val) (u16 0x3f#16))

/-- Branchless constant-time RFC 4648 Base32 char encoder (`flags &&& 1` selects hex alphabet). -/
@[expose] public def b32EncCharBody {V L F retTy} (flags : V .u8) (d : V .u8) :
    Expr V L F retTy .u8 :=
  letₕ alt := Builders.bitAnd (.cast (.intCast .u8 .u16) (.var flags)) (u16 1#16);
  letₕ x := Builders.bitAnd (.cast (.intCast .u8 .u16) (.var d)) (u16 31#16);
  letₕ mSAz := Builders.bitAnd ((.var x -ₕ u16 26#16) >>ₕ u32 15#32) (u16 1#16);
  letₕ chStd := Builders.bitOr
    (Builders.bitAnd (u16 0#16 -ₕ .var mSAz) (.var x +ₕ u16 65#16))
    (Builders.bitAnd (u16 0#16 -ₕ (u16 1#16 -ₕ .var mSAz)) (.var x +ₕ u16 24#16));
  letₕ mH09 := Builders.bitAnd ((.var x -ₕ u16 10#16) >>ₕ u32 15#32) (u16 1#16);
  letₕ chHex := Builders.bitOr
    (Builders.bitAnd (u16 0#16 -ₕ .var mH09) (.var x +ₕ u16 48#16))
    (Builders.bitAnd (u16 0#16 -ₕ (u16 1#16 -ₕ .var mH09)) (.var x +ₕ u16 55#16));
  letₕ stdMask := u16 0#16 -ₕ (Builders.bitXor (.var alt) (u16 1#16));
  letₕ hexMask := u16 0#16 -ₕ .var alt;
  .cast (.intCast .u16 .u8) (Builders.bitOr
    (Builders.bitAnd (.var stdMask) (.var chStd))
    (Builders.bitAnd (.var hexMask) (.var chHex)))

/-- Branchless constant-time RFC 4648 Base32 char decoder: bit 8 is valid, bits `0..4` hold
the 5-bit value (`flags &&& 1` selects hex alphabet). -/
@[expose] public def b32DecCharBody {V L F retTy} (flags : V .u8) (c : V .u8) :
    Expr V L F retTy .u16 :=
  letₕ alt := Builders.bitAnd (.cast (.intCast .u8 .u16) (.var flags)) (u16 1#16);
  letₕ x := .cast (.intCast .u8 .u16) (.var c);
  letₕ mSA := Builders.bitAnd
    ((Builders.bitAnd (u16 64#16 -ₕ .var x) (.var x -ₕ u16 91#16)) >>ₕ u32 15#32) (u16 1#16);
  letₕ mS2 := Builders.bitAnd
    ((Builders.bitAnd (u16 49#16 -ₕ .var x) (.var x -ₕ u16 56#16)) >>ₕ u32 15#32) (u16 1#16);
  letₕ okStd := Builders.bitOr (.var mSA) (.var mS2);
  letₕ vStd := Builders.bitOr
    (Builders.bitAnd (u16 0#16 -ₕ .var mSA) (.var x -ₕ u16 65#16))
    (Builders.bitAnd (u16 0#16 -ₕ .var mS2) (.var x -ₕ u16 24#16));
  letₕ mH0 := Builders.bitAnd
    ((Builders.bitAnd (u16 47#16 -ₕ .var x) (.var x -ₕ u16 58#16)) >>ₕ u32 15#32) (u16 1#16);
  letₕ mHA := Builders.bitAnd
    ((Builders.bitAnd (u16 64#16 -ₕ .var x) (.var x -ₕ u16 87#16)) >>ₕ u32 15#32) (u16 1#16);
  letₕ okHex := Builders.bitOr (.var mH0) (.var mHA);
  letₕ vHex := Builders.bitOr
    (Builders.bitAnd (u16 0#16 -ₕ .var mH0) (.var x -ₕ u16 48#16))
    (Builders.bitAnd (u16 0#16 -ₕ .var mHA) (.var x -ₕ u16 55#16));
  letₕ stdMask := u16 0#16 -ₕ (Builders.bitXor (.var alt) (u16 1#16));
  letₕ hexMask := u16 0#16 -ₕ .var alt;
  letₕ okBit := Builders.bitOr (Builders.bitAnd (.var stdMask) (.var okStd))
    (Builders.bitAnd (.var hexMask) (.var okHex));
  letₕ val := Builders.bitOr (Builders.bitAnd (.var stdMask) (.var vStd))
    (Builders.bitAnd (.var hexMask) (.var vHex));
  Builders.bitOr (.var okBit <<ₕ u32 8#32) (Builders.bitAnd (.var val) (u16 0x1f#16))

private def b64EncCharBV (alt d : BitVec 16) : BitVec 8 :=
  let mAz := ((d - 26#16) >>> 15) &&& 1#16
  let maz := (((25#16 - d) &&& (d - 52#16)) >>> 15) &&& 1#16
  let m09 := (((51#16 - d) &&& (d - 62#16)) >>> 15) &&& 1#16
  let m62 := (((d ^^^ 62#16) - 1#16) >>> 15) &&& 1#16
  let m63 := (((d ^^^ 63#16) - 1#16) >>> 15) &&& 1#16
  let c62 := 43#16 + (alt <<< 1)
  let c63 := 47#16 + ((0#16 - alt) &&& 48#16)
  let res :=
    (((0#16 - mAz) &&& (d + 65#16)) ||| ((0#16 - maz) &&& (d + 71#16))) |||
    (((0#16 - m09) &&& (d - 4#16)) |||
      (((0#16 - m62) &&& c62) ||| ((0#16 - m63) &&& c63)))
  res.setWidth 8

@[expose] public def b64DecCharPackedBV (alt x : BitVec 16) : BitVec 16 :=
  let mAz := (((64#16 - x) &&& (x - 91#16)) >>> 15) &&& 1#16
  let maz := (((96#16 - x) &&& (x - 123#16)) >>> 15) &&& 1#16
  let m09 := (((47#16 - x) &&& (x - 58#16)) >>> 15) &&& 1#16
  let c62 := 43#16 + (alt <<< 1)
  let c63 := 47#16 + ((0#16 - alt) &&& 48#16)
  let m62 := (((x ^^^ c62) - 1#16) >>> 15) &&& 1#16
  let m63 := (((x ^^^ c63) - 1#16) >>> 15) &&& 1#16
  let okBit := mAz ||| (maz ||| (m09 ||| (m62 ||| m63)))
  let val :=
    (((0#16 - mAz) &&& (x - 65#16)) ||| ((0#16 - maz) &&& (x - 71#16))) |||
    (((0#16 - m09) &&& (x + 4#16)) |||
      (((0#16 - m62) &&& 62#16) ||| ((0#16 - m63) &&& 63#16)))
  (okBit <<< 8) ||| (val &&& 0x3f#16)

private def b32EncCharBV (alt d : BitVec 16) : BitVec 8 :=
  let mSAz := ((d - 26#16) >>> 15) &&& 1#16
  let chStd := ((0#16 - mSAz) &&& (d + 65#16)) ||| ((0#16 - (1#16 - mSAz)) &&& (d + 24#16))
  let mH09 := ((d - 10#16) >>> 15) &&& 1#16
  let chHex := ((0#16 - mH09) &&& (d + 48#16)) ||| ((0#16 - (1#16 - mH09)) &&& (d + 55#16))
  let stdMask := 0#16 - (alt ^^^ 1#16)
  let hexMask := 0#16 - alt
  ((stdMask &&& chStd) ||| (hexMask &&& chHex)).setWidth 8

@[expose] public def b32DecCharPackedBV (alt x : BitVec 16) : BitVec 16 :=
  let mSA := (((64#16 - x) &&& (x - 91#16)) >>> 15) &&& 1#16
  let mS2 := (((49#16 - x) &&& (x - 56#16)) >>> 15) &&& 1#16
  let okStd := mSA ||| mS2
  let vStd := ((0#16 - mSA) &&& (x - 65#16)) ||| ((0#16 - mS2) &&& (x - 24#16))
  let mH0 := (((47#16 - x) &&& (x - 58#16)) >>> 15) &&& 1#16
  let mHA := (((64#16 - x) &&& (x - 87#16)) >>> 15) &&& 1#16
  let okHex := mH0 ||| mHA
  let vHex := ((0#16 - mH0) &&& (x - 48#16)) ||| ((0#16 - mHA) &&& (x - 55#16))
  let stdMask := 0#16 - (alt ^^^ 1#16)
  let hexMask := 0#16 - alt
  let okBit := (stdMask &&& okStd) ||| (hexMask &&& okHex)
  let val := (stdMask &&& vStd) ||| (hexMask &&& vHex)
  (okBit <<< 8) ||| (val &&& 0x1f#16)

private theorem b64EncCharBV_eq (flags d : BitVec 8) :
    b64EncCharBV (flags.setWidth 16 &&& 1#16) (d.setWidth 16 &&& 63#16) =
      (b64EncodeChar ((flags &&& 1#8) != 0#8) d.toNat).toBitVec := by
  have hcheck : ∀ f : Fin 2, ∀ i : Fin 64,
      b64EncCharBV (BitVec.ofNat 16 f.1) (BitVec.ofNat 16 i.1) =
        (b64EncodeChar (f.1 != 0) i.1).toBitVec := by
    decide
  have hfNat : (flags.setWidth 16 &&& 1#16).toNat < 2 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hdNat : (d.setWidth 16 &&& 63#16).toNat < 64 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hfEq : (flags.setWidth 16 &&& 1#16) =
      BitVec.ofNat 16 (flags.setWidth 16 &&& 1#16).toNat :=
    (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])).symm
  have hdEq : (d.setWidth 16 &&& 63#16) =
      BitVec.ofNat 16 (d.setWidth 16 &&& 63#16).toNat :=
    (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])).symm
  have hdm : d.toNat % 64 = (d.setWidth 16 &&& 63#16).toNat := by
    rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    simp only [show d.toNat % 2 ^ 16 = d.toNat from Nat.mod_eq_of_lt (by omega : d.toNat < 2 ^ 16),
      show (63 % 2 ^ 16 : Nat) = 63 by decide, Nat.and_two_pow_sub_one_eq_mod d.toNat 6]
  have hfb : ((flags &&& 1#8) != 0#8) = ((flags.setWidth 16 &&& 1#16).toNat != 0) := by
    have hfLt : flags.toNat < 2 ^ 16 := by omega
    rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hfLt, show (1 % 2 ^ 16 : Nat) = 1 by decide]
    have hm : flags.toNat % 2 = 0 ∨ flags.toNat % 2 = 1 := by omega
    rw [Nat.and_one_is_mod]
    rcases hm with h | h
    · have hbv : (flags &&& 1#8) = 0#8 := BitVec.eq_of_toNat_eq (by
        simp [BitVec.toNat_and, Nat.and_one_is_mod, h])
      simp [h, hbv]
    · have hbv : (flags &&& 1#8) = 1#8 := BitVec.eq_of_toNat_eq (by
        simp [BitVec.toNat_and, Nat.and_one_is_mod, h])
      simp [h, hbv]
  have hmain := hcheck ⟨(flags.setWidth 16 &&& 1#16).toNat, hfNat⟩
    ⟨(d.setWidth 16 &&& 63#16).toNat, hdNat⟩
  conv at hmain => lhs; rw [← hfEq, ← hdEq]
  dsimp only at hmain
  rw [hmain, hfb]
  congr 1
  unfold b64EncodeChar
  rw [← hdm, Nat.mod_mod]

public theorem b64DecCharPackedBV_eq (flags c : BitVec 8) :
    let packed := b64DecCharPackedBV (flags.setWidth 16 &&& 1#16) (c.setWidth 16)
    let isUrl := (flags &&& 1#8) != 0#8
    ((packed &&& 0x100#16) == 0#16) = !(b64DecodeChar isUrl (UInt8.ofBitVec c)).isSome ∧
      ∀ d, b64DecodeChar isUrl (UInt8.ofBitVec c) = some d →
        (packed &&& 0x3f#16).setWidth 8 = d.toBitVec := by
  have h256 : ∀ i : Fin 256,
      let v := BitVec.ofNat 8 i.1
      let p0 := b64DecCharPackedBV 0#16 (v.setWidth 16)
      let p1 := b64DecCharPackedBV 1#16 (v.setWidth 16)
      ((p0 &&& 0x100#16) == 0#16) = !(b64DecodeChar false (UInt8.ofBitVec v)).isSome ∧
      (match b64DecodeChar false (UInt8.ofBitVec v) with
       | none => true
       | some d => (p0 &&& 0x3f#16).setWidth 8 == d.toBitVec) = true ∧
      ((p1 &&& 0x100#16) == 0#16) = !(b64DecodeChar true (UInt8.ofBitVec v)).isSome ∧
      (match b64DecodeChar true (UInt8.ofBitVec v) with
       | none => true
       | some d => (p1 &&& 0x3f#16).setWidth 8 == d.toBitVec) = true :=
    forall_fin256 _ (by decide)
  have hf := h256 ⟨c.toNat, c.isLt⟩
  dsimp only at hf
  have hc : BitVec.ofNat 8 c.toNat = c := by simp
  rw [hc] at hf
  have halt : (flags.setWidth 16 &&& 1#16) = 0#16 ∨ (flags.setWidth 16 &&& 1#16) = 1#16 := by
    have hlt : (flags.setWidth 16 &&& 1#16).toNat < 2 := by
      rw [BitVec.toNat_and, BitVec.toNat_ofNat]
      exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    rcases (show (flags.setWidth 16 &&& 1#16).toNat = 0 ∨
        (flags.setWidth 16 &&& 1#16).toNat = 1 by omega) with h | h
    · left; exact BitVec.eq_of_toNat_eq h
    · right; exact BitVec.eq_of_toNat_eq h
  have hfb : (flags &&& 1#8 != 0#8) = ((flags.setWidth 16 &&& 1#16) != 0#16) := by
    rcases halt with h | h <;>
    · have ht := congrArg BitVec.toNat h
      have hfLt : flags.toNat < 2 ^ 16 := by omega
      rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hfLt, show (1 % 2 ^ 16 : Nat) = 1 by decide, Nat.and_one_is_mod] at ht
      have hbv : (flags &&& 1#8) = BitVec.ofNat 8 (flags.toNat % 2) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (1 % 2 ^ 8 : Nat) = 1 by decide,
          Nat.and_one_is_mod, BitVec.toNat_ofNat]
        omega
      simp [h, hbv, ht]
  dsimp only
  rw [hfb]
  rcases halt with h | h
  · rw [h]
    simp only [bne_self_eq_false]
    refine ⟨hf.1, fun d hd => ?_⟩
    have h2 := hf.2.1; rw [hd] at h2; simpa using h2
  · rw [h]
    simp only [show (1#16 != 0#16) = true by decide]
    refine ⟨hf.2.2.1, fun d hd => ?_⟩
    have h2 := hf.2.2.2; rw [hd] at h2; simpa using h2

private theorem b32EncCharBV_eq (flags d : BitVec 8) :
    b32EncCharBV (flags.setWidth 16 &&& 1#16) (d.setWidth 16 &&& 31#16) =
      (b32EncodeChar ((flags &&& 1#8) != 0#8) d.toNat).toBitVec := by
  have hcheck : ∀ f : Fin 2, ∀ i : Fin 32,
      b32EncCharBV (BitVec.ofNat 16 f.1) (BitVec.ofNat 16 i.1) =
        (b32EncodeChar (f.1 != 0) i.1).toBitVec := by
    decide
  have hfNat : (flags.setWidth 16 &&& 1#16).toNat < 2 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hdNat : (d.setWidth 16 &&& 31#16).toNat < 32 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hfEq : (flags.setWidth 16 &&& 1#16) =
      BitVec.ofNat 16 (flags.setWidth 16 &&& 1#16).toNat :=
    (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])).symm
  have hdEq : (d.setWidth 16 &&& 31#16) =
      BitVec.ofNat 16 (d.setWidth 16 &&& 31#16).toNat :=
    (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])).symm
  have hdm : d.toNat % 32 = (d.setWidth 16 &&& 31#16).toNat := by
    rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    simp only [show d.toNat % 2 ^ 16 = d.toNat from Nat.mod_eq_of_lt (by omega : d.toNat < 2 ^ 16),
      show (31 % 2 ^ 16 : Nat) = 31 by decide, Nat.and_two_pow_sub_one_eq_mod d.toNat 5]
  have hfb : ((flags &&& 1#8) != 0#8) = ((flags.setWidth 16 &&& 1#16).toNat != 0) := by
    have hfLt : flags.toNat < 2 ^ 16 := by omega
    rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hfLt, show (1 % 2 ^ 16 : Nat) = 1 by decide, Nat.and_one_is_mod]
    have hm : flags.toNat % 2 = 0 ∨ flags.toNat % 2 = 1 := by omega
    rcases hm with h | h
    · have hbv : (flags &&& 1#8) = 0#8 := BitVec.eq_of_toNat_eq (by
        simp [BitVec.toNat_and, Nat.and_one_is_mod, h])
      simp [h, hbv]
    · have hbv : (flags &&& 1#8) = 1#8 := BitVec.eq_of_toNat_eq (by
        simp [BitVec.toNat_and, Nat.and_one_is_mod, h])
      simp [h, hbv]
  have hmain := hcheck ⟨(flags.setWidth 16 &&& 1#16).toNat, hfNat⟩
    ⟨(d.setWidth 16 &&& 31#16).toNat, hdNat⟩
  conv at hmain => lhs; rw [← hfEq, ← hdEq]
  dsimp only at hmain
  rw [hmain, hfb]
  congr 1
  unfold b32EncodeChar
  rw [← hdm, Nat.mod_mod]

public theorem b32DecCharPackedBV_eq (flags c : BitVec 8) :
    let packed := b32DecCharPackedBV (flags.setWidth 16 &&& 1#16) (c.setWidth 16)
    let isHex := (flags &&& 1#8) != 0#8
    ((packed &&& 0x100#16) == 0#16) = !(b32DecodeChar isHex (UInt8.ofBitVec c)).isSome ∧
      ∀ d, b32DecodeChar isHex (UInt8.ofBitVec c) = some d →
        (packed &&& 0x1f#16).setWidth 8 = d.toBitVec := by
  have h256 : ∀ i : Fin 256,
      let v := BitVec.ofNat 8 i.1
      let p0 := b32DecCharPackedBV 0#16 (v.setWidth 16)
      let p1 := b32DecCharPackedBV 1#16 (v.setWidth 16)
      ((p0 &&& 0x100#16) == 0#16) = !(b32DecodeChar false (UInt8.ofBitVec v)).isSome ∧
      (match b32DecodeChar false (UInt8.ofBitVec v) with
       | none => true
       | some d => (p0 &&& 0x1f#16).setWidth 8 == d.toBitVec) = true ∧
      ((p1 &&& 0x100#16) == 0#16) = !(b32DecodeChar true (UInt8.ofBitVec v)).isSome ∧
      (match b32DecodeChar true (UInt8.ofBitVec v) with
       | none => true
       | some d => (p1 &&& 0x1f#16).setWidth 8 == d.toBitVec) = true :=
    forall_fin256 _ (by decide)
  have hf := h256 ⟨c.toNat, c.isLt⟩
  dsimp only at hf
  have hc : BitVec.ofNat 8 c.toNat = c := by simp
  rw [hc] at hf
  have halt : (flags.setWidth 16 &&& 1#16) = 0#16 ∨ (flags.setWidth 16 &&& 1#16) = 1#16 := by
    have hlt : (flags.setWidth 16 &&& 1#16).toNat < 2 := by
      rw [BitVec.toNat_and, BitVec.toNat_ofNat]
      exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    rcases (show (flags.setWidth 16 &&& 1#16).toNat = 0 ∨
        (flags.setWidth 16 &&& 1#16).toNat = 1 by omega) with h | h
    · left; exact BitVec.eq_of_toNat_eq h
    · right; exact BitVec.eq_of_toNat_eq h
  have hfb : (flags &&& 1#8 != 0#8) = ((flags.setWidth 16 &&& 1#16) != 0#16) := by
    rcases halt with h | h <;>
    · have ht := congrArg BitVec.toNat h
      have hfLt : flags.toNat < 2 ^ 16 := by omega
      rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hfLt, show (1 % 2 ^ 16 : Nat) = 1 by decide, Nat.and_one_is_mod] at ht
      have hbv : (flags &&& 1#8) = BitVec.ofNat 8 (flags.toNat % 2) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (1 % 2 ^ 8 : Nat) = 1 by decide,
          Nat.and_one_is_mod, BitVec.toNat_ofNat]
        omega
      simp [h, hbv, ht]
  dsimp only
  rw [hfb]
  rcases halt with h | h
  · rw [h]
    simp only [bne_self_eq_false]
    refine ⟨hf.1, fun d hd => ?_⟩
    have h2 := hf.2.1; rw [hd] at h2; simpa using h2
  · rw [h]
    simp only [show (1#16 != 0#16) = true by decide]
    refine ⟨hf.2.2.1, fun d hd => ?_⟩
    have h2 := hf.2.2.2; rw [hd] at h2; simpa using h2

public theorem b64EncCharBody_wp {retTy : HareTy} (flags d : BitVec 8) (m : _root_.Mem 64)
    (Q : Post .u8) (R : Post retTy) (A : AbortPost) :
    Expr.Wp [] Q R A (b64EncCharBody (V := Val) flags d) m ↔
      Q (b64EncodeChar ((flags &&& 1#8) != 0#8) d.toNat).toBitVec m := by
  unfold b64EncCharBody
  dsimp only [Expr.Wp, BinOp.wp, CastOp.wp, shrWp, shlWp, IntTy.isSigned]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have h15 : (15#32 : BitVec 32).toNat < IntTy.u16.width := by decide
  have h1 : (1#32 : BitVec 32).toNat < IntTy.u16.width := by decide
  constructor
  · intro h
    have h1' := h _ (fun _ => rfl)
    have h2' := h1' _ (fun _ => rfl)
    have h3' := h2' _ (fun _ => rfl)
    have h4' := h3' _ (fun _ => rfl)
    have h5' := h4' _ (fun _ => rfl)
    have h6' := h5' _ (fun _ => rfl)
    unfold evalShrExact evalShlExact evalIntCast at h6'
    simp only [Bool.false_eq_true, ↓reduceIte, IntTy.width] at h6'
    change Q (b64EncCharBV (flags.setWidth 16 &&& 1#16) (d.setWidth 16 &&& 63#16)) m at h6'
    rwa [b64EncCharBV_eq] at h6'
  · intro h r1 hr1; rw [hr1 h15]
    intro r2 hr2; rw [hr2 h15]
    intro r3 hr3; rw [hr3 h15]
    intro r4 hr4; rw [hr4 h15]
    intro r5 hr5; rw [hr5 h15]
    intro r6 hr6; rw [hr6 h1]
    unfold evalShrExact evalShlExact evalIntCast
    simp only [Bool.false_eq_true, ↓reduceIte, IntTy.width]
    change Q (b64EncCharBV (flags.setWidth 16 &&& 1#16) (d.setWidth 16 &&& 63#16)) m
    rwa [b64EncCharBV_eq]

public theorem b64DecCharBody_wp {retTy : HareTy} (flags c : BitVec 8) (m : _root_.Mem 64)
    (Q : Post .u16) (R : Post retTy) (A : AbortPost) :
    Expr.Wp [] Q R A (b64DecCharBody (V := Val) flags c) m ↔
      Q (b64DecCharPackedBV (flags.setWidth 16 &&& 1#16) (c.setWidth 16)) m := by
  unfold b64DecCharBody
  dsimp only [Expr.Wp, BinOp.wp, CastOp.wp, shrWp, shlWp, IntTy.isSigned]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have h15 : (15#32 : BitVec 32).toNat < IntTy.u16.width := by decide
  have h1 : (1#32 : BitVec 32).toNat < IntTy.u16.width := by decide
  have h8 : (8#32 : BitVec 32).toNat < IntTy.u16.width := by decide
  constructor
  · intro h
    have h1' := h _ (fun _ => rfl)
    have h2' := h1' _ (fun _ => rfl)
    have h3' := h2' _ (fun _ => rfl)
    have h4' := h3' _ (fun _ => rfl)
    have h5' := h4' _ (fun _ => rfl)
    have h6' := h5' _ (fun _ => rfl)
    have h7' := h6' _ (fun _ => rfl)
    unfold evalShrExact evalShlExact evalIntCast at h7'
    simp only [Bool.false_eq_true, ↓reduceIte, IntTy.width] at h7'
    exact h7'
  · intro h r1 hr1; rw [hr1 h15]
    intro r2 hr2; rw [hr2 h15]
    intro r3 hr3; rw [hr3 h15]
    intro r4 hr4; rw [hr4 h1]
    intro r5 hr5; rw [hr5 h15]
    intro r6 hr6; rw [hr6 h15]
    intro r7 hr7; rw [hr7 h8]
    unfold evalShrExact evalShlExact evalIntCast
    simp only [Bool.false_eq_true, ↓reduceIte, IntTy.width]
    exact h

public theorem b32EncCharBody_wp {retTy : HareTy} (flags d : BitVec 8) (m : _root_.Mem 64)
    (Q : Post .u8) (R : Post retTy) (A : AbortPost) :
    Expr.Wp [] Q R A (b32EncCharBody (V := Val) flags d) m ↔
      Q (b32EncodeChar ((flags &&& 1#8) != 0#8) d.toNat).toBitVec m := by
  unfold b32EncCharBody
  dsimp only [Expr.Wp, BinOp.wp, CastOp.wp, shrWp, IntTy.isSigned]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have h15 : (15#32 : BitVec 32).toNat < IntTy.u16.width := by decide
  constructor
  · intro h
    have h1' := h _ (fun _ => rfl)
    have h2' := h1' _ (fun _ => rfl)
    unfold evalShrExact evalIntCast at h2'
    simp only [Bool.false_eq_true, ↓reduceIte, IntTy.width] at h2'
    change Q (b32EncCharBV (flags.setWidth 16 &&& 1#16) (d.setWidth 16 &&& 31#16)) m at h2'
    rwa [b32EncCharBV_eq] at h2'
  · intro h r1 hr1; rw [hr1 h15]
    intro r2 hr2; rw [hr2 h15]
    unfold evalShrExact evalIntCast
    simp only [Bool.false_eq_true, ↓reduceIte, IntTy.width]
    change Q (b32EncCharBV (flags.setWidth 16 &&& 1#16) (d.setWidth 16 &&& 31#16)) m
    rwa [b32EncCharBV_eq]

public theorem b32DecCharBody_wp {retTy : HareTy} (flags c : BitVec 8) (m : _root_.Mem 64)
    (Q : Post .u16) (R : Post retTy) (A : AbortPost) :
    Expr.Wp [] Q R A (b32DecCharBody (V := Val) flags c) m ↔
      Q (b32DecCharPackedBV (flags.setWidth 16 &&& 1#16) (c.setWidth 16)) m := by
  unfold b32DecCharBody
  dsimp only [Expr.Wp, BinOp.wp, CastOp.wp, shrWp, shlWp, IntTy.isSigned]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have h15 : (15#32 : BitVec 32).toNat < IntTy.u16.width := by decide
  have h8 : (8#32 : BitVec 32).toNat < IntTy.u16.width := by decide
  constructor
  · intro h
    have h1' := h _ (fun _ => rfl)
    have h2' := h1' _ (fun _ => rfl)
    have h3' := h2' _ (fun _ => rfl)
    have h4' := h3' _ (fun _ => rfl)
    have h5' := h4' _ (fun _ => rfl)
    unfold evalShrExact evalShlExact evalIntCast at h5'
    simp only [Bool.false_eq_true, ↓reduceIte, IntTy.width] at h5'
    exact h5'
  · intro h r1 hr1; rw [hr1 h15]
    intro r2 hr2; rw [hr2 h15]
    intro r3 hr3; rw [hr3 h15]
    intro r4 hr4; rw [hr4 h15]
    intro r5 hr5; rw [hr5 h8]
    unfold evalShrExact evalShlExact evalIntCast
    simp only [Bool.false_eq_true, ↓reduceIte, IntTy.width]
    exact h

local macro "hare_mem" : tactic =>
  `(tactic| (repeat (first | exact .head _ | assumption | apply List.Mem.tail)))

public theorem b64EncCharBody_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {retTy : HareTy}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {f₁ : V₁ .u8} {f₂ : V₂ .u8} {d₁ : V₁ .u8} {d₂ : V₂ .u8}
    (hf : ⟨.u8, f₁, f₂⟩ ∈ Gv) (hd : ⟨.u8, d₁, d₂⟩ ∈ Gv) :
    Expr.Wf (retTy := retTy) Gv Gl Gf (b64EncCharBody f₁ d₁) (b64EncCharBody f₂ d₂) := by
  unfold b64EncCharBody
  refine .let_ (.binop _ (.cast _ (.var hf)) (.const _)) fun _ _ =>
    .let_ (.binop _ (.cast _ (.var (by hare_mem))) (.const _)) fun _ _ =>
    .let_ (.binop _ (.binop _ (.binop _ (.var (.head _)) (.const _)) (.const _)) (.const _))
      fun _ _ =>
    .let_ (.binop _ (.binop _ (.binop _ (.binop _ (.const _) (.var (by hare_mem)))
      (.binop _ (.var (by hare_mem)) (.const _))) (.const _)) (.const _)) fun _ _ =>
    .let_ (.binop _ (.binop _ (.binop _ (.binop _ (.const _) (.var (by hare_mem)))
      (.binop _ (.var (by hare_mem)) (.const _))) (.const _)) (.const _)) fun _ _ =>
    .let_ (.binop _ (.binop _ (.binop _ (.binop _ (.var (by hare_mem)) (.const _)) (.const _))
      (.const _)) (.const _)) fun _ _ =>
    .let_ (.binop _ (.binop _ (.binop _ (.binop _ (.var (by hare_mem)) (.const _)) (.const _))
      (.const _)) (.const _)) fun _ _ =>
    .let_ (.binop _ (.const _) (.binop _ (.var (by hare_mem)) (.const _))) fun _ _ =>
    .let_ (.binop _ (.const _) (.binop _ (.binop _ (.const _) (.var (by hare_mem))) (.const _)))
      fun _ _ =>
    .let_ (.binop _
      (.binop _
        (.binop _ (.binop _ (.const _) (.var (by hare_mem)))
          (.binop _ (.var (by hare_mem)) (.const _)))
        (.binop _ (.binop _ (.const _) (.var (by hare_mem)))
          (.binop _ (.var (by hare_mem)) (.const _))))
      (.binop _
        (.binop _ (.binop _ (.const _) (.var (by hare_mem)))
          (.binop _ (.var (by hare_mem)) (.const _)))
        (.binop _
          (.binop _ (.binop _ (.const _) (.var (by hare_mem))) (.var (by hare_mem)))
          (.binop _ (.binop _ (.const _) (.var (by hare_mem))) (.var (by hare_mem))))))
      fun _ _ => .cast _ (.var (.head _))

public theorem b64DecCharBody_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {retTy : HareTy}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {f₁ : V₁ .u8} {f₂ : V₂ .u8} {c₁ : V₁ .u8} {c₂ : V₂ .u8}
    (hf : ⟨.u8, f₁, f₂⟩ ∈ Gv) (hc : ⟨.u8, c₁, c₂⟩ ∈ Gv) :
    Expr.Wf (retTy := retTy) Gv Gl Gf (b64DecCharBody f₁ c₁) (b64DecCharBody f₂ c₂) := by
  unfold b64DecCharBody
  refine .let_ (.binop _ (.cast _ (.var hf)) (.const _)) fun _ _ =>
    .let_ (.cast _ (.var (by hare_mem))) fun _ _ =>
    .let_ (.binop _ (.binop _ (.binop _ (.binop _ (.const _) (.var (.head _)))
      (.binop _ (.var (.head _)) (.const _))) (.const _)) (.const _)) fun _ _ =>
    .let_ (.binop _ (.binop _ (.binop _ (.binop _ (.const _) (.var (by hare_mem)))
      (.binop _ (.var (by hare_mem)) (.const _))) (.const _)) (.const _)) fun _ _ =>
    .let_ (.binop _ (.binop _ (.binop _ (.binop _ (.const _) (.var (by hare_mem)))
      (.binop _ (.var (by hare_mem)) (.const _))) (.const _)) (.const _)) fun _ _ =>
    .let_ (.binop _ (.const _) (.binop _ (.var (by hare_mem)) (.const _))) fun _ _ =>
    .let_ (.binop _ (.const _) (.binop _ (.binop _ (.const _) (.var (by hare_mem))) (.const _)))
      fun _ _ =>
    .let_ (.binop _ (.binop _ (.binop _ (.binop _ (.var (by hare_mem)) (.var (by hare_mem)))
      (.const _)) (.const _)) (.const _)) fun _ _ =>
    .let_ (.binop _ (.binop _ (.binop _ (.binop _ (.var (by hare_mem)) (.var (by hare_mem)))
      (.const _)) (.const _)) (.const _)) fun _ _ =>
    .let_ (.binop _ (.var (by hare_mem)) (.binop _ (.var (by hare_mem))
      (.binop _ (.var (by hare_mem)) (.binop _ (.var (by hare_mem)) (.var (.head _))))))
      fun _ _ =>
    .let_ (.binop _
      (.binop _
        (.binop _ (.binop _ (.const _) (.var (by hare_mem)))
          (.binop _ (.var (by hare_mem)) (.const _)))
        (.binop _ (.binop _ (.const _) (.var (by hare_mem)))
          (.binop _ (.var (by hare_mem)) (.const _))))
      (.binop _
        (.binop _ (.binop _ (.const _) (.var (by hare_mem)))
          (.binop _ (.var (by hare_mem)) (.const _)))
        (.binop _
          (.binop _ (.binop _ (.const _) (.var (by hare_mem))) (.const _))
          (.binop _ (.binop _ (.const _) (.var (by hare_mem))) (.const _)))))
      fun _ _ =>
    .binop _ (.binop _ (.var (by hare_mem)) (.const _)) (.binop _ (.var (.head _)) (.const _))

public theorem b32EncCharBody_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {retTy : HareTy}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {f₁ : V₁ .u8} {f₂ : V₂ .u8} {d₁ : V₁ .u8} {d₂ : V₂ .u8}
    (hf : ⟨.u8, f₁, f₂⟩ ∈ Gv) (hd : ⟨.u8, d₁, d₂⟩ ∈ Gv) :
    Expr.Wf (retTy := retTy) Gv Gl Gf (b32EncCharBody f₁ d₁) (b32EncCharBody f₂ d₂) := by
  unfold b32EncCharBody
  refine .let_ (.binop _ (.cast _ (.var hf)) (.const _)) fun _ _ =>
    .let_ (.binop _ (.cast _ (.var (by hare_mem))) (.const _)) fun _ _ =>
    .let_ (.binop _ (.binop _ (.binop _ (.var (.head _)) (.const _)) (.const _)) (.const _))
      fun _ _ =>
    .let_ (.binop _
      (.binop _ (.binop _ (.const _) (.var (.head _))) (.binop _ (.var (by hare_mem)) (.const _)))
      (.binop _ (.binop _ (.const _) (.binop _ (.const _) (.var (.head _))))
        (.binop _ (.var (by hare_mem)) (.const _)))) fun _ _ =>
    .let_ (.binop _ (.binop _ (.binop _ (.var (by hare_mem)) (.const _)) (.const _)) (.const _))
      fun _ _ =>
    .let_ (.binop _
      (.binop _ (.binop _ (.const _) (.var (.head _))) (.binop _ (.var (by hare_mem)) (.const _)))
      (.binop _ (.binop _ (.const _) (.binop _ (.const _) (.var (.head _))))
        (.binop _ (.var (by hare_mem)) (.const _)))) fun _ _ =>
    .let_ (.binop _ (.const _) (.binop _ (.var (by hare_mem)) (.const _))) fun _ _ =>
    .let_ (.binop _ (.const _) (.var (by hare_mem))) fun _ _ =>
    .cast _ (.binop _ (.binop _ (.var (by hare_mem)) (.var (by hare_mem)))
      (.binop _ (.var (.head _)) (.var (by hare_mem))))

public theorem b32DecCharBody_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {retTy : HareTy}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {f₁ : V₁ .u8} {f₂ : V₂ .u8} {c₁ : V₁ .u8} {c₂ : V₂ .u8}
    (hf : ⟨.u8, f₁, f₂⟩ ∈ Gv) (hc : ⟨.u8, c₁, c₂⟩ ∈ Gv) :
    Expr.Wf (retTy := retTy) Gv Gl Gf (b32DecCharBody f₁ c₁) (b32DecCharBody f₂ c₂) := by
  unfold b32DecCharBody
  refine .let_ (.binop _ (.cast _ (.var hf)) (.const _)) fun _ _ =>
    .let_ (.cast _ (.var (by hare_mem))) fun _ _ =>
    .let_ (.binop _ (.binop _ (.binop _ (.binop _ (.const _) (.var (.head _)))
      (.binop _ (.var (.head _)) (.const _))) (.const _)) (.const _)) fun _ _ =>
    .let_ (.binop _ (.binop _ (.binop _ (.binop _ (.const _) (.var (by hare_mem)))
      (.binop _ (.var (by hare_mem)) (.const _))) (.const _)) (.const _)) fun _ _ =>
    .let_ (.binop _ (.var (by hare_mem)) (.var (.head _))) fun _ _ =>
    .let_ (.binop _
      (.binop _ (.binop _ (.const _) (.var (by hare_mem)))
        (.binop _ (.var (by hare_mem)) (.const _)))
      (.binop _ (.binop _ (.const _) (.var (by hare_mem)))
        (.binop _ (.var (by hare_mem)) (.const _)))) fun _ _ =>
    .let_ (.binop _ (.binop _ (.binop _ (.binop _ (.const _) (.var (by hare_mem)))
      (.binop _ (.var (by hare_mem)) (.const _))) (.const _)) (.const _)) fun _ _ =>
    .let_ (.binop _ (.binop _ (.binop _ (.binop _ (.const _) (.var (by hare_mem)))
      (.binop _ (.var (by hare_mem)) (.const _))) (.const _)) (.const _)) fun _ _ =>
    .let_ (.binop _ (.var (by hare_mem)) (.var (.head _))) fun _ _ =>
    .let_ (.binop _
      (.binop _ (.binop _ (.const _) (.var (by hare_mem)))
        (.binop _ (.var (by hare_mem)) (.const _)))
      (.binop _ (.binop _ (.const _) (.var (by hare_mem)))
        (.binop _ (.var (by hare_mem)) (.const _)))) fun _ _ =>
    .let_ (.binop _ (.const _) (.binop _ (.var (by hare_mem)) (.const _))) fun _ _ =>
    .let_ (.binop _ (.const _) (.var (by hare_mem))) fun _ _ =>
    .let_ (.binop _ (.binop _ (.var (by hare_mem)) (.var (by hare_mem)))
      (.binop _ (.var (.head _)) (.var (by hare_mem)))) fun _ _ =>
    .let_ (.binop _ (.binop _ (.var (by hare_mem)) (.var (by hare_mem)))
      (.binop _ (.var (by hare_mem)) (.var (by hare_mem)))) fun _ _ =>
    .binop _ (.binop _ (.var (by hare_mem)) (.const _)) (.binop _ (.var (.head _)) (.const _))

/-! ### 3c. Encoded Length & Strict Decoding Validation Cores -/

/-- Hare Core `b64_encodedlen(usePad, n)`. -/
@[expose] public def b64EncodedLenCore {V L F retTy} (usePad : V .bool) (n : V .size) :
    Expr V L F retTy .size :=
  letₕ q := Builders.div (.var n) (size 3#64);
  letₕ r := Builders.rem (.var n) (size 3#64);
  letₕ sh := .var q <<ₕ u32 2#32;
  letₕ tail :=
    ifₕ (Builders.cmp .eq (.var r) (size 0#64)) thenₕ size 0#64
    elseₕ ifₕ .var usePad thenₕ size 4#64
    elseₕ ifₕ (Builders.cmp .eq (.var r) (size 1#64)) thenₕ size 2#64
    elseₕ size 3#64;
  .var sh +ₕ .var tail

/-- Hare Core `b32_encodedlen(usePad, n)`. -/
@[expose] public def b32EncodedLenCore {V L F retTy} (usePad : V .bool) (n : V .size) :
    Expr V L F retTy .size :=
  letₕ q := Builders.div (.var n) (size 5#64);
  letₕ r := Builders.rem (.var n) (size 5#64);
  letₕ sh := .var q <<ₕ u32 3#32;
  letₕ tail :=
    ifₕ (Builders.cmp .eq (.var r) (size 0#64)) thenₕ size 0#64
    elseₕ ifₕ .var usePad thenₕ size 8#64
    elseₕ ifₕ (Builders.cmp .eq (.var r) (size 1#64)) thenₕ size 2#64
    elseₕ ifₕ (Builders.cmp .eq (.var r) (size 2#64)) thenₕ size 4#64
    elseₕ ifₕ (Builders.cmp .eq (.var r) (size 3#64)) thenₕ size 5#64
    elseₕ size 7#64;
  .var sh +ₕ .var tail

public theorem b64EncodedLenCore_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {retTy : HareTy}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {p₁ : V₁ .bool} {p₂ : V₂ .bool} {n₁ : V₁ .size} {n₂ : V₂ .size}
    (hp : ⟨.bool, p₁, p₂⟩ ∈ Gv) (hn : ⟨.size, n₁, n₂⟩ ∈ Gv) :
    Expr.Wf (retTy := retTy) Gv Gl Gf (b64EncodedLenCore p₁ n₁) (b64EncodedLenCore p₂ n₂) := by
  unfold b64EncodedLenCore
  refine .let_ (.binop _ (.var hn) (.const _)) fun _ _ =>
    .let_ (.binop _ (.var (by hare_mem)) (.const _)) fun _ _ =>
    .let_ (.binop _ (.var (by hare_mem)) (.const _)) fun _ _ =>
    .let_ (.if_ (.binop _ (.var (by hare_mem)) (.const _)) (.const _)
      (.if_ (.var (by repeat (first | exact hp | apply List.Mem.tail))) (.const _)
        (.if_ (.binop _ (.var (by hare_mem)) (.const _)) (.const _) (.const _)))) fun _ _ =>
    .binop _ (.var (by hare_mem)) (.var (.head _))

public theorem b32EncodedLenCore_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {retTy : HareTy}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {p₁ : V₁ .bool} {p₂ : V₂ .bool} {n₁ : V₁ .size} {n₂ : V₂ .size}
    (hp : ⟨.bool, p₁, p₂⟩ ∈ Gv) (hn : ⟨.size, n₁, n₂⟩ ∈ Gv) :
    Expr.Wf (retTy := retTy) Gv Gl Gf (b32EncodedLenCore p₁ n₁) (b32EncodedLenCore p₂ n₂) := by
  unfold b32EncodedLenCore
  refine .let_ (.binop _ (.var hn) (.const _)) fun _ _ =>
    .let_ (.binop _ (.var (by hare_mem)) (.const _)) fun _ _ =>
    .let_ (.binop _ (.var (by hare_mem)) (.const _)) fun _ _ =>
    .let_ (.if_ (.binop _ (.var (by hare_mem)) (.const _)) (.const _)
      (.if_ (.var (by repeat (first | exact hp | apply List.Mem.tail))) (.const _)
        (.if_ (.binop _ (.var (by hare_mem)) (.const _)) (.const _)
          (.if_ (.binop _ (.var (by hare_mem)) (.const _)) (.const _)
            (.if_ (.binop _ (.var (by hare_mem)) (.const _)) (.const _) (.const _))))))
      fun _ _ =>
    .binop _ (.var (by hare_mem)) (.var (.head _))

public theorem b64EncodedLenCore_wp {retTy : HareTy} (usePad : Bool) (n : BitVec 64)
    (m : _root_.Mem 64) (Q : Post .size) (R : Post retTy) (A : AbortPost) :
    Q (BitVec.ofNat 64 (b64EncodedLenNat usePad n.toNat)) m →
      Expr.Wp [] Q R A (b64EncodedLenCore (V := Val) usePad n) m := by
  intro hQ
  unfold b64EncodedLenCore
  dsimp only [Expr.Wp, BinOp.wp, divWp, remWp, shlWp, HareCmp.evalBits, IntTy.isSigned]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hne3 : (3#64 : BitVec 64) ≠ 0#64 := by decide
  have hsh2 : (2#32 : BitVec 32).toNat < IntTy.size.width := by decide
  refine ⟨hne3, hne3, fun r hr => ?_⟩
  rw [hr hsh2]
  unfold evalShlExact
  have hshNat : ((n / 3#64) <<< (2#32).toNat).toNat = ((n.toNat / 3) * 4) % 2 ^ 64 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_udiv, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    change ((n.toNat / 3) <<< 2) % 2 ^ 64 = _
    rw [Nat.shiftLeft_eq, show (2 ^ 2 : Nat) = 4 by decide]
  have hrem : n % 3#64 = BitVec.ofNat 64 (n.toNat % 3) := by
    apply BitVec.eq_of_toNat_eq
    have hn := n.isLt
    rw [BitVec.toNat_umod, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp [Nat.mod_eq_of_lt (by omega : n.toNat % 3 < 2 ^ 64)]
  have hstep : (((n / 3#64) <<< (2#32).toNat) +
      if n % 3#64 == 0#64 then 0#64
      else if usePad = true then 4#64
      else if n % 3#64 == 1#64 then 2#64
      else 3#64) = BitVec.ofNat 64 (b64EncodedLenNat usePad n.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hshNat, hrem]
    have hmod : n.toNat % 3 = 0 ∨ n.toNat % 3 = 1 ∨ n.toNat % 3 = 2 := by omega
    unfold b64EncodedLenNat
    rcases hmod with hr' | hr' | hr' <;> simp only [hr'] <;> cases usePad <;>
      simp [BitVec.toNat_ofNat, Nat.mod_add_mod, Nat.mul_comm]
  rw [← hstep] at hQ
  simp only [IntTy.width]
  constructor
  · intro h0; simp only [h0, ↓reduceIte] at hQ; exact hQ
  · intro h0
    constructor
    · intro hp; simp only [h0, hp, Bool.false_eq_true, ↓reduceIte] at hQ; exact hQ
    · intro hp
      constructor
      · intro h1; simp only [h0, hp, h1, Bool.false_eq_true, ↓reduceIte] at hQ; exact hQ
      · intro h1; simp only [h0, hp, h1, Bool.false_eq_true, ↓reduceIte] at hQ; exact hQ

public theorem b32EncodedLenCore_wp {retTy : HareTy} (usePad : Bool) (n : BitVec 64)
    (m : _root_.Mem 64) (Q : Post .size) (R : Post retTy) (A : AbortPost) :
    Q (BitVec.ofNat 64 (b32EncodedLenNat usePad n.toNat)) m →
      Expr.Wp [] Q R A (b32EncodedLenCore (V := Val) usePad n) m := by
  intro hQ
  unfold b32EncodedLenCore
  dsimp only [Expr.Wp, BinOp.wp, divWp, remWp, shlWp, HareCmp.evalBits, IntTy.isSigned]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hne5 : (5#64 : BitVec 64) ≠ 0#64 := by decide
  have hsh3 : (3#32 : BitVec 32).toNat < IntTy.size.width := by decide
  refine ⟨hne5, hne5, fun r hr => ?_⟩
  rw [hr hsh3]
  unfold evalShlExact
  have hshNat : ((n / 5#64) <<< (3#32).toNat).toNat = ((n.toNat / 5) * 8) % 2 ^ 64 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_udiv, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    change ((n.toNat / 5) <<< 3) % 2 ^ 64 = _
    rw [Nat.shiftLeft_eq, show (2 ^ 3 : Nat) = 8 by decide]
  have hrem : n % 5#64 = BitVec.ofNat 64 (n.toNat % 5) := by
    apply BitVec.eq_of_toNat_eq
    have hn := n.isLt
    rw [BitVec.toNat_umod, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp [Nat.mod_eq_of_lt (by omega : n.toNat % 5 < 2 ^ 64)]
  have hstep : (((n / 5#64) <<< (3#32).toNat) +
      if n % 5#64 == 0#64 then 0#64
      else if usePad = true then 8#64
      else if n % 5#64 == 1#64 then 2#64
      else if n % 5#64 == 2#64 then 4#64
      else if n % 5#64 == 3#64 then 5#64
      else 7#64) = BitVec.ofNat 64 (b32EncodedLenNat usePad n.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hshNat, hrem]
    have hmod : n.toNat % 5 = 0 ∨ n.toNat % 5 = 1 ∨ n.toNat % 5 = 2 ∨
        n.toNat % 5 = 3 ∨ n.toNat % 5 = 4 := by omega
    unfold b32EncodedLenNat
    rcases hmod with hr' | hr' | hr' | hr' | hr' <;> simp only [hr'] <;> cases usePad <;>
      simp [BitVec.toNat_ofNat, Nat.mod_add_mod, Nat.mul_comm]
  rw [← hstep] at hQ
  simp only [IntTy.width]
  constructor
  · intro h0; simp only [h0, ↓reduceIte] at hQ; exact hQ
  · intro h0
    constructor
    · intro hp; simp only [h0, hp, Bool.false_eq_true, ↓reduceIte] at hQ; exact hQ
    · intro hp
      constructor
      · intro h1; simp only [h0, hp, h1, Bool.false_eq_true, ↓reduceIte] at hQ; exact hQ
      · intro h1
        constructor
        · intro h2; simp only [h0, hp, h1, h2, Bool.false_eq_true, ↓reduceIte] at hQ; exact hQ
        · intro h2
          constructor
          · intro h3; simp only [h0, hp, h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at hQ; exact hQ
          · intro h3; simp only [h0, hp, h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at hQ; exact hQ

/-! ### 3d. Clean Slice Index/Store Helpers & Block-Split Pure Lemmas -/

private theorem bv64_add_toNat (a b : BitVec 64) {bound : Nat}
    (hlt : a.toNat + b.toNat < bound) (hb : bound ≤ 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]

public theorem wp_sliceIndex_var {retTy : HareTy} {src : SliceVal} {sbs : List UInt8}
    {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64} {Q : Post .u8} {Qret : Post retTy}
    {A : AbortPost} (idx : BitVec 64)
    (hIdx : idx.toNat < sbs.length) (hm : (sliceBytes src sbs ⋆ R) m)
    (hQ : Q sbs[idx.toNat].toBitVec m) :
    Expr.Wp [] Q Qret A (.sliceIndex (.var (V := Val) src) (.var (V := Val) idx)) m := by
  have hPs := sliceBytes_props_of_sep hm
  dsimp only [Expr.Wp]
  simp only [show idx.toNat < src.len.toNat from hPs.2.1 ▸ hIdx, ↓reduceIte]
  obtain ⟨ps, hps, hlds⟩ := loadHare_sliceBytes hIdx hm
  exact ⟨ps, sbs[idx.toNat].toBitVec, hps, hlds, hQ⟩

public theorem wp_sliceIndex_off {retTy : HareTy} {src : SliceVal} {sbs : List UInt8}
    {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64} {Q : Post .u8} {Qret : Post retTy}
    {A : AbortPost} (base k : BitVec 64)
    (hIdx : base.toNat + k.toNat < sbs.length) (hm : (sliceBytes src sbs ⋆ R) m)
    (hQ : Q sbs[base.toNat + k.toNat].toBitVec m) :
    Expr.Wp [] Q Qret A
      (.sliceIndex (.var (V := Val) src) (.var (V := Val) base +ₕ size k)) m := by
  have hPs := sliceBytes_props_of_sep hm
  have hSum : (base + k).toNat = base.toNat + k.toNat :=
    bv64_add_toNat base k hIdx (Nat.le_of_lt hPs.2.2)
  have hIdx' : (base + k).toNat < sbs.length := hSum ▸ hIdx
  dsimp only [Expr.Wp, BinOp.wp]
  simp only [show (base + k).toNat < src.len.toNat from hPs.2.1 ▸ hIdx', ↓reduceIte]
  obtain ⟨ps, hps, hlds⟩ := loadHare_sliceBytes hIdx' hm
  exact ⟨ps, sbs[(base + k).toNat].toBitVec, hps, hlds, by simpa [hSum] using hQ⟩

private theorem wp_sliceStore_var {retTy : HareTy} {dst : SliceVal} {pref ys : List UInt8}
    {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64} {Q : Post .void} {Qret : Post retTy}
    {A : AbortPost} (idx : BitVec 64) (v : BitVec 8)
    (hIdx : idx.toNat = pref.length) (hy : 1 ≤ ys.length)
    (hm : (sliceBytes dst (pref ++ ys) ⋆ R) m)
    (hCont : ∀ m',
      (sliceBytes dst ((pref ++ [UInt8.ofBitVec v]) ++ ys.drop 1) ⋆ R) m' → Q () m') :
    Expr.Wp [] Q Qret A
      (.sliceStore (.var (V := Val) dst) (.var (V := Val) idx)
        (.var (t := .u8) (V := Val) v)) m := by
  have hPd := sliceBytes_props_of_sep hm
  have hLen : pref.length < (pref ++ ys).length := by simp; omega
  have hIdx' : idx.toNat < (pref ++ ys).length := hIdx ▸ hLen
  dsimp only [Expr.Wp]
  simp only [show idx.toNat < dst.len.toNat from hPd.2.1 ▸ hIdx', ↓reduceIte]
  obtain ⟨pd, hpd, hok, hm1⟩ := store_sliceBytes v hIdx' hm
  refine ⟨pd, hpd, hok, hCont _ ?_⟩
  have hSing := list_set_single_append pref ys hy (UInt8.ofBitVec v)
  simpa [hIdx, hSing] using hm1

public theorem wp_sliceStore_off {retTy : HareTy} {dst : SliceVal} {pref ys : List UInt8}
    {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64} {Q : Post .void} {Qret : Post retTy}
    {A : AbortPost} (base k : BitVec 64) (v : BitVec 8)
    (hIdx : base.toNat + k.toNat = pref.length) (hy : 1 ≤ ys.length)
    (hm : (sliceBytes dst (pref ++ ys) ⋆ R) m)
    (hCont : ∀ m',
      (sliceBytes dst ((pref ++ [UInt8.ofBitVec v]) ++ ys.drop 1) ⋆ R) m' → Q () m') :
    Expr.Wp [] Q Qret A
      (.sliceStore (.var (V := Val) dst) (.var (V := Val) base +ₕ size k)
        (.var (t := .u8) (V := Val) v)) m := by
  have hPd := sliceBytes_props_of_sep hm
  have hLen : pref.length < (pref ++ ys).length := by simp; omega
  have hSum : (base + k).toNat = base.toNat + k.toNat :=
    bv64_add_toNat base k (hIdx ▸ hLen) (Nat.le_of_lt hPd.2.2)
  have hIdx' : (base + k).toNat < (pref ++ ys).length := by omega
  dsimp only [Expr.Wp, BinOp.wp]
  simp only [show (base + k).toNat < dst.len.toNat from hPd.2.1 ▸ hIdx', ↓reduceIte]
  obtain ⟨pd, hpd, hok, hm1⟩ := store_sliceBytes v hIdx' hm
  refine ⟨pd, hpd, hok, hCont _ ?_⟩
  have hSing := list_set_single_append pref ys hy (UInt8.ofBitVec v)
  simpa [hSum, hIdx, hSing] using hm1

/-- Decode `q` full 4-char Base64 blocks at the front of `s`. -/
@[expose] public def b64DecodeFull (isUrl : Bool) : Nat → List UInt8 → Option (List UInt8)
  | 0, _ => some []
  | q + 1, a0 :: a1 :: a2 :: a3 :: rest =>
      match b64DecodeChar isUrl a0, b64DecodeChar isUrl a1,
          b64DecodeChar isUrl a2, b64DecodeChar isUrl a3,
          b64DecodeFull isUrl q rest with
      | some v0, some v1, some v2, some v3, some tl =>
          some (UInt8.ofNat (v0.toNat * 4 + v1.toNat / 16) ::
            UInt8.ofNat (v1.toNat % 16 * 16 + v2.toNat / 4) ::
            UInt8.ofNat (v2.toNat % 4 * 64 + v3.toNat) :: tl)
      | _, _, _, _, _ => none
  | _, _ => none

/-- Decode `q` full 8-char Base32 blocks at the front of `s`. -/
@[expose] public def b32DecodeFull (isHex : Bool) : Nat → List UInt8 → Option (List UInt8)
  | 0, _ => some []
  | q + 1, a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest =>
      match b32DecodeChar isHex a0, b32DecodeChar isHex a1,
          b32DecodeChar isHex a2, b32DecodeChar isHex a3,
          b32DecodeChar isHex a4, b32DecodeChar isHex a5,
          b32DecodeChar isHex a6, b32DecodeChar isHex a7,
          b32DecodeFull isHex q rest with
      | some v0, some v1, some v2, some v3, some v4, some v5, some v6, some v7, some tl =>
          some (UInt8.ofNat (v0.toNat * 8 + v1.toNat / 4) ::
            UInt8.ofNat (v1.toNat % 4 * 64 + v2.toNat * 2 + v3.toNat / 16) ::
            UInt8.ofNat (v3.toNat % 16 * 16 + v4.toNat / 2) ::
            UInt8.ofNat (v4.toNat % 2 * 128 + v5.toNat * 4 + v6.toNat / 8) ::
            UInt8.ofNat (v6.toNat % 8 * 32 + v7.toNat) :: tl)
      | _, _, _, _, _, _, _, _, _ => none
  | _, _ => none

public theorem b64DecodeFull_length (isUrl : Bool) (q : Nat) (s full : List UInt8)
    (h : b64DecodeFull isUrl q s = some full) : full.length = 3 * q := by
  induction q generalizing s full with
  | zero => simp [b64DecodeFull] at h; subst h; rfl
  | succ q ih =>
      cases s with
      | nil => simp [b64DecodeFull] at h
      | cons a0 s1 => cases s1 with
        | nil => simp [b64DecodeFull] at h
        | cons a1 s2 => cases s2 with
          | nil => simp [b64DecodeFull] at h
          | cons a2 s3 => cases s3 with
            | nil => simp [b64DecodeFull] at h
            | cons a3 rest =>
                simp only [b64DecodeFull] at h
                split at h
                · next tl _ _ _ _ hr =>
                    simp only [Option.some.injEq] at h; subst h
                    have := ih rest tl hr; simp [this]; omega
                · contradiction

public theorem b32DecodeFull_length (isHex : Bool) (q : Nat) (s full : List UInt8)
    (h : b32DecodeFull isHex q s = some full) : full.length = 5 * q := by
  induction q generalizing s full with
  | zero => simp [b32DecodeFull] at h; subst h; rfl
  | succ q ih =>
      rcases s with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2,
        _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, rest⟩⟩⟩⟩⟩⟩⟩⟩
      · simp [b32DecodeFull] at h
      · simp [b32DecodeFull] at h
      · simp [b32DecodeFull] at h
      · simp [b32DecodeFull] at h
      · simp [b32DecodeFull] at h
      · simp [b32DecodeFull] at h
      · simp [b32DecodeFull] at h
      · simp [b32DecodeFull] at h
      · simp only [b32DecodeFull] at h
        split at h
        · next tl _ _ _ _ _ _ _ _ hr =>
            simp only [Option.some.injEq] at h; subst h
            have := ih rest tl hr; simp [this]; omega
        · contradiction

public theorem b64DecodeFull_isSome_iff (isUrl : Bool) (q : Nat) (s : List UInt8)
    (hle : 4 * q ≤ s.length) :
    (b64DecodeFull isUrl q s).isSome ↔
      ∀ k, ∀ hk : 4 * k + 3 < s.length, k < q →
        (b64DecodeChar isUrl s[4 * k]).isSome = true ∧
        (b64DecodeChar isUrl s[4 * k + 1]).isSome = true ∧
        (b64DecodeChar isUrl s[4 * k + 2]).isSome = true ∧
        (b64DecodeChar isUrl s[4 * k + 3]).isSome = true := by
  induction q generalizing s with
  | zero => simp [b64DecodeFull]
  | succ q ih =>
      rcases s with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, rest⟩⟩⟩⟩
      all_goals try (simp only [List.length_nil, List.length_cons] at hle; omega)
      have hrest : 4 * q ≤ rest.length := by simp at hle; omega
      have ihr := ih rest hrest
      simp only [b64DecodeFull]
      split
      · next v0 v1 v2 v3 tl h0 h1 h2 h3 hr =>
          have hallR := ihr.mp (by simp [hr])
          simp only [Option.isSome_some, true_iff]
          intro k hk hklt
          cases k with
          | zero => simp [h0, h1, h2, h3]
          | succ k' =>
              have hk4 : 4 * k' + 3 < rest.length := by simp at hk; omega
              simpa [Nat.mul_add, Nat.add_assoc] using hallR k' hk4 (by omega)
      · next hNone =>
          simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
          intro hall
          have hb0 := hall 0 (by simp) (Nat.zero_lt_succ _)
          obtain ⟨v0, h0⟩ := Option.isSome_iff_exists.mp hb0.1
          obtain ⟨v1, h1⟩ := Option.isSome_iff_exists.mp hb0.2.1
          obtain ⟨v2, h2⟩ := Option.isSome_iff_exists.mp hb0.2.2.1
          obtain ⟨v3, h3⟩ := Option.isSome_iff_exists.mp hb0.2.2.2
          obtain ⟨tl, hr⟩ := Option.isSome_iff_exists.mp (ihr.mpr fun k hk hklt => by
            have hS := hall (k + 1) (by simp; omega) (by omega)
            simpa [Nat.mul_add, Nat.add_assoc] using hS)
          exact hNone v0 v1 v2 v3 tl h0 h1 h2 h3 hr

public theorem b32DecodeFull_isSome_iff (isHex : Bool) (q : Nat) (s : List UInt8)
    (hle : 8 * q ≤ s.length) :
    (b32DecodeFull isHex q s).isSome ↔
      ∀ k, ∀ hk : 8 * k + 7 < s.length, k < q →
        (b32DecodeChar isHex s[8 * k]).isSome = true ∧
        (b32DecodeChar isHex s[8 * k + 1]).isSome = true ∧
        (b32DecodeChar isHex s[8 * k + 2]).isSome = true ∧
        (b32DecodeChar isHex s[8 * k + 3]).isSome = true ∧
        (b32DecodeChar isHex s[8 * k + 4]).isSome = true ∧
        (b32DecodeChar isHex s[8 * k + 5]).isSome = true ∧
        (b32DecodeChar isHex s[8 * k + 6]).isSome = true ∧
        (b32DecodeChar isHex s[8 * k + 7]).isSome = true := by
  induction q generalizing s with
  | zero => simp [b32DecodeFull]
  | succ q ih =>
      rcases s with
        _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, rest⟩⟩⟩⟩⟩⟩⟩⟩
      all_goals try (simp only [List.length_nil, List.length_cons] at hle; omega)
      have hrest : 8 * q ≤ rest.length := by simp at hle; omega
      have ihr := ih rest hrest
      simp only [b32DecodeFull]
      split
      · next v0 v1 v2 v3 v4 v5 v6 v7 tl h0 h1 h2 h3 h4 h5 h6 h7 hr =>
          have hallR := ihr.mp (by simp [hr])
          simp only [Option.isSome_some, true_iff]
          intro k hk hklt
          cases k with
          | zero => simp [h0, h1, h2, h3, h4, h5, h6, h7]
          | succ k' =>
              have hk8 : 8 * k' + 7 < rest.length := by simp at hk; omega
              simpa [Nat.mul_add, Nat.add_assoc] using hallR k' hk8 (by omega)
      · next hNone =>
          simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
          intro hall
          have hb0 := hall 0 (by simp) (Nat.zero_lt_succ _)
          obtain ⟨v0, h0⟩ := Option.isSome_iff_exists.mp hb0.1
          obtain ⟨v1, h1⟩ := Option.isSome_iff_exists.mp hb0.2.1
          obtain ⟨v2, h2⟩ := Option.isSome_iff_exists.mp hb0.2.2.1
          obtain ⟨v3, h3⟩ := Option.isSome_iff_exists.mp hb0.2.2.2.1
          obtain ⟨v4, h4⟩ := Option.isSome_iff_exists.mp hb0.2.2.2.2.1
          obtain ⟨v5, h5⟩ := Option.isSome_iff_exists.mp hb0.2.2.2.2.2.1
          obtain ⟨v6, h6⟩ := Option.isSome_iff_exists.mp hb0.2.2.2.2.2.2.1
          obtain ⟨v7, h7⟩ := Option.isSome_iff_exists.mp hb0.2.2.2.2.2.2.2
          obtain ⟨tl, hr⟩ := Option.isSome_iff_exists.mp (ihr.mpr fun k hk hklt => by
            have hS := hall (k + 1) (by simp; omega) (by omega)
            simpa [Nat.mul_add, Nat.add_assoc] using hS)
          exact hNone v0 v1 v2 v3 v4 v5 v6 v7 tl h0 h1 h2 h3 h4 h5 h6 h7 hr

public theorem b64DecodeFull_getBlock (isUrl : Bool) (q : Nat) (s full : List UInt8)
    (h : b64DecodeFull isUrl q s = some full) {i : Nat} (hi : i < q) :
    ∃ (hiS : 4 * i + 3 < s.length) (hiF : 3 * i + 2 < full.length) (v0 v1 v2 v3 : UInt8),
      b64DecodeChar isUrl s[4 * i] = some v0 ∧
      b64DecodeChar isUrl s[4 * i + 1] = some v1 ∧
      b64DecodeChar isUrl s[4 * i + 2] = some v2 ∧
      b64DecodeChar isUrl s[4 * i + 3] = some v3 ∧
      full[3 * i] = UInt8.ofNat (v0.toNat * 4 + v1.toNat / 16) ∧
      full[3 * i + 1] = UInt8.ofNat (v1.toNat % 16 * 16 + v2.toNat / 4) ∧
      full[3 * i + 2] = UInt8.ofNat (v2.toNat % 4 * 64 + v3.toNat) := by
  induction q generalizing s full i with
  | zero => cases hi
  | succ q ih =>
      rcases s with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, rest⟩⟩⟩⟩ <;>
        simp only [b64DecodeFull] at h
      all_goals try cases h
      split at h
      · next v0 v1 v2 v3 tl h0 h1 h2 h3 hr =>
          simp only [Option.some.injEq] at h; subst h
          cases i with
          | zero =>
              exact ⟨by simp, by simp, v0, v1, v2, v3, h0, h1, h2, h3, rfl, rfl, rfl⟩
          | succ i' =>
              obtain ⟨hiS, hiF, w0, w1, w2, w3, hw0, hw1, hw2, hw3, he0, he1, he2⟩ :=
                ih rest tl hr (i := i') (by omega)
              refine ⟨by simp; omega, by simp; omega, w0, w1, w2, w3,
                ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                simp only [Nat.mul_add, Nat.add_assoc, List.getElem_cons_succ]
              · exact hw0
              · exact hw1
              · exact hw2
              · exact hw3
              · exact he0
              · exact he1
              · exact he2
      · contradiction

public theorem b32DecodeFull_getBlock (isHex : Bool) (q : Nat) (s full : List UInt8)
    (h : b32DecodeFull isHex q s = some full) {i : Nat} (hi : i < q) :
    ∃ (hiS : 8 * i + 7 < s.length) (hiF : 5 * i + 4 < full.length)
      (v0 v1 v2 v3 v4 v5 v6 v7 : UInt8),
      b32DecodeChar isHex s[8 * i] = some v0 ∧
      b32DecodeChar isHex s[8 * i + 1] = some v1 ∧
      b32DecodeChar isHex s[8 * i + 2] = some v2 ∧
      b32DecodeChar isHex s[8 * i + 3] = some v3 ∧
      b32DecodeChar isHex s[8 * i + 4] = some v4 ∧
      b32DecodeChar isHex s[8 * i + 5] = some v5 ∧
      b32DecodeChar isHex s[8 * i + 6] = some v6 ∧
      b32DecodeChar isHex s[8 * i + 7] = some v7 ∧
      full[5 * i] = UInt8.ofNat (v0.toNat * 8 + v1.toNat / 4) ∧
      full[5 * i + 1] = UInt8.ofNat (v1.toNat % 4 * 64 + v2.toNat * 2 + v3.toNat / 16) ∧
      full[5 * i + 2] = UInt8.ofNat (v3.toNat % 16 * 16 + v4.toNat / 2) ∧
      full[5 * i + 3] = UInt8.ofNat (v4.toNat % 2 * 128 + v5.toNat * 4 + v6.toNat / 8) ∧
      full[5 * i + 4] = UInt8.ofNat (v6.toNat % 8 * 32 + v7.toNat) := by
  induction q generalizing s full i with
  | zero => cases hi
  | succ q ih =>
      rcases s with
        _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, rest⟩⟩⟩⟩⟩⟩⟩⟩
      all_goals simp only [b32DecodeFull] at h
      all_goals try cases h
      split at h
      · next v0 v1 v2 v3 v4 v5 v6 v7 tl h0 h1 h2 h3 h4 h5 h6 h7 hr =>
          simp only [Option.some.injEq] at h; subst h
          cases i with
          | zero =>
              exact ⟨by simp, by simp, v0, v1, v2, v3, v4, v5, v6, v7,
                h0, h1, h2, h3, h4, h5, h6, h7, rfl, rfl, rfl, rfl, rfl⟩
          | succ i' =>
              obtain ⟨hiS, hiF, w0, w1, w2, w3, w4, w5, w6, w7,
                hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, he0, he1, he2, he3, he4⟩ :=
                ih rest tl hr (i := i') (by omega)
              refine ⟨by simp; omega, by simp; omega, w0, w1, w2, w3, w4, w5, w6, w7,
                ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · simpa [Nat.mul_add, Nat.add_assoc] using hw0
              · simpa [Nat.mul_add, Nat.add_assoc] using hw1
              · simpa [Nat.mul_add, Nat.add_assoc] using hw2
              · simpa [Nat.mul_add, Nat.add_assoc] using hw3
              · simpa [Nat.mul_add, Nat.add_assoc] using hw4
              · simpa [Nat.mul_add, Nat.add_assoc] using hw5
              · simpa [Nat.mul_add, Nat.add_assoc] using hw6
              · simpa [Nat.mul_add, Nat.add_assoc] using hw7
              · simpa [Nat.mul_add, Nat.add_assoc] using he0
              · simpa [Nat.mul_add] using he1
              · simpa [Nat.mul_add, Nat.add_assoc] using he2
              · simpa [Nat.mul_add] using he3
              · simpa [Nat.mul_add, Nat.add_assoc] using he4
      · contradiction

public theorem b64DecodeBytes_split (isUrl usePad : Bool) (s : List UInt8)
    (hne : s ≠ []) (hv : if usePad then s.length % 4 = 0 else s.length % 4 ≠ 1) :
    let q := if usePad then s.length / 4 - 1 else s.length / 4
    b64DecodeBytes isUrl usePad s =
      match b64DecodeFull isUrl q s, b64DecodeBytes isUrl usePad (s.drop (4 * q)) with
      | some pref, some suf => some (pref ++ suf)
      | _, _ => none := by
  match s with
  | [] => exact absurd rfl hne
  | [a0] => cases usePad <;> simp at hv
  | [a0, a1] =>
      cases usePad
      · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil,
          show (2 : Nat) / 4 = 0 by decide, Nat.mul_zero, List.drop_zero, b64DecodeFull]
        cases b64DecodeBytes isUrl false [a0, a1] <;> rfl
      · simp at hv
  | [a0, a1, a2] =>
      cases usePad
      · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil,
          show (3 : Nat) / 4 = 0 by decide, Nat.mul_zero, List.drop_zero, b64DecodeFull]
        cases b64DecodeBytes isUrl false [a0, a1, a2] <;> rfl
      · simp at hv
  | a0 :: a1 :: a2 :: a3 :: rest =>
      by_cases hcond : rest = [] ∧ usePad = true
      · rcases hcond with ⟨rfl, rfl⟩
        simp only [↓reduceIte, List.length_cons, List.length_nil,
          show (4 : Nat) / 4 - 1 = 0 by decide, Nat.mul_zero, List.drop_zero, b64DecodeFull]
        cases b64DecodeBytes isUrl true [a0, a1, a2, a3] <;> rfl
      · have hnot : (rest.isEmpty && usePad) = false := by
          cases rest <;> cases usePad <;> simp_all
        have hlenRest : rest ≠ [] →
            if usePad then rest.length % 4 = 0 else rest.length % 4 ≠ 1 := by
          intro _; cases usePad <;> simp at hv ⊢ <;> omega
        cases rest with
        | nil =>
            have hp : usePad = false := by cases usePad <;> simp_all
            subst hp
            simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil,
              show (4 : Nat) / 4 = 1 by decide, Nat.mul_one, List.drop_succ_cons, List.drop_zero,
              b64DecodeFull, b64DecodeBytes, List.isEmpty_nil, Bool.and_false]
            cases b64DecodeChar isUrl a0 <;> cases b64DecodeChar isUrl a1 <;>
              cases b64DecodeChar isUrl a2 <;> cases b64DecodeChar isUrl a3 <;> rfl
        | cons x xs =>
            have hrne : (x :: xs) ≠ [] := List.cons_ne_nil _ _
            have ih := b64DecodeBytes_split isUrl usePad (x :: xs) hrne (hlenRest hrne)
            have hq : (if usePad then (a0 :: a1 :: a2 :: a3 :: x :: xs).length / 4 - 1
                else (a0 :: a1 :: a2 :: a3 :: x :: xs).length / 4) =
                (if usePad then (x :: xs).length / 4 - 1 else (x :: xs).length / 4) + 1 := by
              cases usePad <;> simp_all <;> omega
            dsimp only
            rw [hq]
            have hdropEq : (a0 :: a1 :: a2 :: a3 :: x :: xs).drop
                (4 * ((if usePad then (x :: xs).length / 4 - 1 else (x :: xs).length / 4) + 1)) =
                (x :: xs).drop
                  (4 * (if usePad then (x :: xs).length / 4 - 1 else (x :: xs).length / 4)) := by
              rw [Nat.mul_add, Nat.mul_one, Nat.add_comm, ← List.drop_drop]; rfl
            rw [hdropEq]
            simp only [b64DecodeBytes, hnot, Bool.false_eq_true, ↓reduceIte, b64DecodeFull, ih]
            cases b64DecodeChar isUrl a0 <;> cases b64DecodeChar isUrl a1 <;>
              cases b64DecodeChar isUrl a2 <;> cases b64DecodeChar isUrl a3 <;>
              cases b64DecodeFull isUrl _ (x :: xs) <;>
              cases b64DecodeBytes isUrl usePad ((x :: xs).drop _) <;> rfl

public theorem b32DecodeBytes_split (isHex usePad : Bool) (s : List UInt8)
    (hne : s ≠ [])
    (hv : if usePad then s.length % 8 = 0
      else s.length % 8 ≠ 1 ∧ s.length % 8 ≠ 3 ∧ s.length % 8 ≠ 6) :
    let q := if usePad then s.length / 8 - 1 else s.length / 8
    b32DecodeBytes isHex usePad s =
      match b32DecodeFull isHex q s, b32DecodeBytes isHex usePad (s.drop (8 * q)) with
      | some pref, some suf => some (pref ++ suf)
      | _, _ => none := by
  match s with
  | [] => exact absurd rfl hne
  | [_] => cases usePad <;> simp at hv
  | [a0, a1] =>
      cases usePad
      · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil,
          show (2 : Nat) / 8 = 0 by decide, Nat.mul_zero, List.drop_zero, b32DecodeFull]
        cases b32DecodeBytes isHex false [a0, a1] <;> rfl
      · simp at hv
  | [_, _, _] => cases usePad <;> simp at hv
  | [a0, a1, a2, a3] =>
      cases usePad
      · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil,
          show (4 : Nat) / 8 = 0 by decide, Nat.mul_zero, List.drop_zero, b32DecodeFull]
        cases b32DecodeBytes isHex false [a0, a1, a2, a3] <;> rfl
      · simp at hv
  | [a0, a1, a2, a3, a4] =>
      cases usePad
      · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil,
          show (5 : Nat) / 8 = 0 by decide, Nat.mul_zero, List.drop_zero, b32DecodeFull]
        cases b32DecodeBytes isHex false [a0, a1, a2, a3, a4] <;> rfl
      · simp at hv
  | [_, _, _, _, _, _] => cases usePad <;> simp at hv
  | [a0, a1, a2, a3, a4, a5, a6] =>
      cases usePad
      · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil,
          show (7 : Nat) / 8 = 0 by decide, Nat.mul_zero, List.drop_zero, b32DecodeFull]
        cases b32DecodeBytes isHex false [a0, a1, a2, a3, a4, a5, a6] <;> rfl
      · simp at hv
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest =>
      by_cases hcond : rest = [] ∧ usePad = true
      · rcases hcond with ⟨rfl, rfl⟩
        simp only [↓reduceIte, List.length_cons, List.length_nil,
          show (8 : Nat) / 8 - 1 = 0 by decide, Nat.mul_zero, List.drop_zero, b32DecodeFull]
        cases b32DecodeBytes isHex true [a0, a1, a2, a3, a4, a5, a6, a7] <;> rfl
      · have hnot : (rest.isEmpty && usePad) = false := by
          cases rest <;> cases usePad <;> simp_all
        have hlenRest : rest ≠ [] → if usePad then rest.length % 8 = 0
            else rest.length % 8 ≠ 1 ∧ rest.length % 8 ≠ 3 ∧ rest.length % 8 ≠ 6 := by
          intro _; cases usePad <;> simp at hv ⊢ <;> omega
        cases rest with
        | nil =>
            have hp : usePad = false := by cases usePad <;> simp_all
            subst hp
            simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil,
              show (8 : Nat) / 8 = 1 by decide, Nat.mul_one, List.drop_succ_cons, List.drop_zero,
              b32DecodeFull, b32DecodeBytes, List.isEmpty_nil, Bool.and_false]
            cases b32DecodeChar isHex a0 <;> cases b32DecodeChar isHex a1 <;>
              cases b32DecodeChar isHex a2 <;> cases b32DecodeChar isHex a3 <;>
              cases b32DecodeChar isHex a4 <;> cases b32DecodeChar isHex a5 <;>
              cases b32DecodeChar isHex a6 <;> cases b32DecodeChar isHex a7 <;> rfl
        | cons x xs =>
            have hrne : (x :: xs) ≠ [] := List.cons_ne_nil _ _
            have ih := b32DecodeBytes_split isHex usePad (x :: xs) hrne (hlenRest hrne)
            have hq : (if usePad then
                  (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: x :: xs).length / 8 - 1
                else (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: x :: xs).length / 8) =
                (if usePad then (x :: xs).length / 8 - 1 else (x :: xs).length / 8) + 1 := by
              cases usePad <;> simp_all <;> omega
            dsimp only
            rw [hq]
            have hdropEq : (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: x :: xs).drop
                (8 * ((if usePad then (x :: xs).length / 8 - 1 else (x :: xs).length / 8) + 1)) =
                (x :: xs).drop
                  (8 * (if usePad then (x :: xs).length / 8 - 1 else (x :: xs).length / 8)) := by
              rw [Nat.mul_add, Nat.mul_one, Nat.add_comm, ← List.drop_drop]; rfl
            rw [hdropEq]
            simp only [b32DecodeBytes, hnot, Bool.false_eq_true, ↓reduceIte, b32DecodeFull, ih]
            cases b32DecodeChar isHex a0 <;> cases b32DecodeChar isHex a1 <;>
              cases b32DecodeChar isHex a2 <;> cases b32DecodeChar isHex a3 <;>
              cases b32DecodeChar isHex a4 <;> cases b32DecodeChar isHex a5 <;>
              cases b32DecodeChar isHex a6 <;> cases b32DecodeChar isHex a7 <;>
              cases b32DecodeFull isHex _ (x :: xs) <;>
              cases b32DecodeBytes isHex usePad ((x :: xs).drop _) <;> rfl

/-! ## 4. Encode, Decode, Validation Cores & `base64Mod` (`<= std3`) -/


end LeanQbe.T.Frontend.Hare.Std
