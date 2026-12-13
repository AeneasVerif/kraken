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

private theorem flags_alt16_cases (flags : BitVec 8) :
    ((flags.setWidth 16 &&& 1#16) = 0#16 ∧ ((flags &&& 1#8) != 0#8) = false) ∨
    ((flags.setWidth 16 &&& 1#16) = 1#16 ∧ ((flags &&& 1#8) != 0#8) = true) := by
  have hfLt : flags.toNat < 2 ^ 16 := by omega
  have h16 : (flags.setWidth 16 &&& 1#16).toNat = flags.toNat % 2 := by
    rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfLt,
      show (1 % 2 ^ 16 : Nat) = 1 by decide, Nat.and_one_is_mod]
  have h8 : (flags &&& 1#8).toNat = flags.toNat % 2 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (1 % 2 ^ 8 : Nat) = 1 by decide,
      Nat.and_one_is_mod]
  rcases (show flags.toNat % 2 = 0 ∨ flags.toNat % 2 = 1 by omega) with h | h
  · left
    have h16' : flags.setWidth 16 &&& 1#16 = 0#16 := BitVec.eq_of_toNat_eq (h16.trans h)
    have h8' : flags &&& 1#8 = 0#8 := BitVec.eq_of_toNat_eq (h8.trans h)
    exact ⟨h16', by rw [h8']; rfl⟩
  · right
    have h16' : flags.setWidth 16 &&& 1#16 = 1#16 := BitVec.eq_of_toNat_eq (h16.trans h)
    have h8' : flags &&& 1#8 = 1#8 := BitVec.eq_of_toNat_eq (h8.trans h)
    exact ⟨h16', by rw [h8']; rfl⟩

private theorem encCharBV_eq_of_fin {k : Nat} (hk : k ≤ 8)
    (encBV : BitVec 16 → BitVec 16 → BitVec 8) (encSpec : Bool → Nat → UInt8)
    (hMod : ∀ b n, encSpec b (n % 2 ^ k) = encSpec b n)
    (hCheck : ∀ f : Fin 2, ∀ i : Fin (2 ^ k),
      encBV (BitVec.ofNat 16 f.1) (BitVec.ofNat 16 i.1) = (encSpec (f.1 != 0) i.1).toBitVec)
    (flags d : BitVec 8) :
    encBV (flags.setWidth 16 &&& 1#16) (d.setWidth 16 &&& BitVec.ofNat 16 (2 ^ k - 1)) =
      (encSpec ((flags &&& 1#8) != 0#8) d.toNat).toBitVec := by
  have hk16 : 2 ^ k ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) (by omega)
  have hmLt16 : 2 ^ k - 1 < 2 ^ 16 := Nat.lt_of_lt_of_le
    (Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos) hk16
  have hdm : (d.setWidth 16 &&& BitVec.ofNat 16 (2 ^ k - 1)).toNat = d.toNat % 2 ^ k := by
    rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : d.toNat < 2 ^ 16), Nat.mod_eq_of_lt hmLt16,
      Nat.and_two_pow_sub_one_eq_mod]
  have hdLt : d.toNat % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  have hdEq : d.setWidth 16 &&& BitVec.ofNat 16 (2 ^ k - 1) =
      BitVec.ofNat 16 (d.toNat % 2 ^ k) :=
    BitVec.eq_of_toNat_eq (by
      rw [hdm, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hdLt hk16)])
  rw [hdEq, ← hMod ((flags &&& 1#8) != 0#8) d.toNat]
  rcases flags_alt16_cases flags with ⟨h16, h8⟩ | ⟨h16, h8⟩
  · rw [h16, h8]; exact hCheck ⟨0, by decide⟩ ⟨d.toNat % 2 ^ k, hdLt⟩
  · rw [h16, h8]; exact hCheck ⟨1, by decide⟩ ⟨d.toNat % 2 ^ k, hdLt⟩

private theorem b64EncCharBV_eq (flags d : BitVec 8) :
    b64EncCharBV (flags.setWidth 16 &&& 1#16) (d.setWidth 16 &&& 63#16) =
      (b64EncodeChar ((flags &&& 1#8) != 0#8) d.toNat).toBitVec :=
  encCharBV_eq_of_fin (k := 6) (by decide) b64EncCharBV b64EncodeChar
    (fun _ _ => by dsimp only [b64EncodeChar]; rw [Nat.mod_mod]) (by decide) flags d

private theorem b32EncCharBV_eq (flags d : BitVec 8) :
    b32EncCharBV (flags.setWidth 16 &&& 1#16) (d.setWidth 16 &&& 31#16) =
      (b32EncodeChar ((flags &&& 1#8) != 0#8) d.toNat).toBitVec :=
  encCharBV_eq_of_fin (k := 5) (by decide) b32EncCharBV b32EncodeChar
    (fun _ _ => by dsimp only [b32EncodeChar]; rw [Nat.mod_mod]) (by decide) flags d

private theorem decCharPackedBV_eq_of_fin256
    (packedFn : BitVec 16 → BitVec 16 → BitVec 16) (valMask : BitVec 16)
    (decFn : Bool → UInt8 → Option UInt8)
    (h256 : ∀ i : Fin 256,
      let v := BitVec.ofNat 8 i.1
      let p0 := packedFn 0#16 (v.setWidth 16)
      let p1 := packedFn 1#16 (v.setWidth 16)
      ((p0 &&& 0x100#16) == 0#16) = !(decFn false (UInt8.ofBitVec v)).isSome ∧
      (match decFn false (UInt8.ofBitVec v) with
       | none => true
       | some d => (p0 &&& valMask).setWidth 8 == d.toBitVec) = true ∧
      ((p1 &&& 0x100#16) == 0#16) = !(decFn true (UInt8.ofBitVec v)).isSome ∧
      (match decFn true (UInt8.ofBitVec v) with
       | none => true
       | some d => (p1 &&& valMask).setWidth 8 == d.toBitVec) = true)
    (flags c : BitVec 8) :
    let packed := packedFn (flags.setWidth 16 &&& 1#16) (c.setWidth 16)
    let isAlt := (flags &&& 1#8) != 0#8
    ((packed &&& 0x100#16) == 0#16) = !(decFn isAlt (UInt8.ofBitVec c)).isSome ∧
      ∀ d, decFn isAlt (UInt8.ofBitVec c) = some d →
        (packed &&& valMask).setWidth 8 = d.toBitVec := by
  have hf := h256 ⟨c.toNat, c.isLt⟩
  dsimp only at hf ⊢
  have hc : BitVec.ofNat 8 c.toNat = c :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt c.isLt])
  rw [hc] at hf
  rcases flags_alt16_cases flags with ⟨h16, h8⟩ | ⟨h16, h8⟩
  · rw [h16, h8]
    refine ⟨hf.1, fun d hd => ?_⟩
    have h2 := hf.2.1; rw [hd] at h2; exact eq_of_beq h2
  · rw [h16, h8]
    refine ⟨hf.2.2.1, fun d hd => ?_⟩
    have h2 := hf.2.2.2; rw [hd] at h2; exact eq_of_beq h2

public theorem b64DecCharPackedBV_eq (flags c : BitVec 8) :
    let packed := b64DecCharPackedBV (flags.setWidth 16 &&& 1#16) (c.setWidth 16)
    let isUrl := (flags &&& 1#8) != 0#8
    ((packed &&& 0x100#16) == 0#16) = !(b64DecodeChar isUrl (UInt8.ofBitVec c)).isSome ∧
      ∀ d, b64DecodeChar isUrl (UInt8.ofBitVec c) = some d →
        (packed &&& 0x3f#16).setWidth 8 = d.toBitVec :=
  decCharPackedBV_eq_of_fin256 b64DecCharPackedBV 0x3f#16 b64DecodeChar
    (forall_fin256 _ (by decide)) flags c

public theorem b32DecCharPackedBV_eq (flags c : BitVec 8) :
    let packed := b32DecCharPackedBV (flags.setWidth 16 &&& 1#16) (c.setWidth 16)
    let isHex := (flags &&& 1#8) != 0#8
    ((packed &&& 0x100#16) == 0#16) = !(b32DecodeChar isHex (UInt8.ofBitVec c)).isSome ∧
      ∀ d, b32DecodeChar isHex (UInt8.ofBitVec c) = some d →
        (packed &&& 0x1f#16).setWidth 8 = d.toBitVec :=
  decCharPackedBV_eq_of_fin256 b32DecCharPackedBV 0x1f#16 b32DecodeChar
    (forall_fin256 _ (by decide)) flags c

public theorem b32DecCharPackedBV_mask63 (fl c : BitVec 8) :
    have isHex := (fl &&& 1#8) != 0#8
    ∀ d, b32DecodeChar isHex ⟨c⟩ = some d →
      (b32DecCharPackedBV (fl.setWidth 16 &&& 1#16) (c.setWidth 16) &&& 0x3f#16).setWidth 8 =
        d.toBitVec ∧ d.toNat < 64 := by
  intro isHex d hd
  have h1 := (b32DecCharPackedBV_eq fl c).2 d hd
  have hMask : (b32DecCharPackedBV (fl.setWidth 16 &&& 1#16) (c.setWidth 16) &&& 0x3f#16) =
      (b32DecCharPackedBV (fl.setWidth 16 &&& 1#16) (c.setWidth 16) &&& 0x1f#16) := by
    dsimp only [b32DecCharPackedBV]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hb : ∀ j : Fin 16, j.val ≠ 5 →
        (0x3f#16 : BitVec 16).getLsbD j.val = (0x1f#16 : BitVec 16).getLsbD j.val := by decide
    by_cases hi5 : i = 5
    · subst hi5; simp
    · simp [BitVec.getLsbD_and, hb ⟨i, hi⟩ hi5]
  exact ⟨hMask ▸ h1, Nat.lt_trans (b32EncodeChar_decodeChar isHex ⟨c⟩ d hd).2 (by decide)⟩

private theorem shrWp_u16_15 {x : BitVec 16} {P : BitVec 16 → Prop} :
    shrWp .u16 .u32 x 15#32 P ↔ P (x >>> 15) := by
  dsimp only [shrWp, evalShrExact, IntTy.isSigned, IntTy.width]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact ⟨fun h => h _ (fun _ => rfl), fun h _ hr => hr (by decide) ▸ h⟩

private theorem shlWp_u16_1 {x : BitVec 16} {P : BitVec 16 → Prop} :
    shlWp .u16 .u32 x 1#32 P ↔ P (x <<< 1) := by
  dsimp only [shlWp, evalShlExact, IntTy.isSigned, IntTy.width]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact ⟨fun h => h _ (fun _ => rfl), fun h _ hr => hr (by decide) ▸ h⟩

private theorem shlWp_u16_8 {x : BitVec 16} {P : BitVec 16 → Prop} :
    shlWp .u16 .u32 x 8#32 P ↔ P (x <<< 8) := by
  dsimp only [shlWp, evalShlExact, IntTy.isSigned, IntTy.width]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact ⟨fun h => h _ (fun _ => rfl), fun h _ hr => hr (by decide) ▸ h⟩

public theorem b64EncCharBody_wp {retTy : HareTy} (flags d : BitVec 8) (m : _root_.Mem 64)
    (Q : Post .u8) (R : Post retTy) (A : AbortPost) :
    Expr.Wp [] Q R A (b64EncCharBody (V := Val) flags d) m ↔
      Q (b64EncodeChar ((flags &&& 1#8) != 0#8) d.toNat).toBitVec m := by
  unfold b64EncCharBody
  dsimp only [Expr.Wp, BinOp.wp, CastOp.wp, evalIntCast, IntTy.isSigned, IntTy.width]
  simp only [Bool.false_eq_true, ↓reduceIte, shrWp_u16_15, shlWp_u16_1]
  rw [← b64EncCharBV_eq]; rfl

public theorem b64DecCharBody_wp {retTy : HareTy} (flags c : BitVec 8) (m : _root_.Mem 64)
    (Q : Post .u16) (R : Post retTy) (A : AbortPost) :
    Expr.Wp [] Q R A (b64DecCharBody (V := Val) flags c) m ↔
      Q (b64DecCharPackedBV (flags.setWidth 16 &&& 1#16) (c.setWidth 16)) m := by
  unfold b64DecCharBody
  dsimp only [Expr.Wp, BinOp.wp, CastOp.wp, evalIntCast, IntTy.isSigned, IntTy.width]
  simp only [Bool.false_eq_true, ↓reduceIte, shrWp_u16_15, shlWp_u16_1, shlWp_u16_8]
  rfl

public theorem b32EncCharBody_wp {retTy : HareTy} (flags d : BitVec 8) (m : _root_.Mem 64)
    (Q : Post .u8) (R : Post retTy) (A : AbortPost) :
    Expr.Wp [] Q R A (b32EncCharBody (V := Val) flags d) m ↔
      Q (b32EncodeChar ((flags &&& 1#8) != 0#8) d.toNat).toBitVec m := by
  unfold b32EncCharBody
  dsimp only [Expr.Wp, BinOp.wp, CastOp.wp, evalIntCast, IntTy.isSigned, IntTy.width]
  simp only [Bool.false_eq_true, ↓reduceIte, shrWp_u16_15]
  rw [← b32EncCharBV_eq]; rfl

public theorem b32DecCharBody_wp {retTy : HareTy} (flags c : BitVec 8) (m : _root_.Mem 64)
    (Q : Post .u16) (R : Post retTy) (A : AbortPost) :
    Expr.Wp [] Q R A (b32DecCharBody (V := Val) flags c) m ↔
      Q (b32DecCharPackedBV (flags.setWidth 16 &&& 1#16) (c.setWidth 16)) m := by
  unfold b32DecCharBody
  dsimp only [Expr.Wp, BinOp.wp, CastOp.wp, evalIntCast, IntTy.isSigned, IntTy.width]
  simp only [Bool.false_eq_true, ↓reduceIte, shrWp_u16_15, shlWp_u16_8]
  rfl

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

/-! ### 3c. Encoded Length Cores & Shared Conditional WP Helper -/

/-- Branch-stepping WP rule for `ifₕ (x == k) thenₕ size v elseₕ e`. -/
public theorem wp_if_cmpEq_size {retTy : HareTy} {ρ : _} {Q : Post .size} {Qret : Post retTy}
    {A : AbortPost} (x k v : Val .size)
    (e : Expr Val Label FnSpec retTy .size) (m : _root_.Mem 64) {ve : Val .size}
    (he : ∀ Q' : Post .size, Q' ve m → Expr.Wp ρ Q' Qret A e m)
    (hQ : Q (if x == k then v else ve) m) :
    Expr.Wp ρ Q Qret A
      (ifₕ (Builders.cmp .eq (.var x) (size k)) thenₕ (size v) elseₕ e) m := by
  dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]
  exact ⟨fun h => by simpa only [h, ↓reduceIte] using hQ,
    fun h => he Q (by simpa only [h, Bool.false_eq_true, ↓reduceIte] using hQ)⟩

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

private theorem wp_if_bool_size {retTy : HareTy} {ρ : _} {Q : Post .size} {Qret : Post retTy}
    {A : AbortPost} (b : Bool) (v : BitVec 64)
    (e : Expr Val Label FnSpec retTy .size) (m : _root_.Mem 64) {ve : BitVec 64}
    (he : ∀ Q' : Post .size, Q' ve m → Expr.Wp ρ Q' Qret A e m)
    (hQ : Q (if b then v else ve) m) :
    Expr.Wp ρ Q Qret A (ifₕ .var b thenₕ size v elseₕ e) m := by
  cases b
  · exact wp_if_false rfl (he Q (by simpa only [Bool.false_eq_true, ↓reduceIte] using hQ))
  · exact wp_if_true rfl (wp_const (t := .size) v m (by simpa only [↓reduceIte] using hQ))

public theorem b64EncodedLenCore_wp {retTy : HareTy} (usePad : Bool) (n : BitVec 64)
    (m : _root_.Mem 64) (Q : Post .size) (R : Post retTy) (A : AbortPost) :
    Q (BitVec.ofNat 64 (b64EncodedLenNat usePad n.toNat)) m →
      Expr.Wp [] Q R A (b64EncodedLenCore (V := Val) usePad n) m := by
  intro hQ
  unfold b64EncodedLenCore
  refine wp_let (wp_divSize n 3#64 (by decide) m ?_)
  refine wp_let (wp_remSize n 3#64 (by decide) m ?_)
  refine wp_let (wp_shlConst (n / 3#64) 2#32 (by decide) m ?_)
  refine wp_let (wp_if_cmpEq_size (n % 3#64) 0#64 0#64 _ m
    (fun _ => wp_if_bool_size usePad 4#64 _ m
      (fun _ => wp_if_cmpEq_size (n % 3#64) 1#64 2#64 _ m
        (fun _ => wp_const (t := .size) 3#64 m))) ?_)
  refine wp_addSize _ _ m ?_
  have hsh : ((n / 3#64) <<< (2#32).toNat).toNat = ((n.toNat / 3) * 4) % 2 ^ 64 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_udiv]
    change ((n.toNat / 3) <<< 2) % 2 ^ 64 = _
    rw [Nat.shiftLeft_eq]
  have hrem : n % 3#64 = BitVec.ofNat 64 (n.toNat % 3) :=
    BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_umod, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        show (3 : Nat) % 2 ^ 64 = 3 by decide,
        Nat.mod_eq_of_lt (show n.toNat % 3 < 2 ^ 64 by omega)])
  suffices hEq : ((n / 3#64) <<< (2#32).toNat) +
      (if n % 3#64 == 0#64 then 0#64 else if usePad then 4#64
        else if n % 3#64 == 1#64 then 2#64 else 3#64) =
      BitVec.ofNat 64 (b64EncodedLenNat usePad n.toNat) by rwa [hEq]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, hsh, hrem]
  dsimp only [b64EncodedLenNat]
  rcases (show n.toNat % 3 = 0 ∨ n.toNat % 3 = 1 ∨ n.toNat % 3 = 2 by omega) with h | h | h <;>
    rw [h] <;> cases usePad <;>
    simp only [BitVec.toNat_ofNat, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
      show (1#64 == 0#64) = false by decide, show (2#64 == 0#64) = false by decide,
      show (2#64 == 1#64) = false by decide, Nat.mod_add_mod] <;> rfl

public theorem b32EncodedLenCore_wp {retTy : HareTy} (usePad : Bool) (n : BitVec 64)
    (m : _root_.Mem 64) (Q : Post .size) (R : Post retTy) (A : AbortPost) :
    Q (BitVec.ofNat 64 (b32EncodedLenNat usePad n.toNat)) m →
      Expr.Wp [] Q R A (b32EncodedLenCore (V := Val) usePad n) m := by
  intro hQ
  unfold b32EncodedLenCore
  refine wp_let (wp_divSize n 5#64 (by decide) m ?_)
  refine wp_let (wp_remSize n 5#64 (by decide) m ?_)
  refine wp_let (wp_shlConst (n / 5#64) 3#32 (by decide) m ?_)
  refine wp_let (wp_if_cmpEq_size (n % 5#64) 0#64 0#64 _ m
    (fun _ => wp_if_bool_size usePad 8#64 _ m
      (fun _ => wp_if_cmpEq_size (n % 5#64) 1#64 2#64 _ m
        (fun _ => wp_if_cmpEq_size (n % 5#64) 2#64 4#64 _ m
          (fun _ => wp_if_cmpEq_size (n % 5#64) 3#64 5#64 _ m
            (fun _ => wp_const (t := .size) 7#64 m))))) ?_)
  refine wp_addSize _ _ m ?_
  have hsh : ((n / 5#64) <<< (3#32).toNat).toNat = ((n.toNat / 5) * 8) % 2 ^ 64 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_udiv]
    change ((n.toNat / 5) <<< 3) % 2 ^ 64 = _
    rw [Nat.shiftLeft_eq]
  have hrem : n % 5#64 = BitVec.ofNat 64 (n.toNat % 5) :=
    BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_umod, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        show (5 : Nat) % 2 ^ 64 = 5 by decide,
        Nat.mod_eq_of_lt (show n.toNat % 5 < 2 ^ 64 by omega)])
  suffices hEq : ((n / 5#64) <<< (3#32).toNat) +
      (if n % 5#64 == 0#64 then 0#64 else if usePad then 8#64
        else if n % 5#64 == 1#64 then 2#64 else if n % 5#64 == 2#64 then 4#64
        else if n % 5#64 == 3#64 then 5#64 else 7#64) =
      BitVec.ofNat 64 (b32EncodedLenNat usePad n.toNat) by rwa [hEq]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, hsh, hrem]
  dsimp only [b32EncodedLenNat]
  rcases (show n.toNat % 5 = 0 ∨ n.toNat % 5 = 1 ∨ n.toNat % 5 = 2 ∨
      n.toNat % 5 = 3 ∨ n.toNat % 5 = 4 by omega) with h | h | h | h | h <;>
    rw [h] <;> cases usePad <;>
    simp only [BitVec.toNat_ofNat, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
      show (1#64 == 0#64) = false by decide, show (2#64 == 0#64) = false by decide,
      show (2#64 == 1#64) = false by decide, show (3#64 == 0#64) = false by decide,
      show (3#64 == 1#64) = false by decide, show (3#64 == 2#64) = false by decide,
      show (4#64 == 0#64) = false by decide, show (4#64 == 1#64) = false by decide,
      show (4#64 == 2#64) = false by decide, show (4#64 == 3#64) = false by decide,
      Nat.mod_add_mod] <;> rfl

/-! ### 3d. Shared `Option`, `List.drop` / `getD`, Division-Block & Bit-Pack Pure Lemmas -/

public theorem bind_const_none {α β : Type} (o : Option α) :
    o.bind (fun _ => (none : Option β)) = none := by cases o <;> rfl

public theorem some_bind {α β : Type} (a : α) (f : α → Option β) :
    (some a).bind f = f a := rfl

public theorem ite_some_eq_some {c : Prop} [Decidable c] {α : Type} {x y : α} :
    (if c then some x else none) = some y ↔ c ∧ x = y := by
  by_cases hc : c <;> simp [hc]

public theorem divB_rem_lt {B n k : Nat} (hk : k < n % B) : B * (n / B) + k < n :=
  Nat.lt_of_lt_of_eq (Nat.add_lt_add_left hk (B * (n / B))) (Nat.div_add_mod n B)

public theorem divB_zero_lt {B n : Nat} (h0 : n % B ≠ 0) : B * (n / B) < n := by
  simpa only [Nat.add_zero] using divB_rem_lt (B := B) (Nat.pos_of_ne_zero h0)

public theorem divB_blk_lt {B n q k : Nat} (hq : q < n / B) (hk : k < B) : B * q + k < n := by
  have h1 : B * (q + 1) ≤ B * (n / B) := Nat.mul_le_mul_left B hq
  rw [Nat.mul_add, Nat.mul_one] at h1
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk (B * q))
    (Nat.le_trans h1 (Nat.mul_comm (n / B) B ▸ Nat.div_mul_le_self n B))

public theorem getD_eq_getElem {l : List UInt8} {idx : Nat} (hi : idx < l.length) :
    l.getD idx 0 = l[idx]'hi := by
  dsimp only [List.getD]; rw [List.getElem?_eq_getElem hi, Option.getD_some]

private theorem elem_of_drop {l t : List UInt8} {b k : Nat} (ht : l.drop b = t)
    (hkb : b + k < l.length) : ∃ hk : k < t.length, l[b + k]'hkb = t[k]'hk := by
  refine ⟨by rw [← ht, List.length_drop]; exact Nat.lt_sub_of_add_lt (Nat.add_comm b k ▸ hkb), ?_⟩
  subst ht; exact (List.getElem_drop (xs := l) (i := b) (j := k)).symm

public theorem elem_of_drop_prefix {sbs t suf : List UInt8} {b k : Nat}
    (ht : sbs.drop b = t ++ suf) (hk : k < t.length) (hkb : b + k < sbs.length) :
    sbs[b + k]'hkb = t[k]'hk :=
  (elem_of_drop ht hkb).2.trans (List.getElem_append_left hk)

public theorem decChar_pre_of_drop {decChar : UInt8 → Option UInt8}
    {sbs t suf : List UInt8} {b : Nat} (i nc : Nat)
    (ht : sbs.drop b = t ++ suf) (hi : i < nc) (htLen : t.length = nc) (hbLe : b + nc ≤ sbs.length)
    (hPre : ∀ k, ∀ hk : b + k < sbs.length, k < nc → (decChar sbs[b + k]).isSome = true) :
    ∃ d, decChar (t[i]'(htLen ▸ hi)) = some d := by
  have hkb : b + i < sbs.length := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi b) hbLe
  rw [← elem_of_drop_prefix ht (htLen ▸ hi) hkb]
  exact Option.isSome_iff_exists.mp (hPre i hkb hi)

public theorem decChar_last_of_drop {decChar : UInt8 → Option UInt8}
    {sbs t suf : List UInt8} {b : Nat} (nc : Nat) {dLast : UInt8}
    (ht : sbs.drop b = t ++ suf) (hpos : 0 < nc) (htLen : t.length = nc)
    (hkb : b + (nc - 1) < sbs.length)
    (hLast : decChar (sbs[b + (nc - 1)]'hkb) = some dLast) :
    decChar (t[nc - 1]'(by rw [htLen]; exact Nat.sub_lt hpos Nat.zero_lt_one)) = some dLast := by
  rw [← elem_of_drop_prefix ht (by rw [htLen]; exact Nat.sub_lt hpos Nat.zero_lt_one) hkb]
  exact hLast

public theorem list_drop_end1 {α : Type} (b : Nat) (l : List α) (hb : b + 1 = l.length) :
    l.drop b = [l[b]'(by omega)] := by
  rw [list_drop_eq_cons b l (by omega), List.drop_eq_nil_of_le (by omega)]

public theorem list_drop_end2 {α : Type} (b : Nat) (l : List α) (hb : b + 2 = l.length) :
    l.drop b = [l[b]'(by omega), l[b + 1]'(by omega)] := by
  rw [list_drop_eq_cons b l (by omega), list_drop_end1 (b + 1) l (by omega)]

public theorem list_drop_end3 {α : Type} (b : Nat) (l : List α) (hb : b + 3 = l.length) :
    l.drop b = [l[b]'(by omega), l[b + 1]'(by omega), l[b + 2]'(by omega)] := by
  rw [list_drop_eq_cons b l (by omega), list_drop_end2 (b + 1) l (by omega)]

public theorem list_drop_end4 {α : Type} (b : Nat) (l : List α) (hb : b + 4 = l.length) :
    l.drop b =
      [l[b]'(by omega), l[b + 1]'(by omega), l[b + 2]'(by omega), l[b + 3]'(by omega)] := by
  rw [list_drop_eq_cons b l (by omega), list_drop_end3 (b + 1) l (by omega)]

public theorem enc_shrAnd_toNat (b : UInt8) (sh : BitVec 32) (mask : BitVec 8)
    (shN k : Nat) (hk : k ≤ 8) (hsh : sh.toNat = shN)
    (hm : mask = BitVec.ofNat 8 (2 ^ k - 1)) :
    ((b.toBitVec >>> sh.toNat) &&& mask).toNat = (b.toNat / 2 ^ shN) % 2 ^ k := by
  have hmlt : 2 ^ k - 1 < 256 :=
    Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos)
      (Nat.pow_le_pow_right (by decide) hk)
  rw [hsh, hm, bv8_shrAnd_toNat b shN (2 ^ k - 1) hmlt, Nat.and_two_pow_sub_one_eq_mod]

public theorem enc_pack2_toNat (a b : UInt8) (mask : BitVec 8) (shA shB : BitVec 32)
    (k shAN shBN : Nat) (hk : 1 ≤ k ∧ k + shAN ≤ 8) (hb : b.toNat < 2 ^ (shAN + shBN))
    (hm : mask = BitVec.ofNat 8 (2 ^ k - 1)) (hshA : shA.toNat = shAN)
    (hshB : shB.toNat = shBN) :
    (((a.toBitVec &&& mask) <<< shA.toNat) ||| (b.toBitVec >>> shB.toNat)).toNat =
      (a.toNat % 2 ^ k) * 2 ^ shAN + b.toNat / 2 ^ shBN := by
  have hmlt : 2 ^ k - 1 < 256 :=
    Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos)
      (Nat.pow_le_pow_right (by decide) (show k ≤ 8 by omega))
  have hAnd : a.toNat &&& (2 ^ k - 1) = a.toNat % 2 ^ k := Nat.and_two_pow_sub_one_eq_mod _ _
  have hPowLe : 2 ^ k * 2 ^ shAN ≤ 256 := by
    rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) hk.2
  have hModLt : a.toNat % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  have hMulLe : (a.toNat % 2 ^ k + 1) * 2 ^ shAN ≤ 256 :=
    Nat.le_trans (Nat.mul_le_mul_right (2 ^ shAN) hModLt) hPowLe
  rw [Nat.add_mul, Nat.one_mul] at hMulLe
  have hPos : 0 < 2 ^ shAN := Nat.two_pow_pos _
  have hDivLt : b.toNat / 2 ^ shBN < 2 ^ shAN :=
    Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add, Nat.add_comm shBN shAN]; exact hb)
  rw [hm, hshA, hshB, bv8_pack2_toNat a b (2 ^ k - 1) shAN shBN hmlt (by rw [hAnd]; omega) hDivLt,
    hAnd]

/-! ### 3e. Block-Split Pure Lemmas -/

/-- Decode `q` full 4-char Base64 blocks at the front of `s`. -/
public noncomputable def b64DecodeFull (isUrl : Bool) :
    Nat → List UInt8 → Option (List UInt8)
  | 0, _ => some []
  | q + 1, a0 :: a1 :: a2 :: a3 :: rest =>
      (b64DecodeChar isUrl a0).bind fun v0 =>
      (b64DecodeChar isUrl a1).bind fun v1 =>
      (b64DecodeChar isUrl a2).bind fun v2 =>
      (b64DecodeChar isUrl a3).bind fun v3 =>
      (b64DecodeFull isUrl q rest).bind fun tl =>
      some (UInt8.ofNat (v0.toNat * 4 + v1.toNat / 16) ::
        UInt8.ofNat (v1.toNat % 16 * 16 + v2.toNat / 4) ::
        UInt8.ofNat (v2.toNat % 4 * 64 + v3.toNat) :: tl)
  | _, _ => none

/-- Decode `q` full 8-char Base32 blocks at the front of `s`. -/
public noncomputable def b32DecodeFull (isHex : Bool) :
    Nat → List UInt8 → Option (List UInt8)
  | 0, _ => some []
  | q + 1, a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest =>
      (b32DecodeChar isHex a0).bind fun v0 =>
      (b32DecodeChar isHex a1).bind fun v1 =>
      (b32DecodeChar isHex a2).bind fun v2 =>
      (b32DecodeChar isHex a3).bind fun v3 =>
      (b32DecodeChar isHex a4).bind fun v4 =>
      (b32DecodeChar isHex a5).bind fun v5 =>
      (b32DecodeChar isHex a6).bind fun v6 =>
      (b32DecodeChar isHex a7).bind fun v7 =>
      (b32DecodeFull isHex q rest).bind fun tl =>
      some (UInt8.ofNat (v0.toNat * 8 + v1.toNat / 4) ::
        UInt8.ofNat (v1.toNat % 4 * 64 + v2.toNat * 2 + v3.toNat / 16) ::
        UInt8.ofNat (v3.toNat % 16 * 16 + v4.toNat / 2) ::
        UInt8.ofNat (v4.toNat % 2 * 128 + v5.toNat * 4 + v6.toNat / 8) ::
        UInt8.ofNat (v6.toNat % 8 * 32 + v7.toNat) :: tl)
  | _, _ => none

private theorem b64DecodeFull_succ_eq_some (isUrl : Bool) (q : Nat)
    (a0 a1 a2 a3 : UInt8) (rest full : List UInt8) :
    b64DecodeFull isUrl (q + 1) (a0 :: a1 :: a2 :: a3 :: rest) = some full ↔
      ∃ v0 v1 v2 v3 tl,
        b64DecodeChar isUrl a0 = some v0 ∧
        b64DecodeChar isUrl a1 = some v1 ∧
        b64DecodeChar isUrl a2 = some v2 ∧
        b64DecodeChar isUrl a3 = some v3 ∧
        b64DecodeFull isUrl q rest = some tl ∧
        full = UInt8.ofNat (v0.toNat * 4 + v1.toNat / 16) ::
          UInt8.ofNat (v1.toNat % 16 * 16 + v2.toNat / 4) ::
          UInt8.ofNat (v2.toNat % 4 * 64 + v3.toNat) :: tl := by
  dsimp only [b64DecodeFull]
  simp only [Option.bind_eq_some_iff, Option.some.injEq]
  constructor
  · rintro ⟨v0, h0, v1, h1, v2, h2, v3, h3, tl, hr, rfl⟩
    exact ⟨v0, v1, v2, v3, tl, h0, h1, h2, h3, hr, rfl⟩
  · rintro ⟨v0, v1, v2, v3, tl, h0, h1, h2, h3, hr, rfl⟩
    exact ⟨v0, h0, v1, h1, v2, h2, v3, h3, tl, hr, rfl⟩

private theorem b64DecodeFull_succ_isSome_iff (isUrl : Bool) (q : Nat)
    (a0 a1 a2 a3 : UInt8) (rest : List UInt8) :
    (b64DecodeFull isUrl (q + 1) (a0 :: a1 :: a2 :: a3 :: rest)).isSome = true ↔
      (b64DecodeChar isUrl a0).isSome = true ∧
      (b64DecodeChar isUrl a1).isSome = true ∧
      (b64DecodeChar isUrl a2).isSome = true ∧
      (b64DecodeChar isUrl a3).isSome = true ∧
      (b64DecodeFull isUrl q rest).isSome = true := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨full, h⟩
    obtain ⟨v0, v1, v2, v3, tl, h0, h1, h2, h3, hr, _⟩ :=
      (b64DecodeFull_succ_eq_some isUrl q a0 a1 a2 a3 rest full).mp h
    simp only [h0, h1, h2, h3, hr, Option.isSome_some, and_self]
  · rintro ⟨hb0, hb1, hb2, hb3, hbr⟩
    obtain ⟨v0, h0⟩ := Option.isSome_iff_exists.mp hb0
    obtain ⟨v1, h1⟩ := Option.isSome_iff_exists.mp hb1
    obtain ⟨v2, h2⟩ := Option.isSome_iff_exists.mp hb2
    obtain ⟨v3, h3⟩ := Option.isSome_iff_exists.mp hb3
    obtain ⟨tl, hr⟩ := Option.isSome_iff_exists.mp hbr
    exact ⟨_, (b64DecodeFull_succ_eq_some isUrl q a0 a1 a2 a3 rest _).mpr
      ⟨v0, v1, v2, v3, tl, h0, h1, h2, h3, hr, rfl⟩⟩

private theorem b32DecodeFull_succ_eq_some (isHex : Bool) (q : Nat)
    (a0 a1 a2 a3 a4 a5 a6 a7 : UInt8) (rest full : List UInt8) :
    b32DecodeFull isHex (q + 1) (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest) =
        some full ↔
      ∃ v0 v1 v2 v3 v4 v5 v6 v7 tl,
        b32DecodeChar isHex a0 = some v0 ∧
        b32DecodeChar isHex a1 = some v1 ∧
        b32DecodeChar isHex a2 = some v2 ∧
        b32DecodeChar isHex a3 = some v3 ∧
        b32DecodeChar isHex a4 = some v4 ∧
        b32DecodeChar isHex a5 = some v5 ∧
        b32DecodeChar isHex a6 = some v6 ∧
        b32DecodeChar isHex a7 = some v7 ∧
        b32DecodeFull isHex q rest = some tl ∧
        full = UInt8.ofNat (v0.toNat * 8 + v1.toNat / 4) ::
          UInt8.ofNat (v1.toNat % 4 * 64 + v2.toNat * 2 + v3.toNat / 16) ::
          UInt8.ofNat (v3.toNat % 16 * 16 + v4.toNat / 2) ::
          UInt8.ofNat (v4.toNat % 2 * 128 + v5.toNat * 4 + v6.toNat / 8) ::
          UInt8.ofNat (v6.toNat % 8 * 32 + v7.toNat) :: tl := by
  dsimp only [b32DecodeFull]
  simp only [Option.bind_eq_some_iff, Option.some.injEq]
  constructor
  · rintro ⟨v0, h0, v1, h1, v2, h2, v3, h3, v4, h4, v5, h5, v6, h6, v7, h7, tl, hr, rfl⟩
    exact ⟨v0, v1, v2, v3, v4, v5, v6, v7, tl, h0, h1, h2, h3, h4, h5, h6, h7, hr, rfl⟩
  · rintro ⟨v0, v1, v2, v3, v4, v5, v6, v7, tl, h0, h1, h2, h3, h4, h5, h6, h7, hr, rfl⟩
    exact ⟨v0, h0, v1, h1, v2, h2, v3, h3, v4, h4, v5, h5, v6, h6, v7, h7, tl, hr, rfl⟩

private theorem b32DecodeFull_succ_isSome_iff (isHex : Bool) (q : Nat)
    (a0 a1 a2 a3 a4 a5 a6 a7 : UInt8) (rest : List UInt8) :
    (b32DecodeFull isHex (q + 1) (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest)).isSome =
        true ↔
      (b32DecodeChar isHex a0).isSome = true ∧
      (b32DecodeChar isHex a1).isSome = true ∧
      (b32DecodeChar isHex a2).isSome = true ∧
      (b32DecodeChar isHex a3).isSome = true ∧
      (b32DecodeChar isHex a4).isSome = true ∧
      (b32DecodeChar isHex a5).isSome = true ∧
      (b32DecodeChar isHex a6).isSome = true ∧
      (b32DecodeChar isHex a7).isSome = true ∧
      (b32DecodeFull isHex q rest).isSome = true := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨full, h⟩
    obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, tl, h0, h1, h2, h3, h4, h5, h6, h7, hr, _⟩ :=
      (b32DecodeFull_succ_eq_some isHex q a0 a1 a2 a3 a4 a5 a6 a7 rest full).mp h
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, hr, Option.isSome_some, and_self]
  · rintro ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hbr⟩
    obtain ⟨v0, h0⟩ := Option.isSome_iff_exists.mp hb0
    obtain ⟨v1, h1⟩ := Option.isSome_iff_exists.mp hb1
    obtain ⟨v2, h2⟩ := Option.isSome_iff_exists.mp hb2
    obtain ⟨v3, h3⟩ := Option.isSome_iff_exists.mp hb3
    obtain ⟨v4, h4⟩ := Option.isSome_iff_exists.mp hb4
    obtain ⟨v5, h5⟩ := Option.isSome_iff_exists.mp hb5
    obtain ⟨v6, h6⟩ := Option.isSome_iff_exists.mp hb6
    obtain ⟨v7, h7⟩ := Option.isSome_iff_exists.mp hb7
    obtain ⟨tl, hr⟩ := Option.isSome_iff_exists.mp hbr
    exact ⟨_, (b32DecodeFull_succ_eq_some isHex q a0 a1 a2 a3 a4 a5 a6 a7 rest _).mpr
      ⟨v0, v1, v2, v3, v4, v5, v6, v7, tl, h0, h1, h2, h3, h4, h5, h6, h7, hr, rfl⟩⟩

public theorem b64DecodeFull_length (isUrl : Bool) (q : Nat) (s full : List UInt8)
    (h : b64DecodeFull isUrl q s = some full) : full.length = 3 * q := by
  induction q generalizing s full with
  | zero => dsimp only [b64DecodeFull] at h; cases h; rfl
  | succ q ih =>
      rcases s with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, rest⟩⟩⟩⟩
      all_goals try (dsimp only [b64DecodeFull] at h; cases h)
      obtain ⟨_, _, _, _, tl, _, _, _, _, hr, rfl⟩ :=
        (b64DecodeFull_succ_eq_some isUrl q a0 a1 a2 a3 rest full).mp h
      have htl := ih rest tl hr
      simp only [List.length_cons, htl]; omega

public theorem b32DecodeFull_length (isHex : Bool) (q : Nat) (s full : List UInt8)
    (h : b32DecodeFull isHex q s = some full) : full.length = 5 * q := by
  induction q generalizing s full with
  | zero => dsimp only [b32DecodeFull] at h; cases h; rfl
  | succ q ih =>
      rcases s with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2,
        _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, rest⟩⟩⟩⟩⟩⟩⟩⟩
      all_goals try (dsimp only [b32DecodeFull] at h; cases h)
      obtain ⟨_, _, _, _, _, _, _, _, tl, _, _, _, _, _, _, _, _, hr, rfl⟩ :=
        (b32DecodeFull_succ_eq_some isHex q a0 a1 a2 a3 a4 a5 a6 a7 rest full).mp h
      have htl := ih rest tl hr
      simp only [List.length_cons, htl]; omega

public theorem b64DecodeFull_isSome_iff (isUrl : Bool) (q : Nat) (s : List UInt8)
    (hle : 4 * q ≤ s.length) :
    (b64DecodeFull isUrl q s).isSome ↔
      ∀ k, ∀ hk : 4 * k + 3 < s.length, k < q →
        (b64DecodeChar isUrl s[4 * k]).isSome = true ∧
        (b64DecodeChar isUrl s[4 * k + 1]).isSome = true ∧
        (b64DecodeChar isUrl s[4 * k + 2]).isSome = true ∧
        (b64DecodeChar isUrl s[4 * k + 3]).isSome = true := by
  induction q generalizing s with
  | zero =>
      dsimp only [b64DecodeFull]
      exact ⟨fun _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ => rfl⟩
  | succ q ih =>
      rcases s with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, rest⟩⟩⟩⟩
      all_goals try (simp only [List.length_nil, List.length_cons] at hle; omega)
      rw [b64DecodeFull_succ_isSome_iff, ih rest (by simp only [List.length_cons] at hle; omega)]
      constructor
      · rintro ⟨h0, h1, h2, h3, hallR⟩ k hk hklt
        cases k with
        | zero => exact ⟨h0, h1, h2, h3⟩
        | succ k' =>
            simpa only [Nat.mul_add, Nat.add_assoc, List.getElem_cons_succ] using
              hallR k' (by simp only [List.length_cons] at hk; omega) (by omega)
      · intro hall
        have hb0 := hall 0 (by simp only [List.length_cons]; omega) (Nat.zero_lt_succ _)
        refine ⟨hb0.1, hb0.2.1, hb0.2.2.1, hb0.2.2.2, fun k hk hklt => ?_⟩
        simpa only [Nat.mul_add, Nat.add_assoc, List.getElem_cons_succ] using
          hall (k + 1) (by simp only [List.length_cons]; omega) (by omega)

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
  | zero =>
      dsimp only [b32DecodeFull]
      exact ⟨fun _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ => rfl⟩
  | succ q ih =>
      rcases s with
        _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, rest⟩⟩⟩⟩⟩⟩⟩⟩
      all_goals try (simp only [List.length_nil, List.length_cons] at hle; omega)
      rw [b32DecodeFull_succ_isSome_iff, ih rest (by simp only [List.length_cons] at hle; omega)]
      constructor
      · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, hallR⟩ k hk hklt
        cases k with
        | zero => exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
        | succ k' =>
            simpa only [Nat.mul_add, Nat.add_assoc, List.getElem_cons_succ] using
              hallR k' (by simp only [List.length_cons] at hk; omega) (by omega)
      · intro hall
        have hb0 := hall 0 (by simp only [List.length_cons]; omega) (Nat.zero_lt_succ _)
        refine ⟨hb0.1, hb0.2.1, hb0.2.2.1, hb0.2.2.2.1, hb0.2.2.2.2.1, hb0.2.2.2.2.2.1,
          hb0.2.2.2.2.2.2.1, hb0.2.2.2.2.2.2.2, fun k hk hklt => ?_⟩
        simpa only [Nat.mul_add, Nat.add_assoc, List.getElem_cons_succ] using
          hall (k + 1) (by simp only [List.length_cons]; omega) (by omega)

private theorem getElem_append_block {α : Type} (k : Nat) (pfx rest : List α) {i r : Nat}
    (hp : pfx.length = k) (h : k * i + r < rest.length)
    {h' : k * (i + 1) + r < (pfx ++ rest).length} :
    (pfx ++ rest)[k * (i + 1) + r]'h' = rest[k * i + r]'h := by
  have hge : pfx.length ≤ k * (i + 1) + r := by rw [hp, Nat.mul_add, Nat.mul_one]; omega
  rw [List.getElem_append_right hge]
  congr 1; rw [hp, Nat.mul_add, Nat.mul_one]; omega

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
      match s, h with
      | a0 :: a1 :: a2 :: a3 :: rest, h =>
          obtain ⟨v0, v1, v2, v3, tl, h0, h1, h2, h3, hr, rfl⟩ :=
            (b64DecodeFull_succ_eq_some isUrl q a0 a1 a2 a3 rest full).mp h
          cases i with
          | zero =>
              exact ⟨Nat.add_lt_add_right (Nat.zero_lt_succ _) 3,
                Nat.add_lt_add_right (Nat.zero_lt_succ _) 2,
                v0, v1, v2, v3, h0, h1, h2, h3, rfl, rfl, rfl⟩
          | succ i' =>
              obtain ⟨hiS, hiF, w0, w1, w2, w3, hw0, hw1, hw2, hw3, he0, he1, he2⟩ :=
                ih rest tl hr (Nat.lt_of_succ_lt_succ hi)
              let pS := [a0, a1, a2, a3]
              let pF := [UInt8.ofNat (v0.toNat * 4 + v1.toNat / 16),
                UInt8.ofNat (v1.toNat % 16 * 16 + v2.toNat / 4),
                UInt8.ofNat (v2.toNat % 4 * 64 + v3.toNat)]
              have hiS' : 4 * (i' + 1) + 3 < (pS ++ rest).length := by
                simp only [pS, List.length_append, List.length_cons, List.length_nil]; omega
              have hiF' : 3 * (i' + 1) + 2 < (pF ++ tl).length := by
                simp only [pF, List.length_append, List.length_cons, List.length_nil]; omega
              refine ⟨hiS', hiF', w0, w1, w2, w3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · rw [← hw0]
                exact congrArg _ (getElem_append_block 4 pS rest (r := 0) rfl (by omega))
              · rw [← hw1]
                exact congrArg _ (getElem_append_block 4 pS rest (r := 1) rfl (by omega))
              · rw [← hw2]
                exact congrArg _ (getElem_append_block 4 pS rest (r := 2) rfl (by omega))
              · rw [← hw3]; exact congrArg _ (getElem_append_block 4 pS rest (r := 3) rfl hiS)
              · rw [← he0]; exact getElem_append_block 3 pF tl (r := 0) rfl (by omega)
              · rw [← he1]; exact getElem_append_block 3 pF tl (r := 1) rfl (by omega)
              · rw [← he2]; exact getElem_append_block 3 pF tl (r := 2) rfl hiF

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
      match s, h with
      | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest, h =>
          obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, tl, h0, h1, h2, h3, h4, h5, h6, h7, hr, rfl⟩ :=
            (b32DecodeFull_succ_eq_some isHex q a0 a1 a2 a3 a4 a5 a6 a7 rest full).mp h
          cases i with
          | zero =>
              exact ⟨Nat.add_lt_add_right (Nat.zero_lt_succ _) 7,
                Nat.add_lt_add_right (Nat.zero_lt_succ _) 4,
                v0, v1, v2, v3, v4, v5, v6, v7,
                h0, h1, h2, h3, h4, h5, h6, h7, rfl, rfl, rfl, rfl, rfl⟩
          | succ i' =>
              obtain ⟨hiS, hiF, w0, w1, w2, w3, w4, w5, w6, w7,
                hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, he0, he1, he2, he3, he4⟩ :=
                ih rest tl hr (Nat.lt_of_succ_lt_succ hi)
              let pS := [a0, a1, a2, a3, a4, a5, a6, a7]
              let pF := [UInt8.ofNat (v0.toNat * 8 + v1.toNat / 4),
                UInt8.ofNat (v1.toNat % 4 * 64 + v2.toNat * 2 + v3.toNat / 16),
                UInt8.ofNat (v3.toNat % 16 * 16 + v4.toNat / 2),
                UInt8.ofNat (v4.toNat % 2 * 128 + v5.toNat * 4 + v6.toNat / 8),
                UInt8.ofNat (v6.toNat % 8 * 32 + v7.toNat)]
              have hiS' : 8 * (i' + 1) + 7 < (pS ++ rest).length := by
                simp only [pS, List.length_append, List.length_cons, List.length_nil]; omega
              have hiF' : 5 * (i' + 1) + 4 < (pF ++ tl).length := by
                simp only [pF, List.length_append, List.length_cons, List.length_nil]; omega
              refine ⟨hiS', hiF', w0, w1, w2, w3, w4, w5, w6, w7,
                ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · rw [← hw0]
                exact congrArg _ (getElem_append_block 8 pS rest (r := 0) rfl (by omega))
              · rw [← hw1]
                exact congrArg _ (getElem_append_block 8 pS rest (r := 1) rfl (by omega))
              · rw [← hw2]
                exact congrArg _ (getElem_append_block 8 pS rest (r := 2) rfl (by omega))
              · rw [← hw3]
                exact congrArg _ (getElem_append_block 8 pS rest (r := 3) rfl (by omega))
              · rw [← hw4]
                exact congrArg _ (getElem_append_block 8 pS rest (r := 4) rfl (by omega))
              · rw [← hw5]
                exact congrArg _ (getElem_append_block 8 pS rest (r := 5) rfl (by omega))
              · rw [← hw6]
                exact congrArg _ (getElem_append_block 8 pS rest (r := 6) rfl (by omega))
              · rw [← hw7]; exact congrArg _ (getElem_append_block 8 pS rest (r := 7) rfl hiS)
              · rw [← he0]; exact getElem_append_block 5 pF tl (r := 0) rfl (by omega)
              · rw [← he1]; exact getElem_append_block 5 pF tl (r := 1) rfl (by omega)
              · rw [← he2]; exact getElem_append_block 5 pF tl (r := 2) rfl (by omega)
              · rw [← he3]; exact getElem_append_block 5 pF tl (r := 3) rfl (by omega)
              · rw [← he4]; exact getElem_append_block 5 pF tl (r := 4) rfl hiF

private theorem opt_match_bind_step (f : List UInt8 → List UInt8)
    (hAdd : ∀ a b, f (a ++ b) = f a ++ b)
    (oFull oSuf : Option (List UInt8)) :
    ((match oFull, oSuf with
      | some pref, some suf => some (pref ++ suf)
      | _, _ => none).bind fun tl => some (f tl)) =
    match (oFull.bind fun tl => some (f tl)), oSuf with
    | some pref, some suf => some (pref ++ suf)
    | _, _ => none := by
  cases oFull <;> cases oSuf <;> simp [Option.bind, hAdd]

public theorem b64DecodeBytes_split (isUrl usePad : Bool) (s : List UInt8)
    (hne : s ≠ []) (hv : if usePad then s.length % 4 = 0 else s.length % 4 ≠ 1) :
    let q := if usePad then s.length / 4 - 1 else s.length / 4
    b64DecodeBytes isUrl usePad s =
      match b64DecodeFull isUrl q s, b64DecodeBytes isUrl usePad (s.drop (4 * q)) with
      | some pref, some suf => some (pref ++ suf)
      | _, _ => none := by
  by_cases hlt4 : s.length < 4
  · have hpos : 0 < s.length :=
      Nat.pos_of_ne_zero fun h0 => hne (List.eq_nil_of_length_eq_zero h0)
    cases usePad
    · dsimp only
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.div_eq_of_lt hlt4, Nat.mul_zero,
        List.drop_zero]
      dsimp only [b64DecodeFull]
      cases b64DecodeBytes isUrl false s <;> rfl
    · simp only [↓reduceIte] at hv; omega
  · rcases s with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, rest⟩⟩⟩⟩
    all_goals try (simp only [List.length_nil, List.length_cons] at hlt4; omega)
    cases rest with
      | nil =>
          cases usePad
          · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil,
              show (4 : Nat) / 4 = 1 by decide, Nat.mul_one, List.drop_succ_cons, List.drop_zero]
            dsimp only [b64DecodeFull, b64DecodeBytes]
            simp only [List.isEmpty_nil, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            cases b64DecodeChar isUrl a0 <;> cases b64DecodeChar isUrl a1 <;>
              cases b64DecodeChar isUrl a2 <;> cases b64DecodeChar isUrl a3 <;> rfl
          · simp only [↓reduceIte, List.length_cons, List.length_nil,
              show (4 : Nat) / 4 - 1 = 0 by decide, Nat.mul_zero, List.drop_zero]
            dsimp only [b64DecodeFull]
            cases b64DecodeBytes isUrl true [a0, a1, a2, a3] <;> rfl
      | cons x xs =>
          have hrne : (x :: xs) ≠ [] := List.cons_ne_nil _ _
          have hlenRest :
              if usePad then (x :: xs).length % 4 = 0 else (x :: xs).length % 4 ≠ 1 := by
            cases usePad <;>
              simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] at hv ⊢ <;> omega
          have ih := b64DecodeBytes_split isUrl usePad (x :: xs) hrne hlenRest
          have hq : (if usePad then (a0 :: a1 :: a2 :: a3 :: x :: xs).length / 4 - 1
              else (a0 :: a1 :: a2 :: a3 :: x :: xs).length / 4) =
              (if usePad then (x :: xs).length / 4 - 1 else (x :: xs).length / 4) + 1 := by
            have hlen4 : (a0 :: a1 :: a2 :: a3 :: x :: xs).length = (x :: xs).length + 4 := rfl
            cases usePad <;> simp only [Bool.false_eq_true, ↓reduceIte, hlen4] at hv ⊢ <;>
              (have : 1 ≤ (x :: xs).length := by simp only [List.length_cons]; omega
               omega)
          dsimp only
          rw [hq, show (a0 :: a1 :: a2 :: a3 :: x :: xs).drop
              (4 * ((if usePad then (x :: xs).length / 4 - 1 else (x :: xs).length / 4) + 1)) =
              (x :: xs).drop
                (4 * (if usePad then (x :: xs).length / 4 - 1 else (x :: xs).length / 4)) by
              rw [Nat.mul_add, Nat.mul_one, Nat.add_comm, ← List.drop_drop]; rfl]
          dsimp only [b64DecodeBytes, b64DecodeFull]
          simp only [List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          rw [ih]
          cases b64DecodeChar isUrl a0 <;> first | rfl |
          cases b64DecodeChar isUrl a1 <;> first | rfl |
          cases b64DecodeChar isUrl a2 <;> first | rfl |
          cases b64DecodeChar isUrl a3 <;> first | rfl |
          (rename_i v0 v1 v2 v3
           exact opt_match_bind_step (fun tl => _ :: _ :: _ :: tl) (fun _ _ => rfl) _ _)

public theorem b32DecodeBytes_split (isHex usePad : Bool) (s : List UInt8)
    (hne : s ≠ [])
    (hv : if usePad then s.length % 8 = 0
      else s.length % 8 ≠ 1 ∧ s.length % 8 ≠ 3 ∧ s.length % 8 ≠ 6) :
    let q := if usePad then s.length / 8 - 1 else s.length / 8
    b32DecodeBytes isHex usePad s =
      match b32DecodeFull isHex q s, b32DecodeBytes isHex usePad (s.drop (8 * q)) with
      | some pref, some suf => some (pref ++ suf)
      | _, _ => none := by
  by_cases hlt8 : s.length < 8
  · have hpos : 0 < s.length :=
      Nat.pos_of_ne_zero fun h0 => hne (List.eq_nil_of_length_eq_zero h0)
    cases usePad
    · dsimp only
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.div_eq_of_lt hlt8, Nat.mul_zero,
        List.drop_zero]
      dsimp only [b32DecodeFull]
      cases b32DecodeBytes isHex false s <;> rfl
    · simp only [↓reduceIte] at hv; omega
  · rcases s with
      _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, rest⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try (simp only [List.length_nil, List.length_cons] at hlt8; omega)
    cases rest with
    | nil =>
        cases usePad
        · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil,
            show (8 : Nat) / 8 = 1 by decide, Nat.mul_one, List.drop_succ_cons, List.drop_zero]
          dsimp only [b32DecodeFull, b32DecodeBytes]
          simp only [List.isEmpty_nil, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          cases b32DecodeChar isHex a0 <;> first | rfl |
          cases b32DecodeChar isHex a1 <;> first | rfl |
          cases b32DecodeChar isHex a2 <;> first | rfl |
          cases b32DecodeChar isHex a3 <;> first | rfl |
          cases b32DecodeChar isHex a4 <;> first | rfl |
          cases b32DecodeChar isHex a5 <;> first | rfl |
          cases b32DecodeChar isHex a6 <;> first | rfl |
          cases b32DecodeChar isHex a7 <;> rfl
        · simp only [↓reduceIte, List.length_cons, List.length_nil,
            show (8 : Nat) / 8 - 1 = 0 by decide, Nat.mul_zero, List.drop_zero]
          dsimp only [b32DecodeFull]
          cases b32DecodeBytes isHex true [a0, a1, a2, a3, a4, a5, a6, a7] <;> rfl
    | cons x xs =>
        have hrne : (x :: xs) ≠ [] := List.cons_ne_nil _ _
        have hlenRest : if usePad then (x :: xs).length % 8 = 0
            else (x :: xs).length % 8 ≠ 1 ∧ (x :: xs).length % 8 ≠ 3 ∧
              (x :: xs).length % 8 ≠ 6 := by
          cases usePad <;>
            simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] at hv ⊢ <;> omega
        have ih := b32DecodeBytes_split isHex usePad (x :: xs) hrne hlenRest
        have hq : (if usePad then
              (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: x :: xs).length / 8 - 1
            else (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: x :: xs).length / 8) =
            (if usePad then (x :: xs).length / 8 - 1 else (x :: xs).length / 8) + 1 := by
          have hlen8 : (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: x :: xs).length =
              (x :: xs).length + 8 := rfl
          cases usePad <;> simp only [Bool.false_eq_true, ↓reduceIte, hlen8] at hv ⊢ <;>
            (have : 1 ≤ (x :: xs).length := by simp only [List.length_cons]; omega
             omega)
        dsimp only
        rw [hq, show (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: x :: xs).drop
            (8 * ((if usePad then (x :: xs).length / 8 - 1 else (x :: xs).length / 8) + 1)) =
            (x :: xs).drop
              (8 * (if usePad then (x :: xs).length / 8 - 1 else (x :: xs).length / 8)) by
            rw [Nat.mul_add, Nat.mul_one, Nat.add_comm, ← List.drop_drop]; rfl]
        dsimp only [b32DecodeBytes, b32DecodeFull]
        simp only [List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [ih]
        cases b32DecodeChar isHex a0 <;> first | rfl |
        cases b32DecodeChar isHex a1 <;> first | rfl |
        cases b32DecodeChar isHex a2 <;> first | rfl |
        cases b32DecodeChar isHex a3 <;> first | rfl |
        cases b32DecodeChar isHex a4 <;> first | rfl |
        cases b32DecodeChar isHex a5 <;> first | rfl |
        cases b32DecodeChar isHex a6 <;> first | rfl |
        cases b32DecodeChar isHex a7 <;> first | rfl |
        (rename_i v0 v1 v2 v3 v4 v5 v6 v7
         exact opt_match_bind_step (fun tl => _ :: _ :: _ :: _ :: _ :: tl) (fun _ _ => rfl) _ _)

/-! ### 3f. Shared Bit-Pack, Slice-Guard & Call WP Combinators -/

public theorem wp_fullBlocks {retTy : HareTy} {ρ : _} {Q : Post .size} {Qret : Post retTy}
    {A : AbortPost} (usePad : Bool) (q : BitVec 64) (m : _root_.Mem 64)
    (hQ : Q (if usePad then q - 1#64 else q) m) :
    Expr.Wp ρ Q Qret A
      (ifₕ .var usePad thenₕ (.var q -ₕ size 1#64) elseₕ .var q) m := by
  cases usePad <;> dsimp only [Expr.Wp, BinOp.wp]
  · exact ⟨fun h => False.elim (by cases h),
      fun _ => by simp only [Bool.false_eq_true, ↓reduceIte] at hQ; exact hQ⟩
  · exact ⟨fun _ => by simp only [↓reduceIte] at hQ; exact hQ, fun h => False.elim (by cases h)⟩

public theorem wp_call_decChar {retTy : HareTy} {ρ : _} {Q : Post .u16} {Qret : Post retTy}
    {A : AbortPost} {fDec : FnSpec [.u8, .u8] .u16} (decChar : UInt8 → Option UInt8)
    (flags c : BitVec 8) (m : _root_.Mem 64)
    (hDecSpec : ∀ c' : UInt8, ∀ Q' A' m',
      (∀ p, ((p &&& 0x100#16) == 0#16) = !(decChar c').isSome →
        (∀ d, decChar c' = some d →
          (p &&& 0x3f#16).setWidth 8 = d.toBitVec ∧ d.toNat < 64) → Q' p m') →
      fDec ⟨flags, c', ()⟩ m' Q' A')
    (hQ : ∀ p : BitVec 16,
      ((p &&& 0x100#16) == 0#16) = !(decChar ⟨c⟩).isSome →
      (∀ d, decChar ⟨c⟩ = some d →
        (p &&& 0x3f#16).setWidth 8 = d.toBitVec ∧ d.toNat < 64) →
      Q p m) :
    Expr.Wp ρ Q Qret A (.call fDec (.cons (.var flags) (.cons (.var c) .nil))) m := by
  dsimp only [Expr.Wp, ExprList.Wp, unwind]
  exact ⟨_, fun _ _ => False, hDecSpec ⟨c⟩ _ _ _ hQ, fun _ _ h => h, fun _ _ hf => hf.elim⟩

public theorem wp_call_encChar {retTy : HareTy} {Q : Post .u8} {Qret : Post retTy}
    {A : AbortPost} {fEnc : FnSpec [.u8, .u8] .u8} (encChar : Nat → UInt8)
    (flags d : BitVec 8) (m : _root_.Mem 64)
    (hEncSpec : ∀ d' : BitVec 8, ∀ Q' A' m',
      Q' (encChar d'.toNat).toBitVec m' → fEnc ⟨flags, d', ()⟩ m' Q' A')
    (hQ : Q (encChar d.toNat).toBitVec m) :
    Expr.Wp [] Q Qret A (.call fEnc (.cons (.var flags) (.cons (.var d) .nil))) m :=
  ⟨Q, (fun _ _ => False), hEncSpec d Q (fun _ _ => False) m hQ,
    ⟨fun _ _ h => h, fun _ _ hf => False.elim hf⟩⟩

public theorem wp_call_validate {retTy : HareTy} {Q : Post .size} {Qret : Post retTy}
    {A : AbortPost} {fVal : FnSpec [.slice .u8, .u8] .size}
    (src : SliceVal) (flags : BitVec 8) (m : _root_.Mem 64)
    (hValSpec : fVal ⟨src, flags, ()⟩ m Q A) :
    Expr.Wp [] Q Qret A (.call fVal (.cons (.var src) (.cons (.var flags) .nil))) m :=
  ⟨Q, A, hValSpec, ⟨fun _ _ h => h, fun _ _ h => h⟩⟩

@[expose] public def u8ShrAndExpr {V L F retTy} (x : V .u8) (sh : BitVec 32) (mask : BitVec 8) :
    Expr V L F retTy .u8 :=
  Builders.bitAnd (Expr.var x >>ₕ u32 sh) (u8 mask)

@[expose] public def u8Pack2Expr {V L F retTy} (a : V .u8) (maskA : BitVec 8) (shA : BitVec 32)
    (b : V .u8) (shB : BitVec 32) : Expr V L F retTy .u8 :=
  Builders.bitOr (Builders.shl (Builders.bitAnd (Expr.var a) (u8 maskA)) (u32 shA))
    (Builders.shr (Expr.var b) (u32 shB))

@[expose] public def u8Pack3Expr {V L F retTy} (a : V .u8) (maskA : BitVec 8) (shA : BitVec 32)
    (b : V .u8) (shB : BitVec 32) (c : V .u8) (shC : BitVec 32) : Expr V L F retTy .u8 :=
  Builders.bitOr
    (Builders.bitOr (Builders.shl (Builders.bitAnd (Expr.var a) (u8 maskA)) (u32 shA))
      (Builders.shl (Expr.var b) (u32 shB)))
    (Builders.shr (Expr.var c) (u32 shC))

@[expose] public def decValExpr {V L F retTy} (fDec : F [.u8, .u8] .u16)
    (src : V (.slice .u8)) (base : V .size) (off : BitVec 64) (flags : V .u8) :
    Expr V L F retTy .u8 :=
  letₕ c := .sliceIndex (.var src) (.var base +ₕ size off);
  letₕ p := .call fDec (.cons (.var flags) (.cons (.var c) .nil));
  .cast (.intCast .u16 .u8) (Builders.bitAnd (.var p) (u16 0x3f#16))

@[expose] public def storeSeqExpr {V L F retTy} (dst : V (.slice .u8))
    (base : V .size) (off : Nat) :
    List (V .u8) → Expr V L F retTy .void
  | [] => .const .unit
  | [v] => .sliceStore (.var dst) (.var base +ₕ size (BitVec.ofNat 64 off)) (.var v)
  | v :: vs =>
      .seq (.sliceStore (.var dst) (.var base +ₕ size (BitVec.ofNat 64 off)) (.var v))
        (storeSeqExpr dst base (off + 1) vs)

public inductive VarsMem {V₁ V₂ : HareTy → Type} (Gv : VarCtx V₁ V₂) :
    List (V₁ .u8) → List (V₂ .u8) → Prop
  | nil : VarsMem Gv [] []
  | cons {v₁ v₂ vs₁ vs₂} : ⟨.u8, v₁, v₂⟩ ∈ Gv → VarsMem Gv vs₁ vs₂ →
      VarsMem Gv (v₁ :: vs₁) (v₂ :: vs₂)

private theorem VarsMem.mapTail {V₁ V₂ : HareTy → Type} {Gv : VarCtx V₁ V₂}
    {x : (a : HareTy) × V₁ a × V₂ a} :
    ∀ {vs₁ vs₂}, VarsMem Gv vs₁ vs₂ → VarsMem (x :: Gv) vs₁ vs₂
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h hr => .cons (List.Mem.tail _ h) (VarsMem.mapTail hr)

public theorem u8ShrAndExpr_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {retTy : HareTy}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {x₁ : V₁ .u8} {x₂ : V₂ .u8} (hx : ⟨.u8, x₁, x₂⟩ ∈ Gv)
    (sh : BitVec 32) (mask : BitVec 8) :
    Expr.Wf (retTy := retTy) Gv Gl Gf (u8ShrAndExpr x₁ sh mask) (u8ShrAndExpr x₂ sh mask) :=
  .binop _ (.binop _ (.var hx) (.const _)) (.const _)

public theorem u8Pack2Expr_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {retTy : HareTy}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {a₁ : V₁ .u8} {a₂ : V₂ .u8} {b₁ : V₁ .u8} {b₂ : V₂ .u8}
    (ha : ⟨.u8, a₁, a₂⟩ ∈ Gv) (hb : ⟨.u8, b₁, b₂⟩ ∈ Gv)
    (maskA : BitVec 8) (shA shB : BitVec 32) :
    Expr.Wf (retTy := retTy) Gv Gl Gf
      (u8Pack2Expr a₁ maskA shA b₁ shB) (u8Pack2Expr a₂ maskA shA b₂ shB) :=
  .binop _ (.binop _ (.binop _ (.var ha) (.const _)) (.const _))
    (.binop _ (.var hb) (.const _))

public theorem u8Pack3Expr_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {retTy : HareTy}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {a₁ : V₁ .u8} {a₂ : V₂ .u8} {b₁ : V₁ .u8} {b₂ : V₂ .u8}
    {c₁ : V₁ .u8} {c₂ : V₂ .u8}
    (ha : ⟨.u8, a₁, a₂⟩ ∈ Gv) (hb : ⟨.u8, b₁, b₂⟩ ∈ Gv) (hc : ⟨.u8, c₁, c₂⟩ ∈ Gv)
    (maskA : BitVec 8) (shA shB shC : BitVec 32) :
    Expr.Wf (retTy := retTy) Gv Gl Gf
      (u8Pack3Expr a₁ maskA shA b₁ shB c₁ shC) (u8Pack3Expr a₂ maskA shA b₂ shB c₂ shC) :=
  .binop _ (.binop _ (.binop _ (.binop _ (.var ha) (.const _)) (.const _))
    (.binop _ (.var hb) (.const _))) (.binop _ (.var hc) (.const _))

public theorem decValExpr_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {retTy : HareTy}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {f₁ : F₁ [.u8, .u8] .u16} {f₂ : F₂ [.u8, .u8] .u16}
    (hf : ⟨([.u8, .u8], .u16), f₁, f₂⟩ ∈ Gf)
    {s₁ : V₁ (.slice .u8)} {s₂ : V₂ (.slice .u8)}
    {b₁ : V₁ .size} {b₂ : V₂ .size} {fl₁ : V₁ .u8} {fl₂ : V₂ .u8}
    (hs : ⟨.slice .u8, s₁, s₂⟩ ∈ Gv) (hb : ⟨.size, b₁, b₂⟩ ∈ Gv) (hfl : ⟨.u8, fl₁, fl₂⟩ ∈ Gv)
    (off : BitVec 64) :
    Expr.Wf (retTy := retTy) Gv Gl Gf
      (decValExpr f₁ s₁ b₁ off fl₁) (decValExpr f₂ s₂ b₂ off fl₂) := by
  unfold decValExpr
  refine .let_ (.sliceIndex (.var hs) (.binop _ (.var hb) (.const _))) fun _ _ =>
    .let_ (.call hf (.cons (.var (by repeat (first | exact hfl | apply List.Mem.tail)))
      (.cons (.var (.head _)) .nil))) fun _ _ =>
    .cast _ (.binop _ (.var (.head _)) (.const _))

public theorem storeSeqExpr_wf {V₁ V₂ L₁ L₂ : HareTy → Type}
    {F₁ F₂ : List HareTy → HareTy → Type} {retTy : HareTy}
    {Gv : VarCtx V₁ V₂} {Gl : LblCtx L₁ L₂} {Gf : FnCtx F₁ F₂}
    {d₁ : V₁ (.slice .u8)} {d₂ : V₂ (.slice .u8)} {b₁ : V₁ .size} {b₂ : V₂ .size}
    (hd : ⟨.slice .u8, d₁, d₂⟩ ∈ Gv) (hb : ⟨.size, b₁, b₂⟩ ∈ Gv)
    (off : Nat) : ∀ {vs₁ : List (V₁ .u8)} {vs₂ : List (V₂ .u8)},
    VarsMem Gv vs₁ vs₂ →
    Expr.Wf (retTy := retTy) Gv Gl Gf
      (storeSeqExpr d₁ b₁ off vs₁) (storeSeqExpr d₂ b₂ off vs₂)
  | [], [], .nil => .const _
  | [_], [_], .cons hv .nil =>
      .sliceStore (.var hd) (.binop _ (.var hb) (.const _)) (.var hv)
  | _ :: _v₁ :: _vs₁, _ :: _v₂ :: _vs₂, .cons hv (.cons hv2 hrest) =>
      .let_ (.sliceStore (.var hd) (.binop _ (.var hb) (.const _)) (.var hv)) fun _ _ =>
        storeSeqExpr_wf (List.Mem.tail _ hd) (List.Mem.tail _ hb) (off + 1)
          (VarsMem.mapTail (.cons hv2 hrest))

public theorem u8ShrAndExpr_wp {retTy : HareTy} {ρ : _} {Q : Post .u8} {Qret : Post retTy}
    {A : AbortPost} (x : Val .u8) (sh : BitVec 32) (mask : BitVec 8)
    (hsh : sh.toNat < 8) (m : _root_.Mem 64)
    (hQ : Q ((x >>> sh.toNat) &&& mask) m) :
    Expr.Wp ρ Q Qret A (u8ShrAndExpr x sh mask) m := by
  unfold u8ShrAndExpr
  dsimp only [Expr.Wp, BinOp.wp, shrWp, IntTy.isSigned, IntTy.width]
  simp only [Bool.false_eq_true, ↓reduceIte]
  intro r hr
  rw [hr hsh]; exact hQ

public theorem u8Pack2Expr_wp {retTy : HareTy} {ρ : _} {Q : Post .u8} {Qret : Post retTy}
    {A : AbortPost} (a : Val .u8) (maskA : BitVec 8) (shA : BitVec 32)
    (b : Val .u8) (shB : BitVec 32) (ha : shA.toNat < 8) (hb : shB.toNat < 8)
    (m : _root_.Mem 64)
    (hQ : Q (((a &&& maskA) <<< shA.toNat) ||| (b >>> shB.toNat)) m) :
    Expr.Wp ρ Q Qret A (u8Pack2Expr a maskA shA b shB) m := by
  unfold u8Pack2Expr
  dsimp only [Expr.Wp, BinOp.wp, shlWp, shrWp, IntTy.isSigned, IntTy.width]
  simp only [Bool.false_eq_true, ↓reduceIte]
  intro r1 hr1 r2 hr2
  rw [hr1 ha, hr2 hb]; exact hQ

public theorem u8Pack3Expr_wp {retTy : HareTy} {ρ : _} {Q : Post .u8} {Qret : Post retTy}
    {A : AbortPost} (a : Val .u8) (maskA : BitVec 8) (shA : BitVec 32)
    (b : Val .u8) (shB : BitVec 32) (c : Val .u8) (shC : BitVec 32)
    (ha : shA.toNat < 8) (hb : shB.toNat < 8) (hc : shC.toNat < 8) (m : _root_.Mem 64)
    (hQ : Q ((((a &&& maskA) <<< shA.toNat) ||| (b <<< shB.toNat)) ||| (c >>> shC.toNat)) m) :
    Expr.Wp ρ Q Qret A (u8Pack3Expr a maskA shA b shB c shC) m := by
  unfold u8Pack3Expr
  dsimp only [Expr.Wp, BinOp.wp, shlWp, shrWp, IntTy.isSigned, IntTy.width]
  simp only [Bool.false_eq_true, ↓reduceIte]
  intro r1 hr1 r2 hr2 r3 hr3
  rw [hr1 ha, hr2 hb, hr3 hc]; exact hQ

public theorem decValExpr_wp {retTy : HareTy}
    {fDec : FnSpec [.u8, .u8] .u16} (decChar : UInt8 → Option UInt8)
    {src : SliceVal} {sbs : List UInt8} {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64}
    (base off : BitVec 64) (flags : BitVec 8)
    (hDecSpec : ∀ c : UInt8, ∀ Q' A' m',
      (∀ p, ((p &&& 0x100#16) == 0#16) = !(decChar c).isSome →
        (∀ d, decChar c = some d → (p &&& 0x3f#16).setWidth 8 = d.toBitVec ∧ d.toNat < 64) →
          Q' p m') →
      fDec ⟨flags, c.toBitVec, ()⟩ m' Q' A')
    (hIdx : base.toNat + off.toNat < sbs.length)
    {d : UInt8} (hd : decChar (sbs[base.toNat + off.toNat]'hIdx) = some d)
    (hm : (sliceBytes src sbs ⋆ R) m)
    {Q : Post .u8} {Qret : Post retTy} {A : AbortPost} (hQ : Q d.toBitVec m) :
    Expr.Wp [] Q Qret A (decValExpr (V := Val) fDec src base off flags) m := by
  unfold decValExpr
  refine wp_let (wp_sliceIndex_off base off hIdx hm ?_)
  refine wp_let (wp_call_decChar decChar flags (sbs[base.toNat + off.toNat]'hIdx).toBitVec m
    hDecSpec ?_)
  intro p _ hSome
  dsimp only [Expr.Wp, CastOp.wp, BinOp.wp, evalIntCast, IntTy.isSigned, IntTy.width]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [(hSome d hd).1]
  exact hQ

/-- `decValExpr_wp` directly under `(sliceBytes dst dbs ⋆ (sliceBytes src sbs ⋆ R)) m`. -/
public theorem decValDst_wp {retTy : HareTy}
    {fDec : FnSpec [.u8, .u8] .u16} (decChar : UInt8 → Option UInt8)
    {dst src : SliceVal} {dbs sbs : List UInt8} {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64}
    (base off : BitVec 64) (flags : BitVec 8)
    (hDecSpec : ∀ c : UInt8, ∀ Q' A' m',
      (∀ p, ((p &&& 0x100#16) == 0#16) = !(decChar c).isSome →
        (∀ d, decChar c = some d → (p &&& 0x3f#16).setWidth 8 = d.toBitVec ∧ d.toNat < 64) →
          Q' p m') →
      fDec ⟨flags, c.toBitVec, ()⟩ m' Q' A')
    (hIdx : base.toNat + off.toNat < sbs.length)
    {d : UInt8} (hd : decChar (sbs[base.toNat + off.toNat]'hIdx) = some d)
    (hm : (sliceBytes dst dbs ⋆ (sliceBytes src sbs ⋆ R)) m)
    {Q : Post .u8} {Qret : Post retTy} {A : AbortPost} (hQ : Q d.toBitVec m) :
    Expr.Wp [] Q Qret A (decValExpr (V := Val) fDec src base off flags) m :=
  decValExpr_wp decChar base off flags hDecSpec hIdx hd
    (sep_swap2 (sliceBytes dst dbs) (sliceBytes src sbs) R ▸ hm) hQ

public theorem wp_srcIndex_var {retTy : HareTy} {dst src : SliceVal} {dbs sbs : List UInt8}
    {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64} {Q : Post .u8} {Qret : Post retTy}
    {A : AbortPost} (idx : BitVec 64) (hIdx : idx.toNat < sbs.length)
    (hm : (sliceBytes dst dbs ⋆ (sliceBytes src sbs ⋆ R)) m) (hQ : Q sbs[idx.toNat].toBitVec m) :
    Expr.Wp [] Q Qret A (.sliceIndex (.var (V := Val) src) (.var (V := Val) idx)) m :=
  wp_sliceIndex_var idx hIdx (sep_swap2 (sliceBytes dst dbs) (sliceBytes src sbs) R ▸ hm) hQ

public theorem wp_srcIndex_off {retTy : HareTy} {dst src : SliceVal} {dbs sbs : List UInt8}
    {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64} {Q : Post .u8} {Qret : Post retTy}
    {A : AbortPost} (base k : BitVec 64) (hIdx : base.toNat + k.toNat < sbs.length)
    (hm : (sliceBytes dst dbs ⋆ (sliceBytes src sbs ⋆ R)) m)
    (hQ : Q sbs[base.toNat + k.toNat].toBitVec m) :
    Expr.Wp [] Q Qret A (.sliceIndex (.var (V := Val) src) (.var (V := Val) base +ₕ size k)) m :=
  wp_sliceIndex_off base k hIdx (sep_swap2 (sliceBytes dst dbs) (sliceBytes src sbs) R ▸ hm) hQ

public theorem storeSeqExpr_wp {retTy : HareTy} {dst : SliceVal} {R : _root_.Mem 64 → Prop}
    {Q : Post .void} {Qret : Post retTy} {A : AbortPost} :
    ∀ (vs : List (BitVec 8)) (off : Nat) (pref ys : List UInt8) (base : BitVec 64)
      (m : _root_.Mem 64),
      base.toNat + off = pref.length →
      vs.length ≤ ys.length →
      pref.length + ys.length < 2 ^ 64 →
      (sliceBytes dst (pref ++ ys) ⋆ R) m →
      (∀ m', (sliceBytes dst ((pref ++ vs.map UInt8.ofBitVec) ++ ys.drop vs.length) ⋆ R) m' →
        Q () m') →
      Expr.Wp [] Q Qret A (storeSeqExpr dst base off vs) m
  | [], _, pref, ys, _, m, _, _, _, hm, hQ =>
      hQ m (by simpa only [List.map_nil, List.append_nil, List.length_nil, List.drop_zero] using hm)
  | [v], off, pref, ys, base, m, hOff, hLen, hLt, hm, hQ => by
      dsimp only [storeSeqExpr]
      have hk : (BitVec.ofNat 64 off).toNat = off := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      refine wp_sliceStore_off base (BitVec.ofNat 64 off) v (by rw [hk]; exact hOff) hLen hm ?_
      intro m' hm'
      simpa [List.append_assoc] using hQ m' hm'
  | v :: v' :: vs, off, pref, ys, base, m, hOff, hLen, hLt, hm, hQ => by
      dsimp only [storeSeqExpr]
      refine wp_seq.mpr ?_
      have hk : (BitVec.ofNat 64 off).toNat = off := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have h1 : 1 ≤ ys.length := by simp only [List.length_cons] at hLen; omega
      refine wp_sliceStore_off base (BitVec.ofNat 64 off) v (by rw [hk]; exact hOff) h1 hm ?_
      intro m1 hm1
      have hm1' : (sliceBytes dst ((pref ++ [UInt8.ofBitVec v]) ++ ys.drop 1) ⋆ R) m1 := by
        simpa [List.append_assoc] using hm1
      have hOff' : base.toNat + (off + 1) = (pref ++ [UInt8.ofBitVec v]).length := by
        rw [List.length_append, List.length_singleton, ← hOff, Nat.add_assoc]
      have hLen' : (v' :: vs).length ≤ (ys.drop 1).length := by
        simp only [List.length_cons, List.length_drop] at hLen ⊢; omega
      have hLt' : (pref ++ [UInt8.ofBitVec v]).length + (ys.drop 1).length < 2 ^ 64 := by
        rw [List.length_append, List.length_singleton, List.length_drop]; omega
      refine storeSeqExpr_wp (v' :: vs) (off + 1) (pref ++ [UInt8.ofBitVec v]) (ys.drop 1)
        base m1 hOff' hLen' hLt' hm1' ?_
      intro m' hm'
      exact hQ m' (by simpa [List.append_assoc, List.drop_drop, Nat.add_comm 1] using hm')

private theorem wp_guardSliceIndex {retTy : HareTy} {src : SliceVal} {sbs : List UInt8}
    {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64}
    (rBV baseBV offBV thresh : BitVec 64)
    (hIdx : thresh.toNat ≤ rBV.toNat → baseBV.toNat + offBV.toNat < sbs.length)
    (hm : (sliceBytes src sbs ⋆ R) m)
    {Q : Post .u8} {Qret : Post retTy} {A : AbortPost}
    (hQ : ∀ b : UInt8,
      (rBV.toNat < thresh.toNat → b = 0) →
      (∀ h : thresh.toNat ≤ rBV.toNat, b = sbs[baseBV.toNat + offBV.toNat]'(hIdx h)) →
      Q b.toBitVec m) :
    Expr.Wp [] Q Qret A
      (ifₕ Builders.cmp .lt (.var rBV) (size thresh) thenₕ u8 0#8
        elseₕ (Expr.var src).sliceIndex (.var baseBV +ₕ size offBV)) m := by
  refine wp_if (wp_cmpSize .lt rBV thresh m ?_)
  constructor
  · intro hLtBV
    have hLt : rBV.toNat < thresh.toNat := of_decide_eq_true hLtBV
    exact wp_const (t := .u8) 0#8 m (hQ 0 (fun _ => rfl) (fun _ => False.elim (by omega)))
  · intro hGeBV
    have hGe : thresh.toNat ≤ rBV.toNat := Nat.not_lt.mp (decide_eq_false_iff_not.mp hGeBV)
    exact wp_sliceIndex_off baseBV offBV (hIdx hGe) hm
      (hQ (sbs[baseBV.toNat + offBV.toNat]'(hIdx hGe)) (fun _ => False.elim (by omega))
        (fun _ => rfl))

public theorem wp_guardSrcIndex {retTy : HareTy} {dst src : SliceVal} {dbs sbs : List UInt8}
    {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64}
    (rBV baseBV offBV thresh : BitVec 64)
    (hIdx : thresh.toNat ≤ rBV.toNat → baseBV.toNat + offBV.toNat < sbs.length)
    (hm : (sliceBytes dst dbs ⋆ (sliceBytes src sbs ⋆ R)) m)
    {Q : Post .u8} {Qret : Post retTy} {A : AbortPost}
    (hQ : ∀ b : UInt8,
      (rBV.toNat < thresh.toNat → b = 0) →
      (∀ h : thresh.toNat ≤ rBV.toNat, b = sbs[baseBV.toNat + offBV.toNat]'(hIdx h)) →
      Q b.toBitVec m) :
    Expr.Wp [] Q Qret A
      (ifₕ Builders.cmp .lt (.var rBV) (size thresh) thenₕ u8 0#8
        elseₕ (Expr.var src).sliceIndex (.var baseBV +ₕ size offBV)) m :=
  wp_guardSliceIndex rBV baseBV offBV thresh hIdx
    (sep_swap2 (sliceBytes dst dbs) (sliceBytes src sbs) R ▸ hm) hQ

public theorem wp_guardSrcIndex_eq {retTy : HareTy} {dst src : SliceVal} {dbs sbs : List UInt8}
    {R : _root_.Mem 64 → Prop} {m : _root_.Mem 64}
    (rBV baseBV offBV target : BitVec 64)
    (hIdx : rBV = target → baseBV.toNat + offBV.toNat < sbs.length)
    (hm : (sliceBytes dst dbs ⋆ (sliceBytes src sbs ⋆ R)) m)
    {Q : Post .u8} {Qret : Post retTy} {A : AbortPost}
    (hQ : ∀ b : UInt8,
      (rBV ≠ target → b = 0) →
      (∀ h : rBV = target, b = sbs[baseBV.toNat + offBV.toNat]'(hIdx h)) →
      Q b.toBitVec m) :
    Expr.Wp [] Q Qret A
      (ifₕ Builders.cmp .eq (.var rBV) (size target)
        thenₕ (Expr.var src).sliceIndex (.var baseBV +ₕ size offBV) elseₕ u8 0#8) m := by
  refine wp_if (wp_cmpSize .eq rBV target m ?_)
  constructor
  · intro hEqBV
    have hEq : rBV = target := eq_of_beq hEqBV
    exact wp_srcIndex_off baseBV offBV (hIdx hEq) hm
      (hQ (sbs[baseBV.toNat + offBV.toNat]'(hIdx hEq)) (fun hNe => absurd hEq hNe)
        (fun _ => rfl))
  · intro hNeBV
    have hNe : rBV ≠ target := fun h => by
      rw [h] at hNeBV; dsimp only [HareCmp.evalBits] at hNeBV
      rw [beq_self_eq_true] at hNeBV; cases hNeBV
    exact wp_const (t := .u8) 0#8 m (hQ 0 (fun _ => rfl) (fun hEq => absurd hEq hNe))

public theorem wp_guardStoreSeq {retTy : HareTy} {dst : SliceVal} {R : _root_.Mem 64 → Prop}
    {m : _root_.Mem 64} {Q : Post .void} {Qret : Post retTy} {A : AbortPost}
    (rBV thresh baseDstBV : BitVec 64) (off : Nat) (pref : List UInt8) (vs : List (BitVec 8))
    (ys : List UInt8)
    (hOff : thresh.toNat ≤ rBV.toNat → baseDstBV.toNat + off = pref.length)
    (hLen : thresh.toNat ≤ rBV.toNat → vs.length ≤ ys.length)
    (hTot : pref.length + ys.length < 2 ^ 64)
    (hm : (sliceBytes dst (pref ++ ys) ⋆ R) m)
    (hPost : ∀ (added : List UInt8) (m' : _root_.Mem 64),
      (rBV.toNat < thresh.toNat → added = []) →
      (thresh.toNat ≤ rBV.toNat → added = vs.map UInt8.ofBitVec) →
      (sliceBytes dst ((pref ++ added) ++ ys.drop added.length) ⋆ R) m' → Q () m') :
    Expr.Wp [] Q Qret A
      (ifₕ Builders.cmp .lt (.var rBV) (size thresh) thenₕ (.const ())
        elseₕ storeSeqExpr dst baseDstBV off vs) m := by
  refine wp_if (wp_cmpSize .lt rBV thresh m ?_)
  constructor
  · intro hLtBV
    have hLt : rBV.toNat < thresh.toNat := of_decide_eq_true hLtBV
    refine wp_const (t := .void) () m
      (hPost [] m (fun _ => rfl) (fun _ => False.elim (by omega)) ?_)
    simpa only [List.append_nil, List.length_nil, List.drop_zero] using hm
  · intro hGeBV
    have hGe : thresh.toNat ≤ rBV.toNat := Nat.not_lt.mp (decide_eq_false_iff_not.mp hGeBV)
    refine storeSeqExpr_wp vs off pref ys baseDstBV m (hOff hGe) (hLen hGe) hTot hm ?_
    intro m' hm'
    exact hPost (vs.map UInt8.ofBitVec) m' (fun _ => False.elim (by omega)) (fun _ => rfl)
      (by simpa only [List.length_map] using hm')

public theorem wp_guardSliceStore1 {retTy : HareTy} {dst : SliceVal} {R : _root_.Mem 64 → Prop}
    {m : _root_.Mem 64} {Q : Post .void} {Qret : Post retTy} {A : AbortPost}
    (rBV thresh baseDstBV : BitVec 64) (off : Nat) (pref : List UInt8) (v : BitVec 8)
    (ys : List UInt8)
    (hOff : thresh.toNat ≤ rBV.toNat → baseDstBV.toNat + off = pref.length)
    (hLen : thresh.toNat ≤ rBV.toNat → 1 ≤ ys.length)
    (hTot : pref.length + ys.length < 2 ^ 64)
    (hm : (sliceBytes dst (pref ++ ys) ⋆ R) m)
    (hPost : ∀ (added : List UInt8) (m' : _root_.Mem 64),
      (rBV.toNat < thresh.toNat → added = []) →
      (thresh.toNat ≤ rBV.toNat → added = [UInt8.ofBitVec v]) →
      (sliceBytes dst ((pref ++ added) ++ ys.drop added.length) ⋆ R) m' → Q () m') :
    Expr.Wp [] Q Qret A
      (ifₕ Builders.cmp .lt (.var rBV) (size thresh) thenₕ (.const ())
        elseₕ (Expr.var dst).sliceStore (.var baseDstBV +ₕ size (BitVec.ofNat 64 off))
          (.var (t := .u8) v)) m :=
  wp_guardStoreSeq rBV thresh baseDstBV off pref [v] ys hOff hLen hTot hm hPost

public theorem wp_guardSliceStore1_eq {retTy : HareTy} {dst : SliceVal} {R : _root_.Mem 64 → Prop}
    {m : _root_.Mem 64} {Q : Post .void} {Qret : Post retTy} {A : AbortPost}
    (rBV target baseDstBV : BitVec 64) (off : Nat) (pref : List UInt8) (v : BitVec 8)
    (ys : List UInt8)
    (hOff : rBV = target → baseDstBV.toNat + off = pref.length)
    (hLen : rBV = target → 1 ≤ ys.length)
    (hTot : pref.length + ys.length < 2 ^ 64)
    (hm : (sliceBytes dst (pref ++ ys) ⋆ R) m)
    (hPost : ∀ (added : List UInt8) (m' : _root_.Mem 64),
      (rBV ≠ target → added = []) →
      (rBV = target → added = [UInt8.ofBitVec v]) →
      (sliceBytes dst ((pref ++ added) ++ ys.drop added.length) ⋆ R) m' → Q () m') :
    Expr.Wp [] Q Qret A
      (ifₕ Builders.cmp .eq (.var rBV) (size target)
        thenₕ (Expr.var dst).sliceStore (.var baseDstBV +ₕ size (BitVec.ofNat 64 off))
          (.var (t := .u8) v)
        elseₕ (.const ())) m := by
  refine wp_if (wp_cmpSize .eq rBV target m ?_)
  constructor
  · intro hEqBV
    have hEq : rBV = target := eq_of_beq hEqBV
    refine storeSeqExpr_wp [v] off pref ys baseDstBV m (hOff hEq) (hLen hEq) hTot hm ?_
    intro m' hm'
    exact hPost [UInt8.ofBitVec v] m' (fun hNe => absurd hEq hNe) (fun _ => rfl) hm'
  · intro hNeBV
    have hNe : rBV ≠ target := fun h => by
      rw [h] at hNeBV; dsimp only [HareCmp.evalBits] at hNeBV
      rw [beq_self_eq_true] at hNeBV; cases hNeBV
    refine wp_const (t := .void) () m
      (hPost [] m (fun _ => rfl) (fun hEq => absurd hEq hNe) ?_)
    simpa only [List.append_nil, List.length_nil, List.drop_zero] using hm

end LeanQbe.T.Frontend.Hare.Std
