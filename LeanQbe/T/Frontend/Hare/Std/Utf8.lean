/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Hare.Std.Utf8.Step

import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.OpsLemmas

/-!
# Verified Hare `encoding::utf8` Package (`Hare.Std.Utf8`)

Implements Hare's `encoding::utf8` standard-library package in verified Hare Core PHOAS:
* `utf8_sz (r : rune) : (size | invalid)` — canonical byte width (`1..4`) or `invalid`
* `utf8_runesz (b : u8) : (size | invalid)` — expected sequence width from lead byte
* `utf8_encoderune (dst : []u8, r : rune) : (size | invalid | truncated)`
* `utf8_decode_one (src : []u8) : ((rune, size) | more | invalid)`
* `utf8_validate (src : []u8) : bool` — exact parity with `Bare.utf8ValidList` & `IsValidUTF8`
* `utf8_next (src : []u8, pos : size) : ((rune, size) | more | invalid)`
* `utf8_encode_all (dst : []u8, src : []rune) : (size | invalid | truncated)`
* `utf8_decode_all (dst : []rune, src : []u8) : (size | invalid | truncated)`

Guarantees strict RFC 3629 canonicality (rejects overlongs, UTF-16 surrogates
`U+D800..U+DFFF`, code points `> U+10FFFF`, stray continuation bytes, and truncated tails),
exact encode/decode round-trip, `≤ 6` GPR arguments and `≤ 4` GPR returns on every internal and
exported function, zero `.rodata` LUTs, and total abort-freedom (`A := fun _ _ => False`) via
`ClosedModule.toT_ok <= std3`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.Hare.Std

open LeanQbe.T (Member Tup TRel Ty loadVal storeOk storeMem array bytes i8 ModuleOk)
open LeanQbe.T.Frontend.Bare
  (isUnicodeScalar utf8EncodeScalar Utf8ValidList isUtf8Cont utf8ValidList
    isUtf8Cont_iff utf8ValidList_iff_Utf8ValidList utf8ValidBytes utf8ValidBytes_iff_isValidUTF8)
open LeanQbe.T.Frontend.Hare
open LeanQbe.T.Frontend.Hare.Builders
open scoped LeanQbe.T.Frontend.Hare.Notation
open Std.ExtHashMap

/-! ## 1. Pure RFC 3629 Spec & Ret/Helper Type Abbreviations -/

section WfAndHelpers

private theorem utf8_not_and_bool {a b c : Nat} (h : ¬ (a ≤ b ∧ b ≤ c)) :
    (decide (a ≤ b) && decide (b ≤ c)) = false := by
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
  exact Decidable.not_and_iff_not_or_not.mp h

private theorem utf8_sub_2_nil (sbs : List UInt8) (pos : Nat) (h : sbs.length - pos < 2) :
    sbs.drop (pos + 1) = [] :=
  List.drop_eq_nil_of_le (by omega)

private theorem utf8_sub_3_split (sbs : List UInt8) (pos : Nat) (h : sbs.length - pos < 3) :
    sbs.drop (pos + 1) = [] ∨ ∃ b1v', sbs.drop (pos + 1) = [b1v'] := by
  have hlenDrop : (sbs.drop (pos + 1)).length ≤ 1 := by rw [List.length_drop]; omega
  rcases hdl : sbs.drop (pos + 1) with _ | ⟨x, xs⟩
  · exact Or.inl rfl
  · have hxs : xs = [] := List.eq_nil_of_length_eq_zero
      (by rw [hdl, List.length_cons] at hlenDrop; omega)
    subst hxs; exact Or.inr ⟨x, rfl⟩

private theorem utf8_sub_4_split (sbs : List UInt8) (pos : Nat) (h : sbs.length - pos < 4) :
    sbs.drop (pos + 1) = [] ∨ (∃ x1, sbs.drop (pos + 1) = [x1]) ∨
      ∃ x1 x2, sbs.drop (pos + 1) = [x1, x2] := by
  have hlenDrop : (sbs.drop (pos + 1)).length ≤ 2 := by rw [List.length_drop]; omega
  rcases hdl : sbs.drop (pos + 1) with _ | ⟨x1, _ | ⟨x2, xs⟩⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨x1, rfl⟩)
  · have hxs : xs = [] := List.eq_nil_of_length_eq_zero
      (by rw [hdl, List.length_cons, List.length_cons] at hlenDrop; omega)
    subst hxs; exact Or.inr (Or.inr ⟨x1, x2, rfl⟩)

private theorem utf8StepBody_two_wp {retTy : HareTy} {ρ : _}
    {src : SliceVal} {pos : BitVec 64} {m : _root_.Mem 64}
    {Q : Post Utf8StepRawTy} {Qret : Post retTy} {A : AbortPost}
    {sbs : List UInt8} {R : _root_.Mem 64 → Prop} {b0v : UInt8}
    (hm : (sliceBytes src sbs ⋆ R) m) (hsLt : sbs.length < 2 ^ 64)
    (hRemNat : (src.len - pos).toNat = sbs.length - pos.toNat)
    (hQ : Q (let res : Utf8StepResult := match sbs.drop (pos.toNat + 1) with
      | b1 :: _ =>
          if isUtf8Cont b1 then .ok (BitVec.ofNat 32 ((b0v.toNat % 32) * 64 + b1.toNat % 64)) 2
          else .invalid
      | _ => .more
      match res with
      | .more => (0#8, (0#32, (0#64, ())))
      | .ok cp sz => (1#8, (cp, (BitVec.ofNat 64 sz, ())))
      | .invalid => (2#8, (0#32, (0#64, ()))) ) m) :
    Expr.Wp ρ Q Qret A
      (ifₕ (.var (src.len - pos) <ₕ size 2#64) thenₕ
        utf8RawTuple 0#8 (rune_ 0#32) (size 0#64)
      elseₕ
        letₕ b1 := .sliceIndex (.var src) (.var pos +ₕ size 1#64);
        ifₕ utf8IsContExpr (.var b1) thenₕ
          letₕ cp := Builders.bitOr
            (.cast (.intCast .u8 .u32)
              (Builders.bitAnd (.var b0v.toBitVec) (u8 0x1F#8)) <<ₕ u32 6#32)
            (utf8ContValExpr b1);
          utf8RawTuple 1#8 (.cast .u32ToRune (.var cp)) (size 2#64)
        elseₕ utf8RawTuple 2#8 (rune_ 0#32) (size 0#64)) m := by
  let b0 := b0v.toBitVec
  have hb0Nat : b0.toNat = b0v.toNat := rfl
  refine wp_if (wp_cmpSize .lt (src.len - pos) 2#64 m ?_)
  by_cases hRem2 : sbs.length - pos.toNat < 2
  · have hR2 : (src.len - pos).ult 2#64 = true := by
      simp [BitVec.ult, hRemNat, show (2#64 : BitVec 64).toNat = 2 from rfl, hRem2]
    rw [utf8_sub_2_nil sbs pos.toNat hRem2] at hQ
    exact ⟨fun _ => hQ, (fun hf => by dsimp [HareCmp.evalBits] at hf; rw [hR2] at hf; cases hf)⟩
  · have hR2 : (src.len - pos).ult 2#64 = false := by
      simp [BitVec.ult, hRemNat, show (2#64 : BitVec 64).toNat = 2 from rfl, hRem2]
    have h1Lt : pos.toNat + 1 < sbs.length := by omega
    have hP1Bound : pos.toNat + 1 < 2 ^ 64 := Nat.lt_trans h1Lt hsLt
    have hP1Eq : (pos + 1#64).toNat = pos.toNat + 1 := bv64_add_const_toNat pos hP1Bound
    have hP1Lt : (pos + 1#64).toNat < sbs.length := by rw [hP1Eq]; exact h1Lt
    have hDrop1 : sbs.drop (pos.toNat + 1) =
        (sbs[pos.toNat + 1]'h1Lt) :: sbs.drop (pos.toNat + 2) :=
      List.drop_eq_getElem_cons h1Lt
    rw [hDrop1] at hQ
    refine ⟨(fun ht => by dsimp [HareCmp.evalBits] at ht; rw [hR2] at ht; cases ht), fun _ => ?_⟩
    refine wp_let (wp_sliceIndexByte_off pos 1#64 hP1Lt hm ?_)
    let b1v := sbs[(pos + 1#64).toNat]'hP1Lt
    let b1 := b1v.toBitVec
    have hb1v : b1v = sbs[pos.toNat + 1]'h1Lt := list_getElem_eq sbs hP1Lt h1Lt hP1Eq
    have hu1 : UInt8.ofBitVec b1 = sbs[pos.toNat + 1]'h1Lt := by rw [← hb1v]
    refine wp_if (wp_isCont b1 ?_)
    rw [hu1]
    cases hc1 : isUtf8Cont (sbs[pos.toNat + 1]'h1Lt)
    · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hQ
      exact ⟨(fun ht => by cases ht), fun _ => hQ⟩
    · simp only [hc1, ↓reduceIte] at hQ
      refine ⟨fun _ => ?_, fun hf => by cases hf⟩
      refine wp_let (wp_bitOr_pure
        (fun _ => wp_u8MaskShlU32 b0 0x1F#8 6#32 (of_decide_eq_true rfl))
        (fun _ => wp_contVal b1) ?_)
      dsimp only [Expr.Wp, CastOp.wp]
      rw [show (6#32 : BitVec 32).toNat = 6 from rfl, bv32_decode2]
      have hb1Nat : b1.toNat = (sbs[pos.toNat + 1]'h1Lt).toNat := by rw [← hb1v]; rfl
      rwa [hb0Nat, hb1Nat]

private theorem utf8StepBody_three_wp {retTy : HareTy} {ρ : _}
    {src : SliceVal} {pos : BitVec 64} {m : _root_.Mem 64}
    {Q : Post Utf8StepRawTy} {Qret : Post retTy} {A : AbortPost}
    {sbs : List UInt8} {R : _root_.Mem 64 → Prop} {b0v : UInt8}
    (hm : (sliceBytes src sbs ⋆ R) m) (hsLt : sbs.length < 2 ^ 64)
    (hRemNat : (src.len - pos).toNat = sbs.length - pos.toNat)
    (hQ : Q (let res : Utf8StepResult := match sbs.drop (pos.toNat + 1) with
      | b1 :: b2 :: _ =>
          if isUtf8Cont b1 && isUtf8Cont b2 &&
              !(decide (b0v.toNat = 0xE0) && decide (b1.toNat < 0xA0)) &&
              !(decide (b0v.toNat = 0xED) && decide (0xA0 ≤ b1.toNat)) then
            .ok (BitVec.ofNat 32
              ((b0v.toNat % 16) * 4096 + (b1.toNat % 64) * 64 + b2.toNat % 64)) 3
          else .invalid
      | _ => .more
      match res with
      | .more => (0#8, (0#32, (0#64, ())))
      | .ok cp sz => (1#8, (cp, (BitVec.ofNat 64 sz, ())))
      | .invalid => (2#8, (0#32, (0#64, ()))) ) m) :
    Expr.Wp ρ Q Qret A
      (ifₕ (.var (src.len - pos) <ₕ size 3#64) thenₕ
        utf8RawTuple 0#8 (rune_ 0#32) (size 0#64)
      elseₕ
        letₕ b1 := .sliceIndex (.var src) (.var pos +ₕ size 1#64);
        letₕ b2 := .sliceIndex (.var src) (.var pos +ₕ size 2#64);
        ifₕ (utf8IsContExpr (.var b1) &&ₕ utf8IsContExpr (.var b2) &&ₕ
            !ₕ (.var b0v.toBitVec ==ₕ u8 0xE0#8 &&ₕ .var b1 <ₕ u8 0xA0#8) &&ₕ
            !ₕ (.var b0v.toBitVec ==ₕ u8 0xED#8 &&ₕ u8 0xA0#8 <=ₕ .var b1)) thenₕ
          letₕ cp := Builders.bitOr
            (Builders.bitOr
              (.cast (.intCast .u8 .u32)
                (Builders.bitAnd (.var b0v.toBitVec) (u8 0x0F#8)) <<ₕ u32 12#32)
              (utf8ContValExpr b1 <<ₕ u32 6#32))
            (utf8ContValExpr b2);
          utf8RawTuple 1#8 (.cast .u32ToRune (.var cp)) (size 3#64)
        elseₕ utf8RawTuple 2#8 (rune_ 0#32) (size 0#64)) m := by
  let b0 := b0v.toBitVec
  have hb0Nat : b0.toNat = b0v.toNat := rfl
  refine wp_if (wp_cmpSize .lt (src.len - pos) 3#64 m ?_)
  by_cases hRem3 : sbs.length - pos.toNat < 3
  · have hR3 : (src.len - pos).ult 3#64 = true := by
      simp [BitVec.ult, hRemNat, show (3#64 : BitVec 64).toNat = 3 from rfl, hRem3]
    rcases utf8_sub_3_split sbs pos.toNat hRem3 with hNil | ⟨b1v', hOne⟩
    · rw [hNil] at hQ
      exact ⟨fun _ => hQ, (fun hf => by dsimp [HareCmp.evalBits] at hf; rw [hR3] at hf; cases hf)⟩
    · rw [hOne] at hQ
      exact ⟨fun _ => hQ, (fun hf => by dsimp [HareCmp.evalBits] at hf; rw [hR3] at hf; cases hf)⟩
  · have hR3 : (src.len - pos).ult 3#64 = false := by
      simp [BitVec.ult, hRemNat, show (3#64 : BitVec 64).toNat = 3 from rfl, hRem3]
    have h1Lt : pos.toNat + 1 < sbs.length := by omega
    have h2Lt : pos.toNat + 2 < sbs.length := by omega
    have hP2Bound : pos.toNat + 2 < 2 ^ 64 := Nat.lt_trans h2Lt hsLt
    have hP1Bound : pos.toNat + 1 < 2 ^ 64 := Nat.lt_trans (Nat.lt_succ_self _) hP2Bound
    have hP1Eq : (pos + 1#64).toNat = pos.toNat + 1 := bv64_add_const_toNat pos hP1Bound
    have hP2Eq : (pos + 2#64).toNat = pos.toNat + 2 := bv64_add_const_toNat pos hP2Bound
    have hP1Lt : (pos + 1#64).toNat < sbs.length := by rw [hP1Eq]; exact h1Lt
    have hP2Lt : (pos + 2#64).toNat < sbs.length := by rw [hP2Eq]; exact h2Lt
    have hDrop12 : sbs.drop (pos.toNat + 1) =
        (sbs[pos.toNat + 1]'h1Lt) :: (sbs[pos.toNat + 2]'h2Lt) :: sbs.drop (pos.toNat + 3) := by
      rw [List.drop_eq_getElem_cons h1Lt, List.drop_eq_getElem_cons h2Lt]
    rw [hDrop12] at hQ
    refine ⟨(fun ht => by dsimp [HareCmp.evalBits] at ht; rw [hR3] at ht; cases ht), fun _ => ?_⟩
    refine wp_let (wp_sliceIndexByte_off pos 1#64 hP1Lt hm ?_)
    refine wp_let (wp_sliceIndexByte_off pos 2#64 hP2Lt hm ?_)
    let b1v := sbs[(pos + 1#64).toNat]'hP1Lt
    let b2v := sbs[(pos + 2#64).toNat]'hP2Lt
    let b1 := b1v.toBitVec
    let b2 := b2v.toBitVec
    have hb1v : b1v = sbs[pos.toNat + 1]'h1Lt := list_getElem_eq sbs hP1Lt h1Lt hP1Eq
    have hb2v : b2v = sbs[pos.toNat + 2]'h2Lt := list_getElem_eq sbs hP2Lt h2Lt hP2Eq
    have hu1 : UInt8.ofBitVec b1 = sbs[pos.toNat + 1]'h1Lt := by rw [← hb1v]
    have hu2 : UInt8.ofBitVec b2 = sbs[pos.toNat + 2]'h2Lt := by rw [← hb2v]
    have hb1Nat : b1.toNat = (sbs[pos.toNat + 1]'h1Lt).toNat := by rw [← hb1v]; rfl
    have hb2Nat : b2.toNat = (sbs[pos.toNat + 2]'h2Lt).toNat := by rw [← hb2v]; rfl
    refine wp_if (wp_utf8Cond3 b0 b1 b2 m ?_)
    have hCondEq :
        (isUtf8Cont (UInt8.ofBitVec b1) && isUtf8Cont (UInt8.ofBitVec b2) &&
          !(HareCmp.evalBits false .eq b0 0xE0#8 && HareCmp.evalBits false .lt b1 0xA0#8) &&
          !(HareCmp.evalBits false .eq b0 0xED#8 && HareCmp.evalBits false .le 0xA0#8 b1)) =
        (isUtf8Cont (sbs[pos.toNat + 1]'h1Lt) && isUtf8Cont (sbs[pos.toNat + 2]'h2Lt) &&
          !(decide (b0v.toNat = 0xE0) && decide ((sbs[pos.toNat + 1]'h1Lt).toNat < 0xA0)) &&
          !(decide (b0v.toNat = 0xED) && decide (0xA0 ≤ (sbs[pos.toNat + 1]'h1Lt).toNat))) := by
      dsimp only [HareCmp.evalBits]
      simp only [hu1, hu2, show b0 = b0v.toBitVec from rfl,
        bv8_beq_const, show (0xE0#8 : BitVec 8).toNat = 0xE0 from rfl,
        show (0xED#8 : BitVec 8).toNat = 0xED from rfl, BitVec.ult, BitVec.ule,
        hb1Nat, show (0xA0#8 : BitVec 8).toNat = 0xA0 from rfl]
    rw [hCondEq]
    dsimp only at hQ
    cases hc3 : isUtf8Cont (sbs[pos.toNat + 1]'h1Lt) && isUtf8Cont (sbs[pos.toNat + 2]'h2Lt) &&
        !(decide (b0v.toNat = 0xE0) && decide ((sbs[pos.toNat + 1]'h1Lt).toNat < 0xA0)) &&
        !(decide (b0v.toNat = 0xED) && decide (0xA0 ≤ (sbs[pos.toNat + 1]'h1Lt).toNat))
    · simp only [hc3, Bool.false_eq_true, ↓reduceIte] at hQ
      exact ⟨(fun ht => by cases ht), fun _ => hQ⟩
    · simp only [hc3, ↓reduceIte] at hQ
      refine ⟨fun _ => ?_, fun hf => by cases hf⟩
      refine wp_let (wp_bitOr_pure
        (fun _ => wp_bitOr_pure
          (fun _ => wp_u8MaskShlU32 b0 0x0F#8 12#32 (of_decide_eq_true rfl))
          (fun _ => wp_u8MaskShlU32 b1 0x3F#8 6#32 (of_decide_eq_true rfl)))
        (fun _ => wp_contVal b2) ?_)
      dsimp only [Expr.Wp, CastOp.wp]
      rw [show (12#32 : BitVec 32).toNat = 12 from rfl,
        show (6#32 : BitVec 32).toNat = 6 from rfl, bv32_decode3, hb0Nat, hb1Nat, hb2Nat]
      exact hQ

private theorem utf8StepBody_four_wp {retTy : HareTy} {ρ : _}
    {src : SliceVal} {pos : BitVec 64} {m : _root_.Mem 64}
    {Q : Post Utf8StepRawTy} {Qret : Post retTy} {A : AbortPost}
    {sbs : List UInt8} {R : _root_.Mem 64 → Prop} {b0v : UInt8}
    (hm : (sliceBytes src sbs ⋆ R) m) (hsLt : sbs.length < 2 ^ 64)
    (hRemNat : (src.len - pos).toNat = sbs.length - pos.toNat)
    (hQ : Q (let res : Utf8StepResult := match sbs.drop (pos.toNat + 1) with
      | b1 :: b2 :: b3 :: _ =>
          if isUtf8Cont b1 && isUtf8Cont b2 && isUtf8Cont b3 &&
              !(decide (b0v.toNat = 0xF0) && decide (b1.toNat < 0x90)) &&
              !(decide (b0v.toNat = 0xF4) && decide (0x90 ≤ b1.toNat)) then
            .ok (BitVec.ofNat 32 ((b0v.toNat % 8) * 262144 + (b1.toNat % 64) * 4096 +
              (b2.toNat % 64) * 64 + b3.toNat % 64)) 4
          else .invalid
      | _ => .more
      match res with
      | .more => (0#8, (0#32, (0#64, ())))
      | .ok cp sz => (1#8, (cp, (BitVec.ofNat 64 sz, ())))
      | .invalid => (2#8, (0#32, (0#64, ()))) ) m) :
    Expr.Wp ρ Q Qret A
      (ifₕ (.var (src.len - pos) <ₕ size 4#64) thenₕ
        utf8RawTuple 0#8 (rune_ 0#32) (size 0#64)
      elseₕ
        letₕ b1 := .sliceIndex (.var src) (.var pos +ₕ size 1#64);
        letₕ b2 := .sliceIndex (.var src) (.var pos +ₕ size 2#64);
        letₕ b3 := .sliceIndex (.var src) (.var pos +ₕ size 3#64);
        ifₕ (utf8IsContExpr (.var b1) &&ₕ utf8IsContExpr (.var b2) &&ₕ
            utf8IsContExpr (.var b3) &&ₕ
            !ₕ (.var b0v.toBitVec ==ₕ u8 0xF0#8 &&ₕ .var b1 <ₕ u8 0x90#8) &&ₕ
            !ₕ (.var b0v.toBitVec ==ₕ u8 0xF4#8 &&ₕ u8 0x90#8 <=ₕ .var b1)) thenₕ
          letₕ cp := Builders.bitOr
            (Builders.bitOr
              (Builders.bitOr
                (.cast (.intCast .u8 .u32)
                  (Builders.bitAnd (.var b0v.toBitVec) (u8 0x07#8)) <<ₕ u32 18#32)
                (utf8ContValExpr b1 <<ₕ u32 12#32))
              (utf8ContValExpr b2 <<ₕ u32 6#32))
            (utf8ContValExpr b3);
          utf8RawTuple 1#8 (.cast .u32ToRune (.var cp)) (size 4#64)
        elseₕ utf8RawTuple 2#8 (rune_ 0#32) (size 0#64)) m := by
  let b0 := b0v.toBitVec
  have hb0Nat : b0.toNat = b0v.toNat := rfl
  refine wp_if (wp_cmpSize .lt (src.len - pos) 4#64 m ?_)
  by_cases hRem4 : sbs.length - pos.toNat < 4
  · have hR4 : (src.len - pos).ult 4#64 = true := by
      simp [BitVec.ult, hRemNat, show (4#64 : BitVec 64).toNat = 4 from rfl, hRem4]
    rcases utf8_sub_4_split sbs pos.toNat hRem4 with h0 | ⟨x1, h1⟩ | ⟨x1, x2, h2⟩
    · rw [h0] at hQ
      exact ⟨fun _ => hQ, (fun hf => by dsimp [HareCmp.evalBits] at hf; rw [hR4] at hf; cases hf)⟩
    · rw [h1] at hQ
      exact ⟨fun _ => hQ, (fun hf => by dsimp [HareCmp.evalBits] at hf; rw [hR4] at hf; cases hf)⟩
    · rw [h2] at hQ
      exact ⟨fun _ => hQ, (fun hf => by dsimp [HareCmp.evalBits] at hf; rw [hR4] at hf; cases hf)⟩
  · have hR4 : (src.len - pos).ult 4#64 = false := by
      simp [BitVec.ult, hRemNat, show (4#64 : BitVec 64).toNat = 4 from rfl, hRem4]
    have h1Lt : pos.toNat + 1 < sbs.length := by omega
    have h2Lt : pos.toNat + 2 < sbs.length := by omega
    have h3Lt : pos.toNat + 3 < sbs.length := by omega
    have hP3Bound : pos.toNat + 3 < 2 ^ 64 := Nat.lt_trans h3Lt hsLt
    have hP2Bound : pos.toNat + 2 < 2 ^ 64 := Nat.lt_trans (Nat.lt_succ_self _) hP3Bound
    have hP1Bound : pos.toNat + 1 < 2 ^ 64 := Nat.lt_trans (Nat.lt_succ_self _) hP2Bound
    have hP1Eq : (pos + 1#64).toNat = pos.toNat + 1 := bv64_add_const_toNat pos hP1Bound
    have hP2Eq : (pos + 2#64).toNat = pos.toNat + 2 := bv64_add_const_toNat pos hP2Bound
    have hP3Eq : (pos + 3#64).toNat = pos.toNat + 3 := bv64_add_const_toNat pos hP3Bound
    have hP1Lt : (pos + 1#64).toNat < sbs.length := by rw [hP1Eq]; exact h1Lt
    have hP2Lt : (pos + 2#64).toNat < sbs.length := by rw [hP2Eq]; exact h2Lt
    have hP3Lt : (pos + 3#64).toNat < sbs.length := by rw [hP3Eq]; exact h3Lt
    have hDrop123 : sbs.drop (pos.toNat + 1) =
        (sbs[pos.toNat + 1]'h1Lt) :: (sbs[pos.toNat + 2]'h2Lt) ::
        (sbs[pos.toNat + 3]'h3Lt) :: sbs.drop (pos.toNat + 4) := by
      rw [List.drop_eq_getElem_cons h1Lt, List.drop_eq_getElem_cons h2Lt,
        List.drop_eq_getElem_cons h3Lt]
    rw [hDrop123] at hQ
    refine ⟨(fun ht => by dsimp [HareCmp.evalBits] at ht; rw [hR4] at ht; cases ht), fun _ => ?_⟩
    refine wp_let (wp_sliceIndexByte_off pos 1#64 hP1Lt hm ?_)
    refine wp_let (wp_sliceIndexByte_off pos 2#64 hP2Lt hm ?_)
    refine wp_let (wp_sliceIndexByte_off pos 3#64 hP3Lt hm ?_)
    let b1v := sbs[(pos + 1#64).toNat]'hP1Lt
    let b2v := sbs[(pos + 2#64).toNat]'hP2Lt
    let b3v := sbs[(pos + 3#64).toNat]'hP3Lt
    let b1 := b1v.toBitVec
    let b2 := b2v.toBitVec
    let b3 := b3v.toBitVec
    have hb1v : b1v = sbs[pos.toNat + 1]'h1Lt := list_getElem_eq sbs hP1Lt h1Lt hP1Eq
    have hb2v : b2v = sbs[pos.toNat + 2]'h2Lt := list_getElem_eq sbs hP2Lt h2Lt hP2Eq
    have hb3v : b3v = sbs[pos.toNat + 3]'h3Lt := list_getElem_eq sbs hP3Lt h3Lt hP3Eq
    have hu1 : UInt8.ofBitVec b1 = sbs[pos.toNat + 1]'h1Lt := by rw [← hb1v]
    have hu2 : UInt8.ofBitVec b2 = sbs[pos.toNat + 2]'h2Lt := by rw [← hb2v]
    have hu3 : UInt8.ofBitVec b3 = sbs[pos.toNat + 3]'h3Lt := by rw [← hb3v]
    have hb1Nat : b1.toNat = (sbs[pos.toNat + 1]'h1Lt).toNat := by rw [← hb1v]; rfl
    have hb2Nat : b2.toNat = (sbs[pos.toNat + 2]'h2Lt).toNat := by rw [← hb2v]; rfl
    have hb3Nat : b3.toNat = (sbs[pos.toNat + 3]'h3Lt).toNat := by rw [← hb3v]; rfl
    refine wp_if (wp_utf8Cond4 b0 b1 b2 b3 m ?_)
    have hCondEq :
        (isUtf8Cont (UInt8.ofBitVec b1) && isUtf8Cont (UInt8.ofBitVec b2) &&
          isUtf8Cont (UInt8.ofBitVec b3) &&
          !(HareCmp.evalBits false .eq b0 0xF0#8 && HareCmp.evalBits false .lt b1 0x90#8) &&
          !(HareCmp.evalBits false .eq b0 0xF4#8 && HareCmp.evalBits false .le 0x90#8 b1)) =
        (isUtf8Cont (sbs[pos.toNat + 1]'h1Lt) && isUtf8Cont (sbs[pos.toNat + 2]'h2Lt) &&
          isUtf8Cont (sbs[pos.toNat + 3]'h3Lt) &&
          !(decide (b0v.toNat = 0xF0) && decide ((sbs[pos.toNat + 1]'h1Lt).toNat < 0x90)) &&
          !(decide (b0v.toNat = 0xF4) && decide (0x90 ≤ (sbs[pos.toNat + 1]'h1Lt).toNat))) := by
      dsimp only [HareCmp.evalBits]
      simp only [hu1, hu2, hu3, show b0 = b0v.toBitVec from rfl,
        bv8_beq_const, show (0xF0#8 : BitVec 8).toNat = 0xF0 from rfl,
        show (0xF4#8 : BitVec 8).toNat = 0xF4 from rfl, BitVec.ult, BitVec.ule,
        hb1Nat, show (0x90#8 : BitVec 8).toNat = 0x90 from rfl]
    rw [hCondEq]
    dsimp only at hQ
    cases hc4 : isUtf8Cont (sbs[pos.toNat + 1]'h1Lt) && isUtf8Cont (sbs[pos.toNat + 2]'h2Lt) &&
        isUtf8Cont (sbs[pos.toNat + 3]'h3Lt) &&
        !(decide (b0v.toNat = 0xF0) && decide ((sbs[pos.toNat + 1]'h1Lt).toNat < 0x90)) &&
        !(decide (b0v.toNat = 0xF4) && decide (0x90 ≤ (sbs[pos.toNat + 1]'h1Lt).toNat))
    · simp only [hc4, Bool.false_eq_true, ↓reduceIte] at hQ
      exact ⟨(fun ht => by cases ht), fun _ => hQ⟩
    · simp only [hc4, ↓reduceIte] at hQ
      refine ⟨fun _ => ?_, fun hf => by cases hf⟩
      refine wp_let (wp_bitOr_pure
        (fun _ => wp_bitOr_pure
          (fun _ => wp_bitOr_pure
            (fun _ => wp_u8MaskShlU32 b0 0x07#8 18#32 (of_decide_eq_true rfl))
            (fun _ => wp_u8MaskShlU32 b1 0x3F#8 12#32 (of_decide_eq_true rfl)))
          (fun _ => wp_u8MaskShlU32 b2 0x3F#8 6#32 (of_decide_eq_true rfl)))
        (fun _ => wp_contVal b3) ?_)
      dsimp only [Expr.Wp, CastOp.wp]
      rw [show (18#32 : BitVec 32).toNat = 18 from rfl,
        show (12#32 : BitVec 32).toNat = 12 from rfl,
        show (6#32 : BitVec 32).toNat = 6 from rfl, bv32_decode4,
        hb0Nat, hb1Nat, hb2Nat, hb3Nat]
      exact hQ

private theorem utf8StepBody_wp {retTy : HareTy} {ρ : _}
    {src : SliceVal} {pos : BitVec 64} {m : _root_.Mem 64}
    {Q : Post Utf8StepRawTy} {Qret : Post retTy} {A : AbortPost}
    (h : utf8StepRawSpec (src, (pos, ())) m Q A) :
    Expr.Wp ρ Q Qret A (utf8StepBody (V := Val) src pos) m := by
  rcases h with ⟨sbs, R, hm, hQ⟩
  have hProps := sliceBytes_props_of_sep hm
  have hsLen : src.len.toNat = sbs.length := hProps.2.1
  have hsLt : sbs.length < 2 ^ 64 := hProps.2.2
  unfold utf8StepBody utf8RawTuple
  dsimp only [utf8StepPure] at hQ
  refine wp_let (wp_sliceLen (t := .u8) src m ?_)
  refine wp_if (wp_var_leSize src.len pos m ?_)
  by_cases hEmpty : sbs.length ≤ pos.toNat
  · have hUle : src.len.ule pos = true := by simp [BitVec.ule, hsLen, hEmpty]
    rw [List.drop_eq_nil_of_le hEmpty] at hQ
    exact ⟨fun _ => hQ, (fun hf => by rw [hUle] at hf; cases hf)⟩
  · have hPosLt : pos.toNat < sbs.length := Nat.lt_of_not_le hEmpty
    have hUle : src.len.ule pos = false := by simp [BitVec.ule, hsLen, hEmpty]
    refine ⟨(fun ht => by rw [hUle] at ht; cases ht), fun _ => ?_⟩
    refine wp_let (wp_subSize_vars src.len pos m ?_)
    have hRemNat : (src.len - pos).toNat = sbs.length - pos.toNat := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
        (by rw [hsLen]; exact Nat.le_of_lt hPosLt)), hsLen]
    refine wp_let (wp_sliceIndexByte pos hPosLt hm ?_)
    let b0v := sbs[pos.toNat]'hPosLt
    let b0 := b0v.toBitVec
    have hb0Nat : b0.toNat = b0v.toNat := rfl
    have hDrop0 : sbs.drop pos.toNat = b0v :: sbs.drop (pos.toNat + 1) :=
      List.drop_eq_getElem_cons hPosLt
    rw [hDrop0] at hQ
    refine wp_if (wp_cmpU8 .lt b0 0x80#8 m ?_)
    by_cases h1 : b0v.toNat < 0x80
    · have hUlt : b0.ult 0x80#8 = true := by simp [BitVec.ult, hb0Nat, h1]
      dsimp only [utf8StepList] at hQ; simp only [h1, ↓reduceIte] at hQ
      exact ⟨fun _ => by
          dsimp only [Expr.Wp, ExprList.Wp, CastOp.wp, ValTuple.ofTup]
          simpa [u8_setWidth32_eq] using hQ,
        (fun hf => by dsimp [HareCmp.evalBits] at hf; rw [hUlt] at hf; cases hf)⟩
    · have hUlt : b0.ult 0x80#8 = false := by simp [BitVec.ult, hb0Nat, h1]
      dsimp only [utf8StepList] at hQ; simp only [h1, ↓reduceIte] at hQ
      refine ⟨(fun ht => by dsimp [HareCmp.evalBits] at ht; rw [hUlt] at ht; cases ht), fun _ => ?_⟩
      refine wp_if (wp_u8_in_range 0xC2#8 b0 0xDF#8 m ?_)
      simp only [hb0Nat, show (0xC2#8 : BitVec 8).toNat = 0xC2 from rfl,
        show (0xDF#8 : BitVec 8).toNat = 0xDF from rfl]
      by_cases h2 : 0xC2 ≤ b0v.toNat ∧ b0v.toNat ≤ 0xDF
      · have h2b : (decide (0xC2 ≤ b0v.toNat) && decide (b0v.toNat ≤ 0xDF)) = true := by
          simp [h2.1, h2.2]
        simp only [h2b, ↓reduceIte] at hQ
        simp only [h2.1, h2.2, and_self, decide_true]
        exact ⟨fun _ => utf8StepBody_two_wp hm hsLt hRemNat hQ, fun hf => by cases hf⟩
      · have h2f := utf8_not_and_bool h2
        simp only [h2f, Bool.false_eq_true, ↓reduceIte] at hQ
        simp only [decide_eq_false h2]
        refine ⟨(fun ht => by cases ht), fun _ => ?_⟩
        refine wp_if (wp_u8_in_range 0xE0#8 b0 0xEF#8 m ?_)
        simp only [hb0Nat, show (0xE0#8 : BitVec 8).toNat = 0xE0 from rfl,
          show (0xEF#8 : BitVec 8).toNat = 0xEF from rfl]
        by_cases h3 : 0xE0 ≤ b0v.toNat ∧ b0v.toNat ≤ 0xEF
        · have h3b : (decide (0xE0 ≤ b0v.toNat) && decide (b0v.toNat ≤ 0xEF)) = true := by
            simp [h3.1, h3.2]
          simp only [h3b, ↓reduceIte] at hQ
          simp only [h3.1, h3.2, and_self, decide_true]
          exact ⟨fun _ => utf8StepBody_three_wp hm hsLt hRemNat hQ, fun hf => by cases hf⟩
        · have h3f := utf8_not_and_bool h3
          simp only [h3f, Bool.false_eq_true, ↓reduceIte] at hQ
          simp only [decide_eq_false h3]
          refine ⟨(fun ht => by cases ht), fun _ => ?_⟩
          refine wp_if (wp_u8_in_range 0xF0#8 b0 0xF4#8 m ?_)
          simp only [hb0Nat, show (0xF0#8 : BitVec 8).toNat = 0xF0 from rfl,
            show (0xF4#8 : BitVec 8).toNat = 0xF4 from rfl]
          by_cases h4 : 0xF0 ≤ b0v.toNat ∧ b0v.toNat ≤ 0xF4
          · have h4b : (decide (0xF0 ≤ b0v.toNat) && decide (b0v.toNat ≤ 0xF4)) = true := by
              simp [h4.1, h4.2]
            simp only [h4b, ↓reduceIte] at hQ
            simp only [h4.1, h4.2, and_self, decide_true]
            exact ⟨fun _ => utf8StepBody_four_wp hm hsLt hRemNat hQ, fun hf => by cases hf⟩
          · have h4f := utf8_not_and_bool h4
            simp only [h4f, Bool.false_eq_true, ↓reduceIte] at hQ
            simp only [decide_eq_false h4]
            exact ⟨(fun ht => by cases ht), fun _ => hQ⟩

private theorem wp_utf8StepToTaggedExpr_aux {retTy : HareTy} {ρ : _}
    {stepE : Expr Val Label FnSpec retTy Utf8StepRawTy} {m : _root_.Mem 64}
    {Q : Post Utf8DecodeOneRetTy} {Qret : Post retTy} {A : AbortPost}
    (tag : BitVec 8) (cp : BitVec 32) (sz : BitVec 64)
    (hStep : ∀ (Q' : Post Utf8StepRawTy),
      Q' (tag, (cp, (sz, ()))) m → Expr.Wp ρ Q' Qret A stepE m)
    (hTag : tag = 0#8 ∨ tag = 1#8 ∨ tag = 2#8)
    (hQ : Q (if tag == 1#8 then
        ValTagged.inj (ts := [.tuple [.rune, .size], errMore, errInvalid]) .here (cp, (sz, ()))
      else if tag == 0#8 then
        ValTagged.inj (ts := [.tuple [.rune, .size], errMore, errInvalid]) (.there .here) ()
      else
        ValTagged.inj (ts := [.tuple [.rune, .size], errMore, errInvalid])
          (.there (.there .here)) ()) m) :
    Expr.Wp ρ Q Qret A (utf8StepToTaggedExpr stepE) m := by
  rcases hTag with rfl | rfl | rfl
  · unfold utf8StepToTaggedExpr Expr.mkTagged
    refine hStep _ ?_
    dsimp only [Expr.Wp, ExprList.Wp, BinOp.wp, CastOp.wp, HareCmp.evalBits, ValTuple.ofTup]
    rw [(valTuple_get_raw 0#8 cp sz).1, (valTuple_get_raw 0#8 cp sz).2.1,
      (valTuple_get_raw 0#8 cp sz).2.2]
    simp only [show (0#8 == 1#8) = false by decide, Bool.false_eq_true, false_implies,
      show (0#8 == 0#8) = true by decide, true_implies, Bool.true_eq_false, true_and, and_true,
      ↓reduceIte] at hQ ⊢
    exact hQ
  · unfold utf8StepToTaggedExpr Expr.mkTagged
    refine hStep _ ?_
    dsimp only [Expr.Wp, ExprList.Wp, BinOp.wp, CastOp.wp, HareCmp.evalBits, ValTuple.ofTup]
    rw [(valTuple_get_raw 1#8 cp sz).1, (valTuple_get_raw 1#8 cp sz).2.1,
      (valTuple_get_raw 1#8 cp sz).2.2]
    simp only [show (1#8 == 1#8) = true by decide, true_implies, Bool.true_eq_false,
      false_implies, and_true, ↓reduceIte] at hQ ⊢
    exact hQ
  · unfold utf8StepToTaggedExpr Expr.mkTagged
    refine hStep _ ?_
    dsimp only [Expr.Wp, ExprList.Wp, BinOp.wp, CastOp.wp, HareCmp.evalBits, ValTuple.ofTup]
    rw [(valTuple_get_raw 2#8 cp sz).1, (valTuple_get_raw 2#8 cp sz).2.1,
      (valTuple_get_raw 2#8 cp sz).2.2]
    simp only [show (2#8 == 1#8) = false by decide, Bool.false_eq_true, false_implies,
      show (2#8 == 0#8) = false by decide, true_implies, true_and, ↓reduceIte] at hQ ⊢
    exact hQ

private theorem utf8DecodeOneBody_wp {src : SliceVal} {m : _root_.Mem 64}
    {Q : Post Utf8DecodeOneRetTy} {A : AbortPost} (h : utf8DecodeOneSpec (src, ()) m Q A) :
    Expr.Wp [] Q Q A (utf8DecodeOneBody (V := Val) utf8StepRawSpec src) m := by
  rcases h with ⟨sbs, R, hm, hQ⟩
  unfold utf8DecodeOneBody
  cases hst : utf8StepList sbs with
  | more =>
      simp only [hst] at hQ
      refine wp_utf8StepToTaggedExpr_aux 0#8 0#32 0#64 (fun Q' h' =>
        wp_call2_const2 utf8StepRawSpec src 0#64 m _
          ⟨sbs, R, hm, by simpa [utf8StepPure, hst] using h'⟩ fun _ _ h => h) (Or.inl rfl) ?_
      simpa using hQ
  | ok cp sz =>
      simp only [hst] at hQ
      refine wp_utf8StepToTaggedExpr_aux 1#8 cp (BitVec.ofNat 64 sz) (fun Q' h' =>
        wp_call2_const2 utf8StepRawSpec src 0#64 m _
          ⟨sbs, R, hm, by simpa [utf8StepPure, hst] using h'⟩ fun _ _ h => h)
        (Or.inr (Or.inl rfl)) ?_
      simpa using hQ
  | invalid =>
      simp only [hst] at hQ
      refine wp_utf8StepToTaggedExpr_aux 2#8 0#32 0#64 (fun Q' h' =>
        wp_call2_const2 utf8StepRawSpec src 0#64 m _
          ⟨sbs, R, hm, by simpa [utf8StepPure, hst] using h'⟩ fun _ _ h => h)
        (Or.inr (Or.inr rfl)) ?_
      simpa using hQ

private theorem utf8NextBody_wp {src : SliceVal} {pos : BitVec 64} {m : _root_.Mem 64}
    {Q : Post Utf8DecodeOneRetTy} {A : AbortPost} (h : utf8NextSpec (src, (pos, ())) m Q A) :
    Expr.Wp [] Q Q A (utf8NextBody (V := Val) utf8StepRawSpec src pos) m := by
  rcases h with ⟨sbs, R, hm, hQ⟩
  unfold utf8NextBody
  cases hst : utf8StepPure sbs pos.toNat with
  | more =>
      simp only [hst] at hQ
      refine wp_utf8StepToTaggedExpr_aux 0#8 0#32 0#64 (fun Q' h' =>
        wp_call2 utf8StepRawSpec src pos m _
          ⟨sbs, R, hm, by simpa [hst] using h'⟩ fun _ _ h => h) (Or.inl rfl) ?_
      simpa using hQ
  | ok cp sz =>
      simp only [hst] at hQ
      refine wp_utf8StepToTaggedExpr_aux 1#8 cp (BitVec.ofNat 64 sz) (fun Q' h' =>
        wp_call2 utf8StepRawSpec src pos m _
          ⟨sbs, R, hm, by simpa [hst] using h'⟩ fun _ _ h => h) (Or.inr (Or.inl rfl)) ?_
      simpa using hQ
  | invalid =>
      simp only [hst] at hQ
      refine wp_utf8StepToTaggedExpr_aux 2#8 0#32 0#64 (fun Q' h' =>
        wp_call2 utf8StepRawSpec src pos m _
          ⟨sbs, R, hm, by simpa [hst] using h'⟩ fun _ _ h => h) (Or.inr (Or.inr rfl)) ?_
      simpa using hQ

private theorem wp_u64_add_exact (a b : BitVec 64) (m : _root_.Mem 64) {retTy : HareTy} {ρ : _}
    {Q : Post .size} {Qret : Post retTy} {A : AbortPost} (h : Q (a + b) m) :
    Expr.Wp ρ Q Qret A
      (Builders.add (.var (V := Val) (t := .size) a) (.var (V := Val) (t := .size) b)) m := h

private theorem list_drop_ne_nil_of_lt {α : Type _} {l : List α} {n : Nat}
    (h : n < l.length) : l.drop n ≠ [] := by
  intro hnil
  have := List.length_drop (i := n) (l := l)
  rw [hnil] at this; simp at this; omega

private theorem utf8EncodeScalar_len_bounds (r : Nat) :
    1 ≤ (utf8EncodeScalar r).length ∧ (utf8EncodeScalar r).length ≤ 4 := by
  unfold utf8EncodeScalar
  split
  · show 1 ≤ 1 ∧ 1 ≤ 4; exact ⟨Nat.le_refl 1, by decide⟩
  · split
    · show 1 ≤ 2 ∧ 2 ≤ 4; decide
    · split
      · show 1 ≤ 3 ∧ 3 ≤ 4; decide
      · show 1 ≤ 4 ∧ 4 ≤ 4; decide

private theorem utf8_cnt_step_arith {pos cnt sz sbsLen : Nat}
    (hDone : pos < sbsLen) (hCntLe : cnt ≤ pos) (hszPos : 0 < sz) (hszLeDrop : sz ≤ sbsLen - pos) :
    pos + sz ≤ sbsLen ∧ cnt + 1 ≤ pos + sz ∧ sbsLen - (pos + sz) < sbsLen - pos := by
  omega

private theorem utf8_encLen_step_arith {idx tot encLen srsLen : Nat}
    (hDone : idx < srsLen) (hTotLe : tot ≤ 4 * idx) (hEnc1 : 1 ≤ encLen) (hEnc4 : encLen ≤ 4) :
    idx + 1 ≤ srsLen ∧ idx + 1 ≤ 4 * srsLen ∧ encLen ≤ 4 * srsLen ∧
    tot + encLen ≤ 4 * (idx + 1) ∧ tot + encLen ≤ 4 * srsLen ∧
    srsLen - (idx + 1) < srsLen - idx := by
  omega

private theorem utf8_encAll_step_arith {idx pos encLen sufLen outLen srsLen dbsLen : Nat}
    (hDone : idx < srsLen) (hPosLe : pos ≤ outLen)
    (hSufLen : outLen = pos + (encLen + sufLen)) (houtFit : outLen ≤ dbsLen) :
    pos ≤ dbsLen ∧ encLen ≤ dbsLen - pos ∧ pos + encLen ≤ outLen ∧
    pos + encLen ≤ dbsLen ∧ idx + 1 ≤ 4 * srsLen ∧ idx + 1 ≤ srsLen ∧
    srsLen - (idx + 1) < srsLen - idx := by
  omega

private theorem utf8_decAll_step_arith {pos outIdx sufLen sz sbsLen rsLen drsLen : Nat}
    (hDone : pos < sbsLen) (hRsLen : rsLen = outIdx + (sufLen + 1))
    (hrsFit : rsLen ≤ drsLen) (hszPos : 0 < sz) (hszLeDrop : sz ≤ sbsLen - pos) :
    outIdx < drsLen ∧ 0 < drsLen - outIdx ∧ outIdx < rsLen ∧ pos + sz ≤ sbsLen ∧
    outIdx + 1 ≤ rsLen ∧ outIdx + 1 ≤ 4 * drsLen ∧ sbsLen - (pos + sz) < sbsLen - pos := by
  have hOutRs : outIdx + 1 ≤ rsLen := by
    rw [hRsLen, Nat.add_comm sufLen 1, ← Nat.add_assoc]; exact Nat.le_add_right _ _
  have hOutDrs : outIdx < drsLen := Nat.lt_of_lt_of_le hOutRs hrsFit
  have hPosSz : pos + sz ≤ sbsLen :=
    Nat.add_comm sz pos ▸ Nat.add_le_of_le_sub (Nat.le_of_lt hDone) hszLeDrop
  refine ⟨hOutDrs, Nat.sub_pos_of_lt hOutDrs, hOutRs, hPosSz, hOutRs,
    Nat.le_trans hOutDrs (Nat.le_mul_of_pos_left drsLen (by decide)), ?_⟩
  rw [Nat.sub_add_eq]; exact Nat.sub_lt (Nat.lt_of_lt_of_le hszPos hszLeDrop) hszPos

private theorem utf8_out_take_eq {out enc suf : List UInt8} {pos : Nat}
    (hPosLe : pos ≤ out.length) (hOutSplit : out = out.take pos ++ (enc ++ suf)) :
    out.take (pos + enc.length) = out.take pos ++ enc := by
  conv => lhs; rw [hOutSplit]
  rw [← List.append_assoc, List.take_append_of_le_length
    (by rw [List.length_append, List.length_take, Nat.min_eq_left hPosLe]
        exact Nat.le_refl _)]
  have hExact : (out.take pos ++ enc).length = pos + enc.length := by
    rw [List.length_append, List.length_take, Nat.min_eq_left hPosLe]
  rw [← hExact]
  exact List.take_length

private theorem utf8EncodeList_length_le {rs : List (BitVec 32)} {out : List UInt8}
    (h : utf8EncodeList rs = some out) : out.length ≤ 4 * rs.length := by
  induction rs generalizing out with
  | nil => unfold utf8EncodeList at h; cases h; exact Nat.zero_le _
  | cons r rs' ih =>
      unfold utf8EncodeList at h
      split at h
      · simp only [Option.map_eq_some_iff] at h
        rcases h with ⟨out', hout', rfl⟩
        have hle := ih hout'
        have hsc := (utf8EncodeScalar_len_bounds r.toNat).2
        rw [List.length_append, List.length_cons]; omega
      · cases h

private theorem utf8DecodeList_length_le {bs : List UInt8} {rs : List (BitVec 32)}
    (h : utf8DecodeList bs = some rs) : rs.length ≤ bs.length := by
  suffices gen : ∀ n (xs : List UInt8) rs, xs.length ≤ n →
      utf8DecodeList xs = some rs → rs.length ≤ xs.length from
    gen bs.length bs rs (Nat.le_refl _) h
  intro n
  induction n with
  | zero =>
      intro xs rs hlen hd
      rcases xs with _ | _
      · unfold utf8DecodeList at hd; cases hd; exact Nat.zero_le _
      · cases hlen
  | succ n ih =>
      intro xs rs hlen hd
      rcases xs with _ | ⟨b0, rest⟩
      · unfold utf8DecodeList at hd; cases hd; exact Nat.zero_le _
      · have hne : (b0 :: rest) ≠ [] := List.cons_ne_nil _ _
        rw [utf8DecodeList_eq_step hne] at hd
        cases hs : utf8StepList (b0 :: rest) with
        | more => rw [hs] at hd; cases hd
        | invalid => rw [hs] at hd; cases hd
        | ok cp sz =>
            rw [hs] at hd
            simp only [Option.map_eq_some_iff] at hd
            rcases hd with ⟨rs', hrs', rfl⟩
            have hspec := utf8StepList_ok_spec hs
            have hdrop : ((b0 :: rest).drop sz).length ≤ n := by
              rw [List.length_drop]; omega
            have hih := ih ((b0 :: rest).drop sz) rs' hdrop hrs'
            rw [List.length_drop] at hih
            rw [List.length_cons]
            omega

private theorem utf8CountRunesBody_wp {src : SliceVal} {m : _root_.Mem 64}
    {Q : Post Utf8CountRetTy} {A : AbortPost} (h : utf8CountRunesSpec (src, ()) m Q A) :
    Expr.Wp [] Q Q A (utf8CountRunesBody (V := Val) utf8StepRawSpec src) m := by
  rcases h with ⟨sbs, R, hm, hQ⟩
  have hProps := sliceBytes_props_of_sep hm
  have hsLen : src.len.toNat = sbs.length := hProps.2.1
  have hsLt : sbs.length < 2 ^ 64 := hProps.2.2
  unfold utf8CountRunesBody Expr.forWhile
  refine wp_let (wp_sliceLen (t := .u8) src m ?_)
  dsimp only [Expr.Wp, ExprList.Wp, ValTuple.ofTup]
  let I : Val (.tuple [.size, .size]) → _root_.Mem 64 → Prop := fun st m' =>
    m' = m ∧ st.1.toNat ≤ sbs.length ∧ st.2.1.toNat ≤ st.1.toNat ∧
      (utf8DecodeList (sbs.drop st.1.toNat)).map (st.2.1.toNat + ·.length) =
        (utf8DecodeList sbs).map List.length
  let μ : Val (.tuple [.size, .size]) → _root_.Mem 64 → Nat := fun st _ =>
    sbs.length - st.1.toNat
  intro Inv hclosed
  refine loop_inv_of_measure I μ Inv ?_
    (hi := ⟨rfl, Nat.zero_le _, Nat.le_refl _, by
      rw [show (0#64 : BitVec 64).toNat = 0 from rfl, List.drop_zero]
      cases utf8DecodeList sbs with
      | none => rfl
      | some val => exact congrArg some (Nat.zero_add val.length)⟩)
  intro ⟨pos, cnt, ()⟩ m' ⟨hmEq, hPosLe, hCntLe, hDecEq⟩ hRec
  dsimp only at hPosLe hCntLe hDecEq
  rcases hmEq.symm with rfl
  refine hclosed (pos, (cnt, ())) m ?_
  dsimp only [BinOp.wp, HareCmp.evalBits]
  rw [valTuple_get2_1]
  by_cases hDone : pos.toNat < sbs.length
  · have hUlt : pos.ult src.len = true := by simp [BitVec.ult, hsLen, hDone]
    refine ⟨fun _ => ?_, (fun hf => by rw [hUlt] at hf; cases hf)⟩
    have hNe : sbs.drop pos.toNat ≠ [] := list_drop_ne_nil_of_lt hDone
    rw [utf8DecodeList_eq_step hNe] at hDecEq
    rw [valTuple_get2_2]
    refine ⟨(fun raw m'' => m'' = m ∧ raw = match utf8StepPure sbs pos.toNat with
        | .more => (0#8, (0#32, (0#64, ())))
        | .invalid => (2#8, (0#32, (0#64, ())))
        | .ok cp sz => (1#8, (cp, (BitVec.ofNat 64 sz, ())))),
      (fun _ _ => False), ⟨sbs, R, hm, by
        cases h : utf8StepPure sbs pos.toNat <;> exact ⟨rfl, rfl⟩⟩,
      fun raw m'' hraw => ?_, fun _ _ hF => False.elim hF⟩
    dsimp only at hraw
    rcases hraw with ⟨hmEq', rfl⟩
    rcases hmEq'.symm with rfl
    cases hst : utf8StepPure sbs pos.toNat with
    | more =>
        have hst' : utf8StepList (sbs.drop pos.toNat) = .more := hst
        rw [hst'] at hDecEq
        simp only [Option.map_none] at hDecEq
        cases hd : utf8DecodeList sbs with
        | some rs => rw [hd] at hDecEq; cases hDecEq
        | none =>
            rw [hd] at hQ
            dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]
            rw [(valTuple_get_raw 0#8 0#32 0#64).1, (valTuple_get_raw 0#8 0#32 0#64).2.2]
            simp only [show (0#8 == 1#8) = false by decide, Bool.false_eq_true, false_implies,
              true_implies, true_and]
            exact hQ
    | invalid =>
        have hst' : utf8StepList (sbs.drop pos.toNat) = .invalid := hst
        rw [hst'] at hDecEq
        simp only [Option.map_none] at hDecEq
        cases hd : utf8DecodeList sbs with
        | some rs => rw [hd] at hDecEq; cases hDecEq
        | none =>
            rw [hd] at hQ
            dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]
            rw [(valTuple_get_raw 2#8 0#32 0#64).1, (valTuple_get_raw 2#8 0#32 0#64).2.2]
            simp only [show (2#8 == 1#8) = false by decide, Bool.false_eq_true, false_implies,
              true_implies, true_and]
            exact hQ
    | ok cp sz =>
        have hst' : utf8StepList (sbs.drop pos.toNat) = .ok cp sz := hst
        have hspec := utf8StepList_ok_spec hst'
        have hszLeDrop : sz ≤ (sbs.drop pos.toNat).length := hspec.2.1
        rw [List.length_drop] at hszLeDrop
        have hAr := utf8_cnt_step_arith hDone hCntLe hspec.1 hszLeDrop
        have hNextPos : (pos + BitVec.ofNat 64 sz).toNat = pos.toNat + sz :=
          bv64_add_const_toNat pos (Nat.lt_of_le_of_lt hAr.1 hsLt)
        have hNextCnt : (cnt + 1#64).toNat = cnt.toNat + 1 :=
          bv64_add_const_toNat cnt (k := 1)
            (Nat.lt_of_le_of_lt (Nat.le_trans hAr.2.1 hAr.1) hsLt)
        rw [hst'] at hDecEq
        have hDecEq' : (utf8DecodeList (sbs.drop (pos.toNat + sz))).map
            ((cnt + 1#64).toNat + ·.length) = (utf8DecodeList sbs).map List.length := by
          have hdd : (sbs.drop pos.toNat).drop sz = sbs.drop (pos.toNat + sz) := by
            rw [List.drop_drop]
          dsimp only at hDecEq
          rw [hNextCnt]
          rw [hdd] at hDecEq
          cases hsub : utf8DecodeList (sbs.drop (pos.toNat + sz)) with
          | none => rw [hsub] at hDecEq; exact hDecEq
          | some rs' =>
              rw [hsub] at hDecEq
              simp only [Option.map_some, List.length_cons] at hDecEq ⊢
              rw [← hDecEq, Nat.add_assoc, Nat.add_comm 1 rs'.length]
        dsimp only [Expr.Wp, BinOp.wp, HareCmp.evalBits]
        rw [(valTuple_get_raw 1#8 cp (BitVec.ofNat 64 sz)).1,
          (valTuple_get_raw 1#8 cp (BitVec.ofNat 64 sz)).2.2]
        simp only [show (1#8 == 1#8) = true by decide, true_implies, Bool.true_eq_false,
          false_implies, and_true]
        exact hRec (pos + BitVec.ofNat 64 sz, (cnt + 1#64, ())) m
          ⟨rfl, hNextPos ▸ hAr.1, hNextPos ▸ hNextCnt ▸ hAr.2.1, hNextPos ▸ hDecEq'⟩
          (by dsimp only [μ]; rw [hNextPos]; exact hAr.2.2)
  · have hUlt : pos.ult src.len = false := by simp [BitVec.ult, hsLen, hDone]
    have hEqLen : pos.toNat = sbs.length := Nat.le_antisymm hPosLe (Nat.not_lt.mp hDone)
    rw [hEqLen, List.drop_length, show utf8DecodeList [] = some [] from rfl] at hDecEq
    simp only [Option.map_some, List.length_nil, Nat.add_zero] at hDecEq
    cases hd : utf8DecodeList sbs with
    | none => rw [hd] at hDecEq; cases hDecEq
    | some rs =>
        rw [hd] at hDecEq hQ
        simp only [Option.map_some, Option.some.injEq] at hDecEq
        have hCntEq : cnt = BitVec.ofNat 64 rs.length := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (utf8DecodeList_length_le hd) hsLt), hDecEq]
        refine ⟨(fun ht => by rw [hUlt] at ht; cases ht), fun _ => ?_⟩
        rw [valTuple_get2_2, hCntEq]
        exact hQ

private theorem utf8ValidateBody_wp {src : SliceVal} {m : _root_.Mem 64}
    {Q : Post .bool} {A : AbortPost} (h : utf8ValidateSpec (src, ()) m Q A) :
    Expr.Wp [] Q Q A (utf8ValidateBody (V := Val) utf8CountRunesSpec src) m := by
  rcases h with ⟨sbs, R, hm, hQ⟩
  unfold utf8ValidateBody
  refine wp_let (wp_call1 utf8CountRunesSpec src m
    (fun res m' => m' = m ∧ res.1 = (utf8DecodeList sbs).isSome)
    ⟨sbs, R, hm, by cases hd : utf8DecodeList sbs <;> exact ⟨rfl, rfl⟩⟩
    fun ⟨ok, cnt, ()⟩ m' ⟨hmEq, hOk⟩ => ?_)
  dsimp only at hOk
  rcases hmEq.symm with rfl
  dsimp only [Expr.Wp]
  rw [valTuple_get_cnt_1]
  have hValEq : (utf8DecodeList sbs).isSome = utf8ValidList sbs := by
    apply Bool.eq_iff_iff.mpr
    exact utf8DecodeList_isSome_iff_validList sbs
  rwa [hOk, hValEq]

private theorem utf8EncodeLenBody_wp {src : SliceVal} {m : _root_.Mem 64}
    {Q : Post Utf8CountRetTy} {A : AbortPost} (h : utf8EncodeLenSpec (src, ()) m Q A) :
    Expr.Wp [] Q Q A (utf8EncodeLenBody (V := Val) utf8ScalarLenSpec src) m := by
  rcases h with ⟨srs, R, hm, hQ⟩
  have hProps := sliceRunes_props_of_sep hm
  have hsLen : src.len.toNat = srs.length := hProps.2.1
  have hsLt : 4 * srs.length < 2 ^ 64 := hProps.2.2
  unfold utf8EncodeLenBody Expr.forWhile
  refine wp_let (wp_sliceLen (t := .rune) src m ?_)
  dsimp only [Expr.Wp, ExprList.Wp, ValTuple.ofTup]
  let I : Val (.tuple [.size, .size]) → _root_.Mem 64 → Prop := fun st m' =>
    m' = m ∧ st.1.toNat ≤ srs.length ∧ st.2.1.toNat ≤ 4 * st.1.toNat ∧
      (utf8EncodeList (srs.drop st.1.toNat)).map (st.2.1.toNat + ·.length) =
        (utf8EncodeList srs).map List.length
  let μ : Val (.tuple [.size, .size]) → _root_.Mem 64 → Nat := fun st _ =>
    srs.length - st.1.toNat
  intro Inv hclosed
  refine loop_inv_of_measure I μ Inv ?_
    (hi := ⟨rfl, Nat.zero_le _,
      by rw [show (0#64 : BitVec 64).toNat = 0 from rfl]; exact Nat.zero_le _,
      by rw [show (0#64 : BitVec 64).toNat = 0 from rfl, List.drop_zero]
         cases utf8EncodeList srs with
         | none => rfl
         | some val => exact congrArg some (Nat.zero_add val.length)⟩)
  intro ⟨idx, tot, ()⟩ m' ⟨hmEq, hIdxLe, hTotLe, hEncEq⟩ hRec
  dsimp only at hIdxLe hTotLe hEncEq
  rcases hmEq.symm with rfl
  refine hclosed (idx, (tot, ())) m ?_
  dsimp only [BinOp.wp, HareCmp.evalBits]
  rw [valTuple_get2_1]
  by_cases hDone : idx.toNat < srs.length
  · have hUlt : idx.ult src.len = true := by simp [BitVec.ult, hsLen, hDone]
    refine ⟨fun _ => ?_, (fun hf => by rw [hUlt] at hf; cases hf)⟩
    have hDrop : srs.drop idx.toNat = (srs[idx.toNat]'hDone) :: srs.drop (idx.toNat + 1) :=
      List.drop_eq_getElem_cons hDone
    rw [hDrop] at hEncEq
    rw [valTuple_get2_2]
    refine wp_sliceIndexRune_unfolded idx hDone hm ?_
    let rv := srs[idx.toNat]'hDone
    refine ⟨(fun w m'' => m'' = m ∧ w = match utf8ScalarLenNat rv.toNat with
        | none => 0#64 | some k => BitVec.ofNat 64 k),
      (fun _ _ => False), ⟨rfl, rfl⟩,
      fun w m'' ⟨hmEq', hwEq⟩ => ?_, fun _ _ hF => False.elim hF⟩
    rcases hmEq'.symm with rfl
    rcases hwEq with rfl
    cases hscal : isUnicodeScalar (srs[idx.toNat]'hDone).toNat with
    | false =>
        have hNone : utf8ScalarLenNat rv.toNat = none :=
          (utf8ScalarLenNat_eq_none_iff _).mpr hscal
        conv at hEncEq => lhs; arg 2; unfold utf8EncodeList
        simp only [hscal, Bool.false_eq_true, ↓reduceIte, Option.map_none] at hEncEq
        cases he : utf8EncodeList srs with
        | some out => rw [he] at hEncEq; cases hEncEq
        | none =>
            rw [he] at hQ
            simp only [hNone]
            exact ⟨fun _ => hQ, fun hf => by cases hf⟩
    | true =>
        have hSome := utf8ScalarLenNat_of_valid hscal
        let enc := utf8EncodeScalar rv.toNat
        have hEncPos := utf8EncodeScalar_len_bounds rv.toNat
        have hAr := utf8_encLen_step_arith hDone hTotLe hEncPos.1 hEncPos.2
        have hEncLen64 : enc.length < 2 ^ 64 := Nat.lt_of_le_of_lt hAr.2.2.1 hsLt
        have hNz : (BitVec.ofNat 64 enc.length == 0#64) = false := by
          rw [beq_false_of_ne]
          intro h0; have := congrArg BitVec.toNat h0
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hEncLen64,
            show (0#64 : BitVec 64).toNat = 0 from rfl] at this
          exact absurd this (Nat.ne_of_gt hEncPos.1)
        rw [hSome]
        refine ⟨(fun ht => by rw [hNz] at ht; cases ht), fun _ => ?_⟩
        have hNextIdx : (idx + 1#64).toNat = idx.toNat + 1 :=
          bv64_add_const_toNat idx (k := 1) (Nat.lt_of_le_of_lt hAr.2.1 hsLt)
        have hEncLenNat : (BitVec.ofNat 64 enc.length).toNat = enc.length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hEncLen64]
        have hNextTot : (tot + BitVec.ofNat 64 enc.length).toNat = tot.toNat + enc.length := by
          rw [BitVec.toNat_add, hEncLenNat,
            Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hAr.2.2.2.2.1 hsLt)]
        conv at hEncEq => lhs; arg 2; unfold utf8EncodeList
        simp only [hscal, ↓reduceIte] at hEncEq
        have hEncEq' : (utf8EncodeList (srs.drop (idx.toNat + 1))).map
            ((tot + BitVec.ofNat 64 enc.length).toNat + ·.length) =
            (utf8EncodeList srs).map List.length := by
          rw [hNextTot]
          cases hsub : utf8EncodeList (srs.drop (idx.toNat + 1)) with
          | none => rw [hsub] at hEncEq; exact hEncEq
          | some suf =>
              rw [hsub] at hEncEq
              simp only [Option.map_some, List.length_append] at hEncEq ⊢
              rw [← hEncEq]
              exact congrArg some (Nat.add_assoc tot.toNat enc.length suf.length)
        exact hRec (idx + 1#64, (tot + BitVec.ofNat 64 enc.length, ())) m
          ⟨rfl, hNextIdx ▸ hAr.1, hNextIdx ▸ hNextTot ▸ hAr.2.2.2.1, hNextIdx ▸ hEncEq'⟩
          (by dsimp only [μ]; rw [hNextIdx]; exact hAr.2.2.2.2.2)
  · have hUlt : idx.ult src.len = false := by simp [BitVec.ult, hsLen, hDone]
    have hEqLen : idx.toNat = srs.length := Nat.le_antisymm hIdxLe (Nat.not_lt.mp hDone)
    rw [hEqLen, List.drop_length, show utf8EncodeList [] = some [] from rfl] at hEncEq
    simp only [Option.map_some, List.length_nil, Nat.add_zero] at hEncEq
    cases he : utf8EncodeList srs with
    | none => rw [he] at hEncEq; cases hEncEq
    | some out =>
        rw [he] at hEncEq hQ
        simp only [Option.map_some, Option.some.injEq] at hEncEq
        have hOutLt : out.length < 2 ^ 64 :=
          Nat.lt_of_le_of_lt (utf8EncodeList_length_le he) hsLt
        have hTotEq : tot = BitVec.ofNat 64 out.length := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hOutLt, hEncEq]
        refine ⟨(fun ht => by rw [hUlt] at ht; cases ht), fun _ => ?_⟩
        rw [valTuple_get2_2, hTotEq]
        exact hQ

private theorem utf8EncodeAllBody_wp {dst src : SliceVal} {m : _root_.Mem 64}
    {Q : Post HexDecodeRetTy} {A : AbortPost} (h : utf8EncodeAllSpec (dst, (src, ())) m Q A) :
    Expr.Wp [] Q Q A
      (utf8EncodeAllBody (V := Val) utf8EncodeLenSpec utf8WriteRuneSpec dst src) m := by
  rcases h with ⟨dbs, srs, R, hm, hQ⟩
  have hDProps := sliceBytes_props_of_sep hm
  have hdLen : dst.len.toNat = dbs.length := hDProps.2.1
  have hdLt : dbs.length < 2 ^ 64 := hDProps.2.2
  have hSProps := sliceRunes_props_of_sep (by rwa [sep_swap2] at hm)
  have hsLen : src.len.toNat = srs.length := hSProps.2.1
  have hsLt : 4 * srs.length < 2 ^ 64 := hSProps.2.2
  unfold utf8EncodeAllBody
  dsimp only [utf8EncodeAllPureSpec] at hQ
  refine wp_let (wp_call1 utf8EncodeLenSpec src m
    (fun res m' => m' = m ∧ res = match utf8EncodeList srs with
      | none => (false, (0#64, ()))
      | some out => (true, (BitVec.ofNat 64 out.length, ())))
    ⟨srs, sliceBytes dst dbs ⋆ R, by rwa [sep_swap2], by
      cases he : utf8EncodeList srs <;> exact ⟨rfl, rfl⟩⟩
    fun res m' ⟨hmEq, hresEq⟩ => ?_)
  rcases hmEq.symm with rfl
  rcases hresEq with rfl
  dsimp only [ValTuple.get, Utf8CountRetTy]
  cases he : utf8EncodeList srs with
  | none =>
      simp only [he] at hQ
      exact ⟨fun _ => hQ, fun hf => by cases hf⟩
  | some out =>
      have houtLe : out.length ≤ 4 * srs.length := utf8EncodeList_length_le he
      have hOut64 : out.length < 2 ^ 64 := Nat.lt_of_le_of_lt houtLe hsLt
      have hNeedNat : (BitVec.ofNat 64 out.length).toNat = out.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hOut64]
      simp only [he] at hQ
      refine wp_if ⟨(fun ht => by cases ht), fun _ => ?_⟩
      refine wp_if (wp_sliceLen_ltSize .u8 dst (BitVec.ofNat 64 out.length) m ?_)
      by_cases hShort : dbs.length < out.length
      · have hUlt : dst.len.ult (BitVec.ofNat 64 out.length) = true := by
          simp [BitVec.ult, hdLen, hNeedNat, hShort]
        simp only [hShort, ↓reduceIte] at hQ
        exact ⟨fun _ => hQ, (fun hf => by rw [hUlt] at hf; cases hf)⟩
      · have hUlt : dst.len.ult (BitVec.ofNat 64 out.length) = false := by
          simp [BitVec.ult, hdLen, hNeedNat, hShort]
        have houtFit : out.length ≤ dbs.length := Nat.le_of_not_lt hShort
        simp only [hShort, ↓reduceIte] at hQ
        refine ⟨(fun ht => by rw [hUlt] at ht; cases ht), fun _ => ?_⟩
        refine wp_let (wp_sliceLen (t := .rune) src m ?_)
        unfold Expr.forWhile
        dsimp only [Expr.Wp, ExprList.Wp, ValTuple.ofTup]
        let I : Val (.tuple [.size, .size]) → _root_.Mem 64 → Prop := fun st m' =>
          ∃ suf : List UInt8,
            st.1.toNat ≤ srs.length ∧ st.2.1.toNat ≤ out.length ∧
            utf8EncodeList (srs.drop st.1.toNat) = some suf ∧
            out = out.take st.2.1.toNat ++ suf ∧
            (sliceBytes dst (out.take st.2.1.toNat ++ dbs.drop st.2.1.toNat) ⋆
              (sliceRunes src srs ⋆ R)) m'
        let μ : Val (.tuple [.size, .size]) → _root_.Mem 64 → Nat := fun st _ =>
          srs.length - st.1.toNat
        intro Inv hclosed
        refine loop_inv_of_measure I μ Inv ?_
          (hi := ⟨out, Nat.zero_le _, Nat.zero_le _, he,
            by rw [show (0#64 : BitVec 64).toNat = 0 from rfl, List.take_zero, List.nil_append],
            by rw [show (0#64 : BitVec 64).toNat = 0 from rfl, List.take_zero, List.drop_zero,
              List.nil_append]; exact hm⟩)
        intro ⟨idx, pos, ()⟩ m' ⟨suf, hIdxLe, hPosLe, hSufEq, hOutSplit, hm'⟩ hRec
        dsimp only at hIdxLe hPosLe hSufEq hOutSplit hm'
        refine hclosed (idx, (pos, ())) m' ?_
        dsimp only [BinOp.wp, HareCmp.evalBits]
        rw [valTuple_get2_1]
        by_cases hDone : idx.toNat < srs.length
        · have hIdxUlt : idx.ult src.len = true := by simp [BitVec.ult, hsLen, hDone]
          refine ⟨fun _ => ?_, (fun hf => by rw [hIdxUlt] at hf; cases hf)⟩
          have hDrop : srs.drop idx.toNat =
              (srs[idx.toNat]'hDone) :: srs.drop (idx.toNat + 1) :=
            List.drop_eq_getElem_cons hDone
          rw [hDrop] at hSufEq
          unfold utf8EncodeList at hSufEq
          cases hscal : isUnicodeScalar (srs[idx.toNat]'hDone).toNat with
          | false =>
              simp only [hscal, Bool.false_eq_true, ↓reduceIte] at hSufEq
              cases hSufEq
          | true =>
              simp only [hscal, ↓reduceIte, Option.map_eq_some_iff] at hSufEq
              rcases hSufEq with ⟨suf', hSuf', hSufCat⟩
              subst hSufCat
              let rv := srs[idx.toNat]'hDone
              let enc := utf8EncodeScalar rv.toNat
              have hSufLen : out.length = pos.toNat +
                  ((utf8EncodeScalar (srs[idx.toNat]'hDone).toNat).length + suf'.length) := by
                have := congrArg List.length hOutSplit
                rw [List.length_append, List.length_append,
                  List.length_take, Nat.min_eq_left hPosLe] at this
                exact this
              have hAr := utf8_encAll_step_arith hDone hPosLe hSufLen houtFit
              have hCurLen : (out.take pos.toNat ++ dbs.drop pos.toNat).length = dbs.length := by
                rw [List.length_append, List.length_take, List.length_drop,
                  Nat.min_eq_left hPosLe]
                exact Nat.add_sub_cancel' hAr.1
              rw [valTuple_get2_2]
              refine wp_sliceIndexRune_unfolded idx hDone (by rwa [sep_swap2] at hm') ?_
              refine ⟨(fun w m'' =>
                  (sliceBytes dst (out.take (pos.toNat + enc.length) ++
                    dbs.drop (pos.toNat + enc.length)) ⋆ (sliceRunes src srs ⋆ R)) m'' ∧
                  w = BitVec.ofNat 64 enc.length),
                (fun _ _ => False),
                ⟨out.take pos.toNat ++ dbs.drop pos.toNat, sliceRunes src srs ⋆ R, hm', hscal,
                  by rw [hCurLen]; exact hAr.2.2.2.1,
                  fun m'' hm'' => by
                    have hTakeCur :
                        (out.take pos.toNat ++ dbs.drop pos.toNat).take pos.toNat =
                          out.take pos.toNat := by
                      rw [List.take_append_of_le_length
                        (by rw [List.length_take, Nat.min_eq_left hPosLe]; exact Nat.le_refl _)]
                      exact List.take_of_length_le
                        (by rw [List.length_take, Nat.min_eq_left hPosLe]; exact Nat.le_refl _)
                    have hTakeDrop : (out.take pos.toNat).drop (pos.toNat + enc.length) = [] :=
                      List.drop_eq_nil_of_le
                        (by rw [List.length_take, Nat.min_eq_left hPosLe]
                            exact Nat.le_add_right _ _)
                    have hDropCur :
                        (out.take pos.toNat ++ dbs.drop pos.toNat).drop
                          (pos.toNat + enc.length) = dbs.drop (pos.toNat + enc.length) := by
                      rw [List.drop_append, hTakeDrop, List.nil_append, List.drop_drop,
                        List.length_take, Nat.min_eq_left hPosLe,
                        Nat.add_sub_of_le (Nat.le_add_right _ _)]
                    have hOutTake := utf8_out_take_eq hPosLe hOutSplit
                    rw [hTakeCur, hDropCur, ← hOutTake] at hm''
                    exact ⟨hm'', rfl⟩⟩,
                fun w m'' ⟨hm'', hw⟩ => ?_, fun _ _ hF => False.elim hF⟩
              rcases hw with rfl
              have hNextIdx : (idx + 1#64).toNat = idx.toNat + 1 :=
                bv64_add_const_toNat idx (k := 1) (Nat.lt_of_le_of_lt hAr.2.2.2.2.1 hsLt)
              have hWnat : (BitVec.ofNat 64 enc.length).toNat = enc.length := by
                have hEncDbs := Nat.le_trans (Nat.le_add_left _ pos.toNat) hAr.2.2.2.1
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hEncDbs hdLt)]
              have hNextPos : (pos + BitVec.ofNat 64 enc.length).toNat =
                  pos.toNat + enc.length := by
                rw [BitVec.toNat_add, hWnat,
                  Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hAr.2.2.2.1 hdLt)]
              have hOutNext : out = out.take (pos.toNat + enc.length) ++ suf' := by
                rw [utf8_out_take_eq hPosLe hOutSplit, List.append_assoc]
                exact hOutSplit
              exact hRec (idx + 1#64, (pos + BitVec.ofNat 64 enc.length, ())) m''
                ⟨suf', hNextIdx ▸ hAr.2.2.2.2.2.1, hNextPos ▸ hAr.2.2.1,
                  hNextIdx ▸ hSuf', hNextPos ▸ hOutNext, hNextPos ▸ hm''⟩
                (by dsimp only [μ]; rw [hNextIdx]; exact hAr.2.2.2.2.2.2)
        · have hIdxUlt : idx.ult src.len = false := by simp [BitVec.ult, hsLen, hDone]
          have hEqLen : idx.toNat = srs.length := Nat.le_antisymm hIdxLe (Nat.not_lt.mp hDone)
          rw [hEqLen, List.drop_length, show utf8EncodeList [] = some [] from rfl] at hSufEq
          have hSufNil : suf = [] := Option.some.inj hSufEq.symm
          subst hSufNil
          rw [List.append_nil] at hOutSplit
          have hPosEqLen : pos.toNat = out.length := by
            have := congrArg List.length hOutSplit
            rw [List.length_take, Nat.min_eq_left hPosLe] at this
            exact this.symm
          have hPosEqBV : pos = BitVec.ofNat 64 out.length := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hOut64, hPosEqLen]
          rw [hPosEqLen] at hm'
          rw [List.take_length] at hm'
          refine ⟨(fun ht => by rw [hIdxUlt] at ht; cases ht), fun _ => ?_⟩
          dsimp only [Expr.Wp, ExprList.Wp, Expr.mkTagged, CastOp.wp, ValTuple.ofTup]
          rw [valTuple_get2_2, hPosEqBV]
          exact hQ m' hm'

private theorem utf8DecodeAllBody_wp {dst src : SliceVal} {m : _root_.Mem 64}
    {Q : Post HexDecodeRetTy} {A : AbortPost} (h : utf8DecodeAllSpec (dst, (src, ())) m Q A) :
    Expr.Wp [] Q Q A
      (utf8DecodeAllBody (V := Val) utf8CountRunesSpec utf8StepRawSpec dst src) m := by
  rcases h with ⟨drs, sbs, R, hm, hQ⟩
  have hDProps := sliceRunes_props_of_sep hm
  have hdLen : dst.len.toNat = drs.length := hDProps.2.1
  have hdLt : 4 * drs.length < 2 ^ 64 := hDProps.2.2
  have hSProps := sliceBytes_props_of_sep (by rwa [sep_swap2] at hm)
  have hsLen : src.len.toNat = sbs.length := hSProps.2.1
  have hsLt : sbs.length < 2 ^ 64 := hSProps.2.2
  unfold utf8DecodeAllBody
  dsimp only [utf8DecodeAllPureSpec] at hQ
  refine wp_let (wp_call1 utf8CountRunesSpec src m
    (fun res m' => m' = m ∧ res = match utf8DecodeList sbs with
      | none => (false, (0#64, ()))
      | some rs => (true, (BitVec.ofNat 64 rs.length, ())))
    ⟨sbs, sliceRunes dst drs ⋆ R, by rwa [sep_swap2], by
      cases hd : utf8DecodeList sbs <;> exact ⟨rfl, rfl⟩⟩
    fun res m' ⟨hmEq, hresEq⟩ => ?_)
  rcases hmEq.symm with rfl
  rcases hresEq with rfl
  dsimp only [ValTuple.get, Utf8CountRetTy]
  cases hd : utf8DecodeList sbs with
  | none =>
      simp only [hd] at hQ
      exact ⟨fun _ => hQ, fun hf => by cases hf⟩
  | some rs =>
      have hrsLe : rs.length ≤ sbs.length := utf8DecodeList_length_le hd
      have hrs64 : rs.length < 2 ^ 64 := Nat.lt_of_le_of_lt hrsLe hsLt
      have hNeedNat : (BitVec.ofNat 64 rs.length).toNat = rs.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrs64]
      simp only [hd] at hQ
      refine wp_if ⟨(fun ht => by cases ht), fun _ => ?_⟩
      refine wp_if (wp_sliceLen_ltSize .rune dst (BitVec.ofNat 64 rs.length) m ?_)
      by_cases hShort : drs.length < rs.length
      · have hUlt : dst.len.ult (BitVec.ofNat 64 rs.length) = true := by
          simp [BitVec.ult, hdLen, hNeedNat, hShort]
        simp only [hShort, ↓reduceIte] at hQ
        exact ⟨fun _ => hQ, (fun hf => by rw [hUlt] at hf; cases hf)⟩
      · have hUlt : dst.len.ult (BitVec.ofNat 64 rs.length) = false := by
          simp [BitVec.ult, hdLen, hNeedNat, hShort]
        have hrsFit : rs.length ≤ drs.length := Nat.le_of_not_lt hShort
        simp only [hShort, ↓reduceIte] at hQ
        refine ⟨(fun ht => by rw [hUlt] at ht; cases ht), fun _ => ?_⟩
        refine wp_let (wp_sliceLen (t := .u8) src m ?_)
        refine wp_let (wp_sliceLen (t := .rune) dst m ?_)
        unfold Expr.forWhile
        dsimp only [Expr.Wp, ExprList.Wp, ValTuple.ofTup]
        let I : Val (.tuple [.size, .size]) → _root_.Mem 64 → Prop := fun st m' =>
          ∃ suf : List (BitVec 32),
            st.1.toNat ≤ sbs.length ∧ st.2.1.toNat ≤ rs.length ∧
            utf8DecodeList (sbs.drop st.1.toNat) = some suf ∧
            rs = rs.take st.2.1.toNat ++ suf ∧
            (sliceRunes dst (rs.take st.2.1.toNat ++ drs.drop st.2.1.toNat) ⋆
              (sliceBytes src sbs ⋆ R)) m'
        let μ : Val (.tuple [.size, .size]) → _root_.Mem 64 → Nat := fun st _ =>
          sbs.length - st.1.toNat
        intro Inv hclosed
        refine loop_inv_of_measure I μ Inv ?_
          (hi := ⟨rs, Nat.zero_le _, Nat.zero_le _, hd,
            by rw [show (0#64 : BitVec 64).toNat = 0 from rfl, List.take_zero, List.nil_append],
            by rw [show (0#64 : BitVec 64).toNat = 0 from rfl, List.take_zero, List.drop_zero,
              List.nil_append]; exact hm⟩)
        intro ⟨pos, outIdx, ()⟩ m' ⟨suf, hPosLe, hOutLe, hSufEq, hRsSplit, hm'⟩ hRec
        dsimp only at hPosLe hOutLe hSufEq hRsSplit hm'
        refine hclosed (pos, (outIdx, ())) m' ?_
        dsimp only [BinOp.wp, HareCmp.evalBits]
        rw [valTuple_get2_1]
        by_cases hDone : pos.toNat < sbs.length
        · have hPosUlt : pos.ult src.len = true := by simp [BitVec.ult, hsLen, hDone]
          refine ⟨fun _ => ?_, (fun hf => by rw [hPosUlt] at hf; cases hf)⟩
          have hNe : sbs.drop pos.toNat ≠ [] := list_drop_ne_nil_of_lt hDone
          rw [utf8DecodeList_eq_step hNe] at hSufEq
          cases hstep : utf8StepPure sbs pos.toNat with
          | more => have hst' : utf8StepList (sbs.drop pos.toNat) = .more := hstep
                    rw [hst'] at hSufEq; cases hSufEq
          | invalid => have hst' : utf8StepList (sbs.drop pos.toNat) = .invalid := hstep
                       rw [hst'] at hSufEq; cases hSufEq
          | ok cp sz =>
              have hst' : utf8StepList (sbs.drop pos.toNat) = .ok cp sz := hstep
              have hspec := utf8StepList_ok_spec hst'
              have hszLeDrop : sz ≤ (sbs.drop pos.toNat).length := hspec.2.1
              rw [List.length_drop] at hszLeDrop
              rw [hst', Option.map_eq_some_iff] at hSufEq
              rcases hSufEq with ⟨suf', hSuf', hSufCat⟩
              subst hSufCat
              have hRsLen : rs.length = outIdx.toNat + (suf'.length + 1) := by
                have := congrArg List.length hRsSplit
                rw [List.length_append, List.length_cons,
                  List.length_take, Nat.min_eq_left hOutLe] at this
                exact this
              have hAr := utf8_decAll_step_arith hDone hRsLen hrsFit hspec.1 hszLeDrop
              rw [valTuple_get2_2]
              refine ⟨(fun raw m'' => m'' = m' ∧ raw = (1#8, (cp, (BitVec.ofNat 64 sz, ())))),
                (fun _ _ => False),
                ⟨sbs, sliceRunes dst (rs.take outIdx.toNat ++ drs.drop outIdx.toNat) ⋆ R,
                  by rwa [sep_swap2] at hm', by rw [hstep]; exact ⟨rfl, rfl⟩⟩,
                fun raw m'' hraw => ?_, fun _ _ hF => False.elim hF⟩
              dsimp only at hraw
              rcases hraw with ⟨hmEq', rfl⟩
              rcases hmEq'.symm with rfl
              rw [(valTuple_get_raw 1#8 cp (BitVec.ofNat 64 sz)).1,
                (valTuple_get_raw 1#8 cp (BitVec.ofNat 64 sz)).2.1,
                (valTuple_get_raw 1#8 cp (BitVec.ofNat 64 sz)).2.2]
              refine wp_and_pure
                (fun _ => wp_cmpU8 .eq 1#8 1#8 m')
                (fun _ => wp_var_ltSize outIdx dst.len m') ?_
              have hOutUlt : outIdx.ult dst.len = true := by
                simp [BitVec.ult, hdLen, hAr.1]
              dsimp only [HareCmp.evalBits]
              simp only [show (1#8 == 1#8) = true from rfl, hOutUlt,
                Bool.and_self]
              refine ⟨fun _ => ?_, fun hf => by cases hf⟩
              have hPreLen : (rs.take outIdx.toNat).length = outIdx.toNat := by
                rw [List.length_take, Nat.min_eq_left hOutLe]
              have hSufDrop : 0 < (drs.drop outIdx.toNat).length := by
                rw [List.length_drop]; exact hAr.2.1
              refine wp_let (wp_sliceStoreRune_append outIdx cp hPreLen.symm hSufDrop hm'
                fun m3 hm3 => ?_)
              have hDropRs : rs.drop outIdx.toNat = cp :: suf' := by
                have := congrArg (List.drop outIdx.toNat) hRsSplit
                have hDropPre : (rs.take outIdx.toNat).drop outIdx.toNat = [] :=
                  List.drop_eq_nil_of_le (Nat.le_of_eq hPreLen)
                rw [List.drop_append, hDropPre, hPreLen, Nat.sub_self, List.drop_zero,
                  List.nil_append] at this
                exact this
              have hGetRs : rs[outIdx.toNat]'hAr.2.2.1 = cp := by
                have h0 := List.drop_eq_getElem_cons hAr.2.2.1
                rw [hDropRs] at h0
                exact (List.cons.inj h0).1.symm
              have hRsTakeNext : rs.take (outIdx.toNat + 1) = rs.take outIdx.toNat ++ [cp] := by
                rw [List.take_succ_eq_append_getElem hAr.2.2.1, hGetRs]
              have hRsNextSplit : rs = rs.take (outIdx.toNat + 1) ++ suf' := by
                rw [hRsTakeNext, List.append_assoc, List.singleton_append]
                exact hRsSplit
              have hNextPos : (pos + BitVec.ofNat 64 sz).toNat = pos.toNat + sz :=
                bv64_add_const_toNat pos (Nat.lt_of_le_of_lt hAr.2.2.2.1 hsLt)
              have hNextOut : (outIdx + 1#64).toNat = outIdx.toNat + 1 :=
                bv64_add_const_toNat outIdx (k := 1) (Nat.lt_of_le_of_lt hAr.2.2.2.2.2.1 hdLt)
              rw [← hRsTakeNext, List.drop_drop] at hm3
              rw [List.drop_drop] at hSuf'
              exact hRec (pos + BitVec.ofNat 64 sz, (outIdx + 1#64, ())) m3
                ⟨suf', hNextPos ▸ hAr.2.2.2.1, hNextOut ▸ hAr.2.2.2.2.1,
                  hNextPos ▸ hSuf', hNextOut ▸ hRsNextSplit, hNextOut ▸ hm3⟩
                (by dsimp only [μ]; rw [hNextPos]; exact hAr.2.2.2.2.2.2)
        · have hPosUlt : pos.ult src.len = false := by simp [BitVec.ult, hsLen, hDone]
          have hEqLen : pos.toNat = sbs.length := Nat.le_antisymm hPosLe (Nat.not_lt.mp hDone)
          rw [hEqLen, List.drop_length, show utf8DecodeList [] = some [] from rfl] at hSufEq
          have hSufNil : suf = [] := Option.some.inj hSufEq.symm
          subst hSufNil
          rw [List.append_nil] at hRsSplit
          have hOutEqLen : outIdx.toNat = rs.length := by
            have := congrArg List.length hRsSplit
            rw [List.length_take, Nat.min_eq_left hOutLe] at this
            exact this.symm
          have hOutEqBV : outIdx = BitVec.ofNat 64 rs.length := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrs64, hOutEqLen]
          rw [hOutEqLen, List.take_length] at hm'
          refine ⟨(fun ht => by rw [hPosUlt] at ht; cases ht), fun _ => ?_⟩
          dsimp only [Expr.Wp, ExprList.Wp, Expr.mkTagged, CastOp.wp, ValTuple.ofTup]
          rw [valTuple_get2_2, hOutEqBV]
          exact hQ m' hm'

/-- Total abort-free WP correctness of `utf8Mod` (`A := fun _ _ => False`, `<= std3`). -/
public theorem utf8Mod_wp : utf8Mod.Wp utf8Specs := by
  unfold ClosedModule.Wp utf8Mod
  dsimp only [Module.Wp]
  refine ⟨utf8ScalarLenSpec, fun ⟨r, ()⟩ m Q A h => utf8ScalarLenBody_wp r m h, ?_⟩
  refine ⟨utf8WriteRuneSpec, fun ⟨dst, pos, r, ()⟩ m Q A h => wp_utf8WriteRuneBody_aux h, ?_⟩
  refine ⟨utf8StepRawSpec, fun ⟨src, pos, ()⟩ m Q A h => utf8StepBody_wp h, ?_⟩
  refine ⟨utf8CountRunesSpec, fun ⟨src, ()⟩ m Q A h => utf8CountRunesBody_wp h, ?_⟩
  refine ⟨utf8EncodeLenSpec, fun ⟨src, ()⟩ m Q A h => utf8EncodeLenBody_wp h, ?_⟩
  refine ⟨utf8SzSpec, fun ⟨r, ()⟩ m Q A h => utf8SzBody_wp h, ?_⟩
  refine ⟨utf8RuneSzSpec, fun ⟨b, ()⟩ m Q A h => utf8RuneSzBody_wp h, ?_⟩
  refine ⟨utf8EncoderuneSpec, fun ⟨dst, r, ()⟩ m Q A h => utf8EncoderuneBody_wp h, ?_⟩
  refine ⟨utf8DecodeOneSpec, fun ⟨src, ()⟩ m Q A h => utf8DecodeOneBody_wp h, ?_⟩
  refine ⟨utf8ValidateSpec, fun ⟨src, ()⟩ m Q A h => utf8ValidateBody_wp h, ?_⟩
  refine ⟨utf8NextSpec, fun ⟨src, pos, ()⟩ m Q A h => utf8NextBody_wp h, ?_⟩
  refine ⟨utf8EncodeAllSpec, fun ⟨dst, src, ()⟩ m Q A h => utf8EncodeAllBody_wp h, ?_⟩
  refine ⟨utf8DecodeAllSpec, fun ⟨dst, src, ()⟩ m Q A h => utf8DecodeAllBody_wp h, ?_⟩
  repeat (first
    | exact LeanQbe.T.Frontend.Hare.TRel.nil_wf
    | apply LeanQbe.T.Frontend.Hare.TRel.cons_wf
    | exact (fun _ _ _ _ h => h))

/-- End-to-end compiler correctness for `utf8Mod` via `ClosedModule.toT_ok` (`<= std3`). -/
public theorem utf8Mod_toT_ok :
    ∃ Γ : LeanQbe.T.Env,
      ModuleOk Γ utf8TMod ∧
      TRel (fun sig spec sym => FnOk Γ sig.1 sig.2 spec sym)
        utf8Specs utf8Mod.exportSyms :=
  utf8Mod.toT_ok utf8Mod_wf utf8Mod_wp

end WfAndHelpers

end LeanQbe.T.Frontend.Hare.Std
