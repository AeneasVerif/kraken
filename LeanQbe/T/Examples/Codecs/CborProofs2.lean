/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Codecs.Spec
public import LeanQbe.T.Examples.Codecs.CborSpec
public import LeanQbe.T.Examples.Codecs.CborProgram
public import LeanQbe.T.Examples.Codecs.CborProofs1
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.WP
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Codecs.ProofKit
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Arith
import LeanQbe.T.Logic.FrameCalc
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.C0Grind
meta import LeanQbe.T.Logic.C0Grind

/-!
# Verified RFC 8949 Deterministic CBOR Validator Proofs — Part 2 (`Codecs.CborProofs2`)

FrameCalc WP proofs (`<= std3`, `framecalc.check = true`) for:
* `cbor_det_head_valid` (`cborDetHeadValid_wp`)
* `cbor_decode_bytes` (`cborDecodeBytes_wp`)
* `cbor_pop_frames` (`cborPopFrames_wp`)
* `cbor_validate_det` (`cborValidateDet_wp`)
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option framecalc.check true

namespace LeanQbe.T.Examples.Codecs

open Std Std.ExtHashMap LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.RegionBytes
open LeanQbe.T.FC.Index64

public section

private theorem cborDetHeadValid_short {src : List UInt8} {pos srcLen : BitVec 64}
    (hsLen : srcLen.toNat ≤ src.length) (hpos : pos.toNat < srcLen.toNat)
    (hc : (BitVec.setWidth 64 (BitVec.ofInt 8
      (Int.ofBytes ((src.drop pos.toNat).take 1))) &&& 31#64).toNat < 24) :
    (cborDecodeDetHeadAt (src.take srcLen.toNat) pos.toNat).isSome = true := by
  have hlt_orig := Nat.lt_of_lt_of_le hpos hsLen
  have hlt_src : pos.toNat < (src.take srcLen.toNat).length := by
    rw [List.length_take_of_le hsLen]; exact hpos
  rw [FC.ofInt_ofBytes_take1 src pos.toNat hlt_orig, bv64_and31_toNat] at hc
  unfold cborDecodeDetHeadAt
  rw [dite_eq_left hlt_src]; simp [List.getElem_take, hc]

theorem cborDetHeadValid_wp (Γ : Env) (hExtLen : Γ.Has "cbor_ext_len" cborExtLenSpec)
    (hReadBe : Γ.Has "cbor_read_be" cborReadBeSpec) (hFloat : Γ.Has "cbor_float_ok" cborFloatOkSpec)
    (hExtMin : Γ.Has "cbor_ext_min" cborExtMinSpec) :
    ∀ xs m Q X, cborDetHeadValidSpec xs m Q X → Func.wp Γ cbor_det_head_valid_body xs m Q X := by
  rintro ⟨srcPtr, pos, srcLen, ⟨⟩⟩ mem Q X ⟨src, R, hsLen, hsFit, hm, hQ⟩
  unfold Func.wp cbor_det_head_valid_body
  sym =>
    fsteps_nogrp
    · tactic => simpa [cborDecodeDetHeadAt_isSome_ge hsLen hc] using hQ
    · tactic =>
        have hpos := Nat.lt_of_not_le (by assumption : ¬ srcLen.toNat ≤ pos.toNat)
        rwa [cborDetHeadValid_short hsLen hpos hc] at hQ
    · tactic =>
        have hpos := Nat.lt_of_not_le (by assumption : ¬ srcLen.toNat ≤ pos.toNat)
        have hlt_orig := Nat.lt_of_lt_of_le hpos hsLen
        have hlt_src : pos.toNat < (src.take srcLen.toNat).length := by
          rw [List.length_take_of_le hsLen]; exact hpos
        have hb0 : (src.take srcLen.toNat)[pos.toNat]'hlt_src = src[pos.toNat]'hlt_orig :=
          List.getElem_take
        have hmtEq := u8_bv64_div32 src[pos.toNat]; have haiEq := bv64_and31_toNat src[pos.toNat]
        have htkLen : (src.take srcLen.toNat).length = srcLen.toNat := List.length_take_of_le hsLen
        sym =>
          ftactic =>
            dsimp +zetaDelta only at hc ⊢
            rw [FC.ofInt_ofBytes_take1 src pos.toNat hlt_orig] at hc ⊢
            have hai : ¬ src[pos.toNat].toNat % 32 < 24 := haiEq ▸ hc
          fcall hExtLen; fsteps_nogrp
          · tactic =>
              have h27 := cborExtLen_eq0_gt27 src[pos.toNat] hai hc
              have hnone : (cborDecodeDetHeadAt (src.take srcLen.toNat) pos.toNat).isSome =
                  false := by
                unfold cborDecodeDetHeadAt; rw [dite_eq_left hlt_src]; simp [hb0, hai, h27]
              rwa [hnone] at hQ
          · tactic =>
              rcases cborExtLen_ne0_bounds src[pos.toNat] hai (by assumption) with
                ⟨hge24, hle27, _, _, _⟩
              have hc2 := bv64_extLen_lt_elim src[pos.toNat] hge24 hle27 hc
              rw [bv64_sub_sub1_eq hpos] at hc2
              have hno : ¬ pos.toNat + 1 + cborArgBytes (src[pos.toNat].toNat % 32) ≤
                  srcLen.toNat := fun h => Nat.not_lt.mpr (Nat.le_sub_of_add_le' h) hc2
              have hnone : (cborDecodeDetHeadAt (src.take srcLen.toNat) pos.toNat).isSome =
                  false := by
                unfold cborDecodeDetHeadAt; rw [dite_eq_left hlt_src]
                simp [hb0, hai, hle27, htkLen, hno]
              rwa [hnone] at hQ
          · tactic =>
              rcases cborExtLen_ne0_bounds src[pos.toNat] hai (by assumption) with
                ⟨hge24, hle27, hkpos, hk8, hamin⟩
              have hc2 := bv64_extLen_not_lt_elim src[pos.toNat] hge24 hle27 hc
              rw [bv64_sub_sub1_eq hpos] at hc2
              have hbound : pos.toNat + 1 + cborArgBytes (src[pos.toNat].toNat % 32) ≤
                  srcLen.toNat := by omega
              have htake := sliceRange_take_prefix src srcLen.toNat (pos.toNat + 1)
                (pos.toNat + 1 + cborArgBytes (src[pos.toNat].toNat % 32)) hbound
              let v := decodeBeNat (sliceRange src (pos.toNat + 1)
                (pos.toNat + 1 + cborArgBytes (src[pos.toNat].toNat % 32)))
              have hvlt : v < 2 ^ 64 := decodeBeNat_lt_u64 (by
                rw [sliceRange_len src _ _ (Nat.le_add_right _ _) (Nat.le_trans hbound hsLen),
                  Nat.add_sub_cancel_left]; exact hk8)
              have hp1 := (ProofKit.bv64_step1_bv hpos).1
              have hp1m : (pos.toNat + (OfNat.ofNat 1 : Nat)) % 2 ^ 64 = pos.toNat + 1 :=
                Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hpos srcLen.isLt)
              have hkm : cborArgBytes (src[pos.toNat].toNat % 32) % 2 ^ 64 =
                  cborArgBytes (src[pos.toNat].toNat % 32) :=
                Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hk8 (by decide))
              have h31 : BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 31) = 31#64 := rfl
              sym =>
                fcall hReadBe; fsteps_nogrp
                · tactic =>
                    obtain ⟨h24e, hspec⟩ := cborDetHeadAt_mt7_ai24_isSome src pos.toNat srcLen.toNat
                      hsLen hlt_orig hlt_src hb0 hmtEq haiEq (by assumption) (by assumption)
                      hbound htake
                    rw [h31, bv64_extLen_toNat src[pos.toNat] hge24 hle27, hp1m,
                      Nat.mod_eq_of_lt hvlt, show OfNat.ofNat 32 % 2 ^ 64 = 32 from rfl] at hc
                    rwa [hspec, decide_eq_true (by simpa [v, h24e, cborArgBytes] using hc)] at hQ
                · tactic =>
                    obtain ⟨h24e, hspec⟩ := cborDetHeadAt_mt7_ai24_isSome src pos.toNat srcLen.toNat
                      hsLen hlt_orig hlt_src hb0 hmtEq haiEq (by assumption) (by assumption)
                      hbound htake
                    rw [h31, bv64_extLen_toNat src[pos.toNat] hge24 hle27, hp1m,
                      Nat.mod_eq_of_lt hvlt, show OfNat.ofNat 32 % 2 ^ 64 = 32 from rfl] at hc
                    rwa [hspec, decide_eq_false (by simpa [v, h24e, cborArgBytes] using hc)] at hQ
                · fcall hFloat; fsteps_nogrp; tactic =>
                    have hm7 : src[pos.toNat].toNat / 32 = 7 := by
                      have := congrArg BitVec.toNat (by assumption : _ = _)
                      rw [show (OfNat.ofNat 5 : Nat) = 5 from rfl, hmtEq] at this; simpa using this
                    have haiBv : BitVec.setWidth 64 src[pos.toNat].toBitVec &&& 31#64 =
                        BitVec.ofNat 64 (src[pos.toNat].toNat % 32) := BitVec.eq_of_toNat_eq (by
                      simp [haiEq, Nat.mod_eq_of_lt
                        (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide : 32 < 2 ^ 64))])
                    have ha25 : src[pos.toNat].toNat % 32 = 25 ∨ src[pos.toNat].toNat % 32 = 26 ∨
                        src[pos.toNat].toNat % 32 = 27 := by
                      have hne24 : src[pos.toNat].toNat % 32 ≠ 24 := fun h =>
                        (by assumption : _ ≠ _) (BitVec.eq_of_toNat_eq (by
                          rw [h31]; simp [haiEq, h]))
                      omega
                    have hbSrc : pos.toNat + 1 +
                        cborArgBytes ((src.take srcLen.toNat)[pos.toNat].toNat % 32) ≤
                        (src.take srcLen.toNat).length := by rw [hb0, htkLen]; exact hbound
                    have hfSpec := cborDecodeDetHeadAt_mt7_float (src.take srcLen.toNat) pos.toNat
                      hlt_src (hb0 ▸ hm7) (hb0 ▸ ha25) hbSrc
                    simp only [hb0] at hfSpec; rw [hfSpec] at hQ; change Q _ mem
                    rcases ha25 with ha | ha | ha <;>
                      (have hbd := hbound; simp [ha, cborArgBytes] at hbd; rw [haiBv]
                       simp only [ha, BitVec.toNat_ofNat, hp1, cborArgBytes] at hQ ⊢
                       rw [sliceRange_take_prefix src srcLen.toNat (pos.toNat + 1) _ hbd] at hQ
                       simpa [ha, hge24, hle27, cborArgBytes, UInt64.ofNat] using hQ)
                · fcall hExtMin; fsteps_nogrp
                  · tactic =>
                      have hne7 : BitVec.setWidth 64 src[pos.toNat].toBitVec >>> 5 ≠ 7#64 :=
                        by assumption
                      have hspec := cborDetHeadAt_ext_isSome src pos.toNat srcLen.toNat hsLen
                        hlt_orig hlt_src hb0 hmtEq hne7 hai hle27 hbound htake
                      rw [h31, bv64_extLen_toNat src[pos.toNat] hge24 hle27, hp1m,
                        Nat.mod_eq_of_lt hvlt] at hc
                      rwa [hspec, decide_eq_true
                        (by simpa [hne7, haiEq, hge24, hle27, Nat.mod_eq_of_lt hamin] using hc)]
                        at hQ
                  · tactic =>
                      have hne7 : BitVec.setWidth 64 src[pos.toNat].toBitVec >>> 5 ≠ 7#64 :=
                        by assumption
                      have hspec := cborDetHeadAt_ext_isSome src pos.toNat srcLen.toNat hsLen
                        hlt_orig hlt_src hb0 hmtEq hne7 hai hle27 hbound htake
                      rw [h31, bv64_extLen_toNat src[pos.toNat] hge24 hle27, hp1m,
                        Nat.mod_eq_of_lt hvlt] at hc
                      rwa [hspec, decide_eq_false
                        (by simpa [hne7, haiEq, hge24, hle27, Nat.mod_eq_of_lt hamin] using hc)]
                        at hQ

private theorem cborDecodeHead_mt_eq {b0 : UInt8} {rest : List UInt8} {mt len : Nat}
    {payload : List UInt8} (h : cborDecodeHead (b0 :: rest) = some (mt, len, payload)) :
    mt = b0.toNat / 32 := by
  unfold cborDecodeHead at h
  by_cases hu : b0.toNat % 32 < 24 <;> simp only [hu, ↓reduceIte] at h
  · simp at h; exact h.1.symm
  · by_cases h7 : (b0.toNat / 32 == 7 && b0.toNat % 32 != 24) = true <;>
      simp only [h7, ↓reduceIte] at h
    · cases h
    · by_cases h27 : b0.toNat % 32 ≤ 27 <;> simp only [h27, ↓reduceIte] at h
      · by_cases hrl : rest.length < cborArgBytes (b0.toNat % 32) <;>
          simp only [hrl, ↓reduceIte] at h
        · cases h
        · by_cases hmin : decodeBeNat (rest.take (cborArgBytes (b0.toNat % 32))) <
              (if (b0.toNat / 32 == 7) = true then 32 else cborArgMin (b0.toNat % 32)) <;>
            simp only [hmin, ↓reduceIte] at h
          · cases h
          · simp at h; exact h.1.symm
      · cases h

private theorem cborDecodeBytes_bad_mt {b0 : UInt8} {rest : List UInt8} {emt : Nat}
    (hne : b0.toNat / 32 ≠ emt) : cborDecodeBytes emt (b0 :: rest) = none := by
  unfold cborDecodeBytes
  by_cases hbad : (emt != 2 && emt != 3) = true
  · simp [hbad]
  · simp only [hbad]; cases hd : cborDecodeHead (b0 :: rest) with
    | none => rfl
    | some x => rcases x with ⟨mt, _, _⟩; have := cborDecodeHead_mt_eq hd
                simp [bne_iff_ne.mpr (fun h => hne (this.symm.trans h))]

private abbrev CborDecBytesPost (emt dstCap : Nat) (enc dst dst' : List UInt8)
    (rc : BitVec 64) : Prop :=
  match cborDecodeBytes emt enc with
  | some p => if p.length ≤ dstCap then rc = BitVec.ofNat 64 p.length ∧ dst'.take p.length = p
              else rc = 0xffffffffffffffff#64 ∧ dst' = dst
  | none => rc = 0xffffffffffffffff#64 ∧ dst' = dst

private theorem cborDecodeBytes_cap_fail {emt : Nat} {enc payload : List UInt8} {dstCap : Nat}
    {dst : List UInt8} (hdec : cborDecodeHead enc = some (emt, payload.length, payload))
    (hnc : ¬ payload.length ≤ dstCap) :
    CborDecBytesPost emt dstCap enc dst dst 0xffffffffffffffff#64 := by
  dsimp only [CborDecBytesPost]; unfold cborDecodeBytes
  by_cases hbad : (emt != 2 && emt != 3) = true
  · simp [hbad]
  · simp only [hbad, ↓reduceIte, hdec, bne_self_eq_false, Bool.false_or, Bool.false_eq_true]
    by_cases h3 : (emt == 3 && !validUtf8 payload) = true <;> simp [h3, hnc]

private theorem cborDecodeBytes_none_eq {emt : Nat} {enc : List UInt8}
    (h : cborDecodeBytes emt enc = none) {dstCap : Nat} {dst : List UInt8} :
    CborDecBytesPost emt dstCap enc dst dst 0xffffffffffffffff#64 := by
  simp [CborDecBytesPost, h]

private theorem cborDecodeBytes_copy_match {src dst dst' : List UInt8}
    {srcLen dstCap hlen val emt : Nat} (hmt : emt = 2 ∨ emt = 3) (hsLen : srcLen ≤ src.length)
    (hdec : cborDecodeHead (src.take srcLen) = some (emt, val, (src.take srcLen).drop hlen))
    (hdstLen : (src.take srcLen).drop hlen = sliceRange src hlen (hlen + val))
    (hvlen : val = srcLen - hlen) (hcap : val ≤ dstCap) {rc : BitVec 64}
    (hcopy : let seg := sliceRange src hlen (hlen + val)
      if BitVec.ofNat 64 emt == 3#64 && !validUtf8 seg then rc = 0xffffffffffffffff#64 ∧ dst' = dst
      else rc = BitVec.ofNat 64 val ∧ dst'.take val = seg) :
    CborDecBytesPost emt dstCap (src.take srcLen) dst dst' rc := by
  dsimp only [CborDecBytesPost]
  have hmtBad : (emt != 2 && emt != 3) = false := by rcases hmt with rfl | rfl <;> rfl
  have hsl : ((src.take srcLen).drop hlen).length = val := by
    simp [List.length_take_of_le hsLen, hvlen]
  unfold cborDecodeBytes; simp only [hmtBad, Bool.false_eq_true, ↓reduceIte, hdec]
  rw [← hdstLen] at hcopy
  rcases hmt with rfl | rfl
  · simp [show (BitVec.ofNat 64 2 == 3#64) = false by decide, hsl, hcap] at hcopy ⊢; exact hcopy
  · simp only [show (3 != 3) = false by decide, Bool.false_or,
      show (BitVec.ofNat 64 3 == 3#64) = true by decide, Bool.true_and] at hcopy ⊢
    by_cases hu : validUtf8 ((src.take srcLen).drop hlen) <;> simp [hu, hsl, hcap] at hcopy ⊢ <;>
      exact hcopy

private theorem cborDecBytes_small_ctx {b0 : UInt8} {rest src : List UInt8}
    {srcLen expectedMt : BitVec 64} (htk : src.take srcLen.toNat = b0 :: rest)
    (hspos : 0 < srcLen.toNat) (hmteq : BitVec.setWidth 64 b0.toBitVec >>> 5 = expectedMt)
    (haiLt : (BitVec.setWidth 64 b0.toBitVec &&& 31#64).toNat < 24) :
    b0.toNat / 32 = expectedMt.toNat ∧ b0.toNat % 32 < 24 ∧
    cborDecodeHead (src.take srcLen.toNat) = some (expectedMt.toNat, b0.toNat % 32, rest) ∧
    (srcLen - 1#64).toNat = srcLen.toNat - 1 := by
  have hmtSame : b0.toNat / 32 = expectedMt.toNat := by
    have := congrArg BitVec.toNat hmteq; simpa [u8_bv64_div32 b0] using this
  have hai : b0.toNat % 32 < 24 := by simpa [bv64_and31_toNat b0] using haiLt
  exact ⟨hmtSame, hai, by rw [htk]; simp [cborDecodeHead, hai, hmtSame],
    (ProofKit.bv64_sub_of_le (b := 1#64) hspos).1⟩

private theorem bv64_sub_add1_eq {srcLen : BitVec 64} {k : Nat} (hle : 1 + k ≤ srcLen.toNat) :
    srcLen - (BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 1) + BitVec.ofNat 64 k) =
      BitVec.ofNat 64 (srcLen.toNat - (1 + k)) := by
  have h64 : 1 + k < 2 ^ 64 := lt_of_le_of_lt hle srcLen.isLt
  have hk64 : k < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h64
  have hs : 1#64 + BitVec.ofNat 64 k = BitVec.ofNat 64 (1 + k) := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_add, show (1#64).toNat = 1 from rfl, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hk64, Nat.mod_eq_of_lt h64])
  have hleBv : BitVec.ofNat 64 (1 + k) ≤ srcLen := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64]; exact hle
  rw [show BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 1) = 1#64 from rfl, hs]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le hleBv, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) srcLen.isLt)]

private theorem cborDecBytes_ext_ctx {b0 : UInt8} {rest src : List UInt8}
    {srcLen expectedMt : BitVec 64} {v : Nat} (hsLen : srcLen.toNat ≤ src.length)
    (htk : src.take srcLen.toNat = b0 :: rest) (hmtSame : b0.toNat / 32 = expectedMt.toNat)
    (hmtnf7 : (expectedMt.toNat == 7) = false) (hai : ¬ b0.toNat % 32 < 24)
    (hle27 : b0.toNat % 32 ≤ 27) (hrnlt : ¬ rest.length < cborArgBytes (b0.toNat % 32))
    (hvDef : v = decodeBeNat (rest.take (cborArgBytes (b0.toNat % 32))))
    (hnotlow : ¬ v < cborArgMin (b0.toNat % 32)) :
    cborDecodeHead (src.take srcLen.toNat) =
      some (expectedMt.toNat, v, (src.take srcLen.toNat).drop (1 + cborArgBytes (b0.toNat % 32))) ∧
    ((src.take srcLen.toNat).drop (1 + cborArgBytes (b0.toNat % 32))).length =
      srcLen.toNat - (1 + cborArgBytes (b0.toNat % 32)) := by
  have hdrop : rest.drop (cborArgBytes (b0.toNat % 32)) =
      (src.take srcLen.toNat).drop (1 + cborArgBytes (b0.toNat % 32)) := by
    have := congrArg (List.drop (cborArgBytes (b0.toNat % 32))) (congrArg (List.drop 1) htk)
    simpa [List.drop_drop, Nat.add_comm] using this.symm
  exact ⟨by rw [← hdrop, htk]; simp [cborDecodeHead, hai, hle27, hrnlt, hvDef ▸ hnotlow,
      hmtSame, hmtnf7, hvDef],
    by simp [List.length_take_of_le hsLen]⟩

private theorem cborDecBytes_ext_eq_val {srcLen : BitVec 64} {k v : Nat} (hvlt : v < 2 ^ 64)
    (hc : BitVec.ofNat 64 (srcLen.toNat - (1 + k)) = BitVec.ofNat 64 v) :
    srcLen.toNat - (1 + k) = v := by
  simpa [Nat.mod_eq_of_lt hvlt,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) srcLen.isLt)] using
    congrArg BitVec.toNat hc

private theorem cborDecBytes_seg_eq {src : List UInt8} {srcLen hlen val : Nat}
    (hsLen : srcLen ≤ src.length) (hle : hlen + val ≤ srcLen) (hv : val = srcLen - hlen) :
    (src.take srcLen).drop hlen = sliceRange src hlen (hlen + val) := by
  rw [← sliceRange_take_prefix src srcLen hlen (hlen + val) hle]; unfold sliceRange
  have hl : ((src.take srcLen).drop hlen).length = val := by
    simp [List.length_take_of_le hsLen, hv]
  rw [Nat.add_sub_cancel_left, ← hl, List.take_length]

theorem cborDecodeBytes_wp (Γ : Env) (hIsBm : Γ.Has "cbor_is_bytes_mt" cborIsBytesMtSpec)
    (hExtLen : Γ.Has "cbor_ext_len" cborExtLenSpec) (hReadBe : Γ.Has "cbor_read_be" cborReadBeSpec)
    (hExtMin : Γ.Has "cbor_ext_min" cborExtMinSpec)
    (hBytesCopy : Γ.Has "cbor_bytes_copy" cborBytesCopySpec) :
    ∀ xs m Q X, cborDecodeBytesSpec xs m Q X → Func.wp Γ cbor_decode_bytes_body xs m Q X := by
  rintro ⟨srcPtr, srcLen, dstPtr, dstCap, expectedMt, ⟨⟩⟩ mem Q X
    ⟨src, dst, R, hsLen, hsFit, hcap, hdstFit, hm, hQ⟩
  unfold Func.wp cbor_decode_bytes_body
  let failNone (h : cborDecodeBytes expectedMt.toNat (src.take srcLen.toNat) = none) :
      Q (0xffffffffffffffff#64, ()) mem :=
    hQ 0xffffffffffffffff#64 dst mem rfl (cborDecodeBytes_none_eq h) hm
  by_cases hmt : expectedMt = 2#64 ∨ expectedMt = 3#64
  · have hbm : (expectedMt == 2#64 || expectedMt == 3#64) = true := by
      rcases hmt with rfl | rfl <;> rfl
    have hmtn : expectedMt.toNat = 2 ∨ expectedMt.toNat = 3 := by rcases hmt with rfl | rfl <;> simp
    have hmtnf : (expectedMt.toNat != 2 && expectedMt.toNat != 3) = false := by
      rcases hmtn with h | h <;> simp [h]
    by_cases h0 : srcLen.toNat = 0
    · have hs0 : srcLen = 0#64 := BitVec.eq_of_toNat_eq (by simpa using h0)
      sym => fcall hIsBm; fsteps_nogrp; tactic =>
        exact failNone (by simp [h0, cborDecodeBytes, cborDecodeHead])
    · have hspos : 0 < srcLen.toNat := Nat.pos_of_ne_zero h0
      have hs0 : 0 < src.length := Nat.lt_of_lt_of_le hspos hsLen
      cases htk : src.take srcLen.toNat with
      | nil =>
          have htl := congrArg List.length htk
          rw [List.length_take_of_le hsLen] at htl; simp [htl] at hspos
      | cons b0 rest =>
          have hrl : rest.length = srcLen.toNat - 1 := by
            have := congrArg List.length htk
            simp only [List.length_take_of_le hsLen, List.length_cons] at this
            exact Nat.eq_sub_of_add_eq this.symm
          have hb0 : src[0]'hs0 = b0 := Option.some.inj (by
            have hg := congrArg (·[0]?) htk
            simpa [List.getElem?_eq_getElem hs0, List.getElem?_take, hspos] using hg)
          have haiEq := bv64_and31_toNat b0
          have hmtBv : BitVec.setWidth 64 b0.toBitVec >>> 5 = BitVec.ofNat 64 (b0.toNat / 32) :=
            BitVec.eq_of_toNat_eq (by
              have := b0.toNat_lt
              simp [u8_bv64_div32 b0, Nat.mod_eq_of_lt (by omega : b0.toNat / 32 < 2 ^ 64)])
          have hld0 : BitVec.ofInt 8 (Int.ofBytes (src.take 1)) = b0.toBitVec := by
            rw [ofInt_ofBytes_head src hs0, hb0]
          sym =>
            fcall hIsBm; fsteps_nogrp
            · tactic =>
                dsimp +zetaDelta only at hc; rw [hld0] at hc
                have hne : b0.toNat / 32 ≠ expectedMt.toNat := fun h =>
                  hc (by rw [hmtBv]; exact BitVec.eq_of_toNat_eq (by simp [h]))
                exact failNone (by rw [htk]; exact cborDecodeBytes_bad_mt hne)
            · tactic =>
                rename_i hmtEq haiLt
                dsimp +zetaDelta only at hmtEq haiLt hc; rw [hld0] at hmtEq haiLt hc
                obtain ⟨_, _, hdec, hsub⟩ :=
                  cborDecBytes_small_ctx htk hspos hmtEq haiLt
                have hne : srcLen.toNat - 1 ≠ b0.toNat % 32 := fun h =>
                  hc (BitVec.eq_of_toNat_eq (by simp [hsub, haiEq, h]))
                exact failNone (by unfold cborDecodeBytes; simp [hdec, hrl, hne, hmtnf])
            · tactic =>
                rename_i hmtEq haiLt hsubEq
                dsimp +zetaDelta only at hmtEq haiLt hsubEq hc; rw [hld0] at hmtEq haiLt hsubEq hc
                obtain ⟨hmtSame, hai, _, hsub⟩ :=
                  cborDecBytes_small_ctx htk hspos hmtEq haiLt
                have heq : srcLen.toNat - 1 = b0.toNat % 32 := by
                  have h1c := congrArg BitVec.toNat hsubEq
                  rw [show BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 1) = 1#64 from rfl] at h1c
                  simpa [hsub, haiEq] using h1c
                have hnc : ¬ rest.length ≤ dstCap.toNat := by
                  rw [hrl, heq, ← haiEq]; exact Nat.not_le_of_lt hc
                have hdec : cborDecodeHead (src.take srcLen.toNat) =
                    some (expectedMt.toNat, rest.length, rest) := by
                  rw [htk, hrl, heq]; simp [cborDecodeHead, hai, hmtSame]
                exact hQ 0xffffffffffffffff#64 dst mem rfl (cborDecodeBytes_cap_fail hdec hnc) hm
            · tactic =>
                rename_i hmtEq haiLt hsubEq
                dsimp +zetaDelta only at hmtEq haiLt hsubEq hc ⊢
                rw [hld0] at hmtEq haiLt hsubEq hc ⊢
                obtain ⟨_, _, hdec, hsub⟩ :=
                  cborDecBytes_small_ctx htk hspos hmtEq haiLt
                have heq : srcLen.toNat - 1 = b0.toNat % 32 := by
                  have h1c := congrArg BitVec.toNat hsubEq
                  rw [show BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 1) = 1#64 from rfl] at h1c
                  simpa [hsub, haiEq] using h1c
                have hcapOk : b0.toNat % 32 ≤ dstCap.toNat := haiEq ▸ Nat.le_of_not_lt hc
                have h1ai : 1 + b0.toNat % 32 ≤ srcLen.toNat := by
                  rw [← heq, Nat.add_sub_of_le hspos]; exact le_refl _
                have hseg := cborDecBytes_seg_eq hsLen h1ai heq.symm
                have hai64 : BitVec.setWidth 64 b0.toBitVec &&& 31#64 =
                    BitVec.ofNat 64 (b0.toNat % 32) :=
                  BitVec.eq_of_toNat_eq (by
                    simp [haiEq, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide))
                      (by decide : 32 < 2 ^ 64))])
                sym => fcall hBytesCopy; fsteps; tactic =>
                  rename_i rc dst' m' hdl hcopy
                  rw [hai64, show (1#64).toNat = 1 from rfl, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide))
                      (by decide : 32 < 2 ^ 64)),
                    (bv64_ofNat_toNat expectedMt).symm] at hcopy
                  exact hQ rc dst' m' hdl (cborDecodeBytes_copy_match hmtn hsLen
                    (by rw [show (src.take srcLen.toNat).drop 1 = rest by rw [htk]; rfl]
                        exact hdec)
                    hseg heq.symm hcapOk hcopy) (by fperm hm)
            · tactic =>
                rename_i hmtEq
                dsimp +zetaDelta only at hmtEq hc ⊢; rw [hld0] at hmtEq hc ⊢
                have hmtSame : b0.toNat / 32 = expectedMt.toNat := by
                  have hmc := congrArg BitVec.toNat hmtEq
                  rwa [show (OfNat.ofNat 5 : Nat) = 5 from rfl, u8_bv64_div32 b0] at hmc
                have hai : ¬ b0.toNat % 32 < 24 :=
                  haiEq ▸ (by assumption : ¬ (BitVec.setWidth 64 _ &&& 31#64).toNat < _)
                have hm7f : (b0.toNat / 32 == 7) = false :=
                  beq_false_of_ne (by rw [hmtSame]; rcases hmtn with he | he <;> rw [he] <;> decide)
                sym =>
                  fcall hExtLen; fsteps_nogrp
                  · tactic =>
                      have h27 := cborExtLen_eq0_gt27 b0 hai hc
                      exact failNone (by
                        rw [htk]; simp [cborDecodeBytes, cborDecodeHead, hai, h27, hmtnf])
                  · tactic =>
                      rcases cborExtLen_ne0_bounds b0 hai (by assumption) with
                        ⟨hge24, hle27, _, _, _⟩
                      have hc2 := bv64_extLen_lt_elim b0 hge24 hle27 hc
                      rw [show OfNat.ofNat 1 = 1 from rfl,
                        ProofKit.raw_sub64_mod_eq hspos srcLen.isLt, ← hrl] at hc2
                      exact failNone (by
                        rw [htk]; simp [cborDecodeBytes, cborDecodeHead, hai, hle27, hc2,
                          hmtnf, hm7f])
                  · tactic =>
                      rcases cborExtLen_ne0_bounds b0 hai (by assumption) with
                        ⟨hge24, hle27, hkpos, hk8, hamin⟩
                      have hc2 := bv64_extLen_not_lt_elim b0 hge24 hle27 hc
                      rw [show OfNat.ofNat 1 = 1 from rfl,
                        ProofKit.raw_sub64_mod_eq hspos srcLen.isLt, ← hrl] at hc2
                      have hrnlt : ¬ rest.length < cborArgBytes (b0.toNat % 32) := hc2
                      have h1k : 1 + cborArgBytes (b0.toNat % 32) ≤ srcLen.toNat := by omega
                      have hsl : sliceRange src 1 (1 + cborArgBytes (b0.toNat % 32)) =
                          rest.take (cborArgBytes (b0.toNat % 32)) := by
                        simpa [htk] using sliceRange_1_drop src srcLen.toNat
                          (cborArgBytes (b0.toNat % 32)) hsLen
                          (by rw [← hrl]; exact Nat.le_of_not_lt hrnlt)
                      let v := decodeBeNat (rest.take (cborArgBytes (b0.toNat % 32)))
                      have hvlt : v < 2 ^ 64 := decodeBeNat_lt_u64 (by simp; omega)
                      have hmtNe7 : b0.toNat / 32 ≠ 7 := by rcases hmtn with he | he <;> omega
                      have hmtnf7 : (expectedMt.toNat == 7) = false := by
                        rcases hmtn with he | he <;> simp [he]
                      have h1m : (OfNat.ofNat 1 : Nat) % 2 ^ 64 = 1 := rfl
                      have hk64m : cborArgBytes (b0.toNat % 32) % 2 ^ 64 =
                          cborArgBytes (b0.toNat % 32) :=
                        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hk8 (by decide))
                      have hvEq : decodeBeNat (sliceRange src 1
                          (1 + cborArgBytes (b0.toNat % 32))) = v := by simp [hsl, v]
                      have hsubBv := bv64_sub_add1_eq (srcLen := srcLen)
                        (k := cborArgBytes (b0.toNat % 32)) h1k
                      have hkAdd : (1#64 + BitVec.ofNat 64
                          (cborArgBytes (b0.toNat % 32))).toNat =
                          1 + cborArgBytes (b0.toNat % 32) := by
                        simpa using (ProofKit.bv64_add_const_of_le (a := 1#64) h1k srcLen.isLt).1
                      have hkBv := bv64_extLen_ofNat b0 hge24 hle27
                      have hMinBv := bv64_extMin_ofNat b0 hmtNe7 hge24 hle27
                      sym =>
                        fcall hReadBe; fcall hExtMin; fsteps_nogrp
                        · tactic =>
                            rw [hkBv, hMinBv] at hc
                            simp only [BitVec.toNat_ofNat, hk64m, h1m, hvEq,
                              Nat.mod_eq_of_lt hvlt, Nat.mod_eq_of_lt hamin] at hc
                            exact failNone (by rw [htk]; simp [cborDecodeBytes, cborDecodeHead,
                              hai, hle27, hrnlt, hc, hmtnf, hm7f, v])
                        · tactic =>
                            rename_i hcMin
                            simp only [hkBv, hMinBv, h1m, BitVec.toNat_ofNat, hk64m, hvEq,
                              Nat.mod_eq_of_lt hvlt, Nat.mod_eq_of_lt hamin, hsubBv] at hcMin hc
                            obtain ⟨hdec, hremLen⟩ :=
                              cborDecBytes_ext_ctx (v := v) hsLen htk hmtSame hmtnf7 hai hle27
                                hrnlt rfl hcMin
                            have hne : srcLen.toNat - (1 + cborArgBytes (b0.toNat % 32)) ≠ v :=
                              fun h => hc (BitVec.eq_of_toNat_eq (by
                                simp [h, Nat.mod_eq_of_lt hvlt]))
                            exact failNone (by
                              unfold cborDecodeBytes; simp [hdec, hremLen, hne, hmtnf])
                        · tactic =>
                            rename_i hcMin hcEq
                            simp only [hkBv, hMinBv, h1m, BitVec.toNat_ofNat, hk64m, hvEq,
                              Nat.mod_eq_of_lt hvlt, Nat.mod_eq_of_lt hamin, hsubBv]
                              at hcMin hcEq hc
                            obtain ⟨hdec, hremLen⟩ :=
                              cborDecBytes_ext_ctx (v := v) hsLen htk hmtSame hmtnf7 hai hle27
                                hrnlt rfl hcMin
                            have heq := cborDecBytes_ext_eq_val hvlt hcEq
                            rw [← heq, ← hremLen] at hdec
                            exact hQ 0xffffffffffffffff#64 dst mem rfl (cborDecodeBytes_cap_fail
                              hdec (Nat.not_le_of_lt (hremLen.symm ▸ heq.symm ▸ hc))) hm
                        · tactic =>
                            rename_i hcMin hcEq
                            simp only [hkBv, hMinBv, h1m, BitVec.toNat_ofNat, hk64m, hvEq,
                              Nat.mod_eq_of_lt hvlt, Nat.mod_eq_of_lt hamin, hsubBv]
                              at hcMin hcEq hc
                            obtain ⟨hdec, _⟩ :=
                              cborDecBytes_ext_ctx (v := v) hsLen htk hmtSame hmtnf7 hai hle27
                                hrnlt rfl hcMin
                            have heq := cborDecBytes_ext_eq_val hvlt hcEq
                            have hcapOk := Nat.le_of_not_lt hc
                            have hseg := cborDecBytes_seg_eq hsLen
                              (by rw [← heq, Nat.add_sub_cancel' h1k]; exact le_refl _) heq.symm
                            sym => fcall hBytesCopy; fsteps_nogrp; tactic =>
                              rename_i rc dst' m' hdl hcopy
                              simp only [hkBv, hkAdd, BitVec.toNat_ofNat, hk64m, hvEq,
                                Nat.mod_eq_of_lt hvlt] at hcopy
                              rw [(bv64_ofNat_toNat expectedMt).symm] at hcopy
                              exact hQ rc dst' m' hdl
                                (cborDecodeBytes_copy_match hmtn hsLen hdec hseg heq.symm hcapOk
                                  hcopy)
                                (by fperm hm)
  · have hbm : (expectedMt == 2#64 || expectedMt == 3#64) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨fun he => hmt (Or.inl he), fun he => hmt (Or.inr he)⟩
    have hbad : expectedMt.toNat ≠ 2 ∧ expectedMt.toNat ≠ 3 :=
      ⟨fun h => hmt (Or.inl (BitVec.eq_of_toNat_eq (by simpa using h))),
       fun h => hmt (Or.inr (BitVec.eq_of_toNat_eq (by simpa using h)))⟩
    sym => fcall hIsBm; fsteps_nogrp; tactic =>
      exact failNone (by simp [cborDecodeBytes, hbad.1, hbad.2])

private theorem cborStack_lin_idx {n maxDepth : Nat} (hle : n + 1 ≤ maxDepth)
    (hmd : 5 * maxDepth ≤ 2 ^ 61) (k : Nat) (hk : k < 5) :
    (((BitVec.ofNat 64 (5 * n) + BitVec.ofNat 64 k) * 8#64).toNat / 8 = 5 * n + k) ∧
    ((5 * n + k) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8 = 5 * n + k) := by
  have hlt61 : 5 * n + k < 2 ^ 61 := by omega
  have h5n := bv64_ofNat_toNat_of_lt (k := 5 * n) (by omega)
  refine ⟨?_, raw_add_mul8_div8 hlt61⟩
  have h1 := bv64_add_ofNat_mul8_div8 (x := BitVec.ofNat 64 (5 * n)) (k := k)
    (by rw [h5n]; exact hlt61)
  rwa [h5n] at h1

private theorem list_getElem_congr_idx {α : Type _} {xs : List α} {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) (h : i = j) : xs[i]'hi = xs[j]'hj := by
  subst h; rfl

private theorem list_set_congr_idx {α : Type _} {xs : List α} {i j : Nat} {v : α} (h : i = j) :
    xs.set i v = xs.set j v := by subst h; rfl

private theorem bv64_ofNat_sub1 {n : Nat} (hn1 : 1 < n) (hn64 : n < 2 ^ 64) :
    BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n - 1) := by
  have hn' : (BitVec.ofNat 64 n).toNat = n := bv64_ofNat_toNat_of_lt hn64
  apply BitVec.eq_of_toNat_eq
  rw [bv64_sub_toNat (by rw [hn']; exact Nat.le_of_lt hn1), hn',
    show (1#64).toNat = 1 from rfl, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hn64)]

private theorem cborStack_keep_word {maxDepth srcLen : Nat} {fr : CborFrame}
    {rest : List CborFrame} {ws ws' : List (BitVec 64)}
    (hm : CborStackMem maxDepth srcLen (fr :: rest) ws) (k : Nat) (hk : k < 5)
    (hws' : ws'.length = ws.length)
    (hget : ws'[5 * rest.length + k]'(by
      rw [hws', hm.2.1]; have h1 := hm.1; simp only [List.length_cons] at h1; omega) =
      ws[5 * rest.length + k]'(by
        rw [hm.2.1]; have h1 := hm.1; simp only [List.length_cons] at h1; omega)) :
    ws'[5 * rest.length + k]'(by
      rw [hws', hm.2.1]; have h1 := hm.1; simp only [List.length_cons] at h1; omega) =
      (cborFrameWords fr)[k]'(by simp [cborFrameWords, hk]) :=
  hget.trans (CborStackMem_head_word hm k hk)

private theorem cborStack_keep_set3 {maxDepth srcLen : Nat} {fr : CborFrame}
    {rest : List CborFrame} {ws : List (BitVec 64)}
    (hm : CborStackMem maxDepth srcLen (fr :: rest) ws)
    (i0 i1 i2 k : Nat) {v0 v1 v2 : BitVec 64} (hk : k < 5)
    (hne : k ≠ i0 ∧ k ≠ i1 ∧ k ≠ i2) :
    (((ws.set (5 * rest.length + i0) v0).set (5 * rest.length + i1) v1).set
      (5 * rest.length + i2) v2)[5 * rest.length + k]'(by
      simp only [List.length_set, hm.2.1]
      have h1 := hm.1; simp only [List.length_cons] at h1; omega) =
      (cborFrameWords fr)[k]'(by simp [cborFrameWords, hk]) :=
  cborStack_keep_word hm k hk (by simp) (by
    rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
      List.getElem_set_ne (by omega)])

private theorem cborStack_keep_set1 {maxDepth srcLen : Nat} {fr : CborFrame}
    {rest : List CborFrame} {ws : List (BitVec 64)}
    (hm : CborStackMem maxDepth srcLen (fr :: rest) ws)
    (i0 k : Nat) {v0 : BitVec 64} (hk : k < 5) (hne : k ≠ i0) :
    (ws.set (5 * rest.length + i0) v0)[5 * rest.length + k]'(by
      simp only [List.length_set, hm.2.1]
      have h1 := hm.1; simp only [List.length_cons] at h1; omega) =
      (cborFrameWords fr)[k]'(by simp [cborFrameWords, hk]) :=
  cborStack_keep_word hm k hk (by simp) (by rw [List.getElem_set_ne (by omega)])

private theorem cborPopFrames_set_mapVal {maxDepth srcLen pos : Nat} {fr : CborFrame}
    {rest : List CborFrame} {ws w3 : List (BitVec 64)}
    (hm : CborStackMem maxDepth srcLen (fr :: rest) ws)
    (hw : w3 = ((ws.set (5 * rest.length + 0) 3#64).set (5 * rest.length + 2)
      (BitVec.ofNat 64 fr.curStart)).set (5 * rest.length + 3) (BitVec.ofNat 64 pos))
    (hpos : pos ≤ srcLen) (hpos64 : pos < 2 ^ 64) (hcpos : fr.curStart ≤ pos) :
    w3.length = ws.length ∧
    CborStackMem maxDepth srcLen (⟨cborFrmMapVal, fr.rem, fr.curStart, pos, fr.curStart⟩ :: rest)
        w3 := by
  subst hw; have h1 : rest.length + 1 ≤ maxDepth := by simpa using hm.1
  have hws := hm.2.1; have hlt : 5 * rest.length + 4 < ws.length := by omega
  have hfb := hm.2.2.1 fr (by simp)
  refine ⟨by simp, CborStackMem_set_frame
    (fr' := ⟨cborFrmMapVal, fr.rem, fr.curStart, pos, fr.curStart⟩) hm (by simp [hws])
    (by iterate 3 rw [list_set_take_lt _ _ _ _ (by omega)])
    (by rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
          List.getElem_set_self]; rfl)
    (cborStack_keep_set3 hm 0 2 3 1 (by decide) (by decide))
    (by rw [List.getElem_set_ne (by omega), List.getElem_set_self])
    (by rw [List.getElem_set_self])
    (cborStack_keep_set3 hm 0 2 3 4 (by decide) (by decide))
    ⟨by change cborFrmMapVal ≤ 3; decide, hfb.2.1, hcpos, hpos, hpos64,
      hfb.2.2.2.2.2.1, hfb.2.2.2.2.2.2⟩⟩

private theorem cborPopFrames_set_arr {maxDepth srcLen : Nat} {fr : CborFrame}
    {rest : List CborFrame} {ws w0 : List (BitVec 64)}
    (hm : CborStackMem maxDepth srcLen (fr :: rest) ws)
    (hw : w0 = ws.set (5 * rest.length + 1) (BitVec.ofNat 64 (fr.rem - 1))) :
    w0.length = ws.length ∧
      CborStackMem maxDepth srcLen ({ fr with rem := fr.rem - 1 } :: rest) w0 := by
  subst hw; have h1 : rest.length + 1 ≤ maxDepth := by simpa using hm.1
  have hws := hm.2.1; have hlt : 5 * rest.length + 4 < ws.length := by omega
  have hfb := hm.2.2.1 fr (by simp)
  refine ⟨by simp, CborStackMem_set_frame (fr' := { fr with rem := fr.rem - 1 }) hm (by simp [hws])
    (list_set_take_lt _ _ _ _ (by omega))
    (cborStack_keep_set1 hm 1 0 (by decide) (by decide))
    (by rw [List.getElem_set_self])
    (cborStack_keep_set1 hm 1 2 (by decide) (by decide))
    (cborStack_keep_set1 hm 1 3 (by decide) (by decide))
    (cborStack_keep_set1 hm 1 4 (by decide) (by decide))
    ⟨hfb.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hfb.2.1, hfb.2.2.1, hfb.2.2.2.1,
      hfb.2.2.2.2.1, hfb.2.2.2.2.2.1, hfb.2.2.2.2.2.2⟩⟩

private theorem cborPopFrames_set_mapKeyNext {maxDepth srcLen pos : Nat} {fr : CborFrame}
    {rest : List CborFrame} {ws w2 : List (BitVec 64)}
    (hm : CborStackMem maxDepth srcLen (fr :: rest) ws)
    (hw : w2 = ((ws.set (5 * rest.length + 0) 2#64).set (5 * rest.length + 1)
      (BitVec.ofNat 64 (fr.rem - 1))).set (5 * rest.length + 4) (BitVec.ofNat 64 pos))
    (hpos : pos ≤ srcLen) (hpos64 : pos < 2 ^ 64) :
    w2.length = ws.length ∧ CborStackMem maxDepth srcLen
      (⟨cborFrmMapKeyNext, fr.rem - 1, fr.prevStart, fr.prevEnd, pos⟩ :: rest) w2 := by
  subst hw; have h1 : rest.length + 1 ≤ maxDepth := by simpa using hm.1
  have hws := hm.2.1; have hlt : 5 * rest.length + 4 < ws.length := by omega
  have hfb := hm.2.2.1 fr (by simp)
  refine ⟨by simp, CborStackMem_set_frame
    (fr' := ⟨cborFrmMapKeyNext, fr.rem - 1, fr.prevStart, fr.prevEnd, pos⟩) hm (by simp [hws])
    (by iterate 3 rw [list_set_take_lt _ _ _ _ (by omega)])
    (by rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
          List.getElem_set_self]; rfl)
    (by rw [List.getElem_set_ne (by omega), List.getElem_set_self])
    (cborStack_keep_set3 hm 0 1 4 2 (by decide) (by decide))
    (cborStack_keep_set3 hm 0 1 4 3 (by decide) (by decide))
    (by rw [List.getElem_set_self])
    ⟨by change cborFrmMapKeyNext ≤ 3; decide,
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) hfb.2.1, hfb.2.2.1, hfb.2.2.2.1,
      hfb.2.2.2.2.1, hpos, hpos64⟩⟩

private theorem cborStack_idx_lt {maxDepth srcLen : Nat} {fr : CborFrame} {rest : List CborFrame}
    {ws : List (BitVec 64)} (hm : CborStackMem maxDepth srcLen (fr :: rest) ws)
    (hm5 : 5 * maxDepth ≤ 2 ^ 61) (k : Nat) (hk : k < 5) :
    (5 * rest.length + k) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8 < ws.length := by
  have hle : rest.length + 1 ≤ maxDepth := by simpa using hm.1
  rw [(cborStack_lin_idx hle hm5 k hk).2, hm.2.1]; omega

private theorem cborStack_slot {maxDepth srcLen : Nat} {fr : CborFrame} {rest : List CborFrame}
    {ws : List (BitVec 64)} (hm : CborStackMem maxDepth srcLen (fr :: rest) ws)
    (hm5 : 5 * maxDepth ≤ 2 ^ 61) (k : Nat) (hk : k < 5) :
    ws[(5 * rest.length + k) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(
      cborStack_idx_lt hm hm5 k hk) = (cborFrameWords fr)[k]'(by simp [cborFrameWords, hk]) := by
  have hle : rest.length + 1 ≤ maxDepth := by simpa using hm.1
  exact (list_getElem_congr_idx _ (by rw [hm.2.1]; omega)
    (cborStack_lin_idx hle hm5 k hk).2).trans (CborStackMem_head_word hm k hk)

private theorem cborStack_kind_eq {maxDepth srcLen : Nat} (k : Nat) {fr : CborFrame}
    {rest : List CborFrame} {ws : List (BitVec 64)}
    (hm : CborStackMem maxDepth srcLen (fr :: rest) ws) (hm5 : 5 * maxDepth ≤ 2 ^ 61)
    (hk64 : k < 2 ^ 64)
    (heq : ws[(5 * rest.length + 0) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(
      cborStack_idx_lt hm hm5 0 (by decide)) = BitVec.ofNat 64 k) : fr.kind = k := by
  have hfb := hm.2.2.1 fr (by simp); have hs := cborStack_slot hm hm5 0 (by decide)
  rw [hs] at heq; simp only [cborFrameWords, List.getElem_cons_zero] at heq
  simpa [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hfb.1 (by decide : 3 < 2 ^ 64)),
    Nat.mod_eq_of_lt hk64] using congrArg BitVec.toNat heq

private theorem cborStack_kind_ne {maxDepth srcLen : Nat} (k : Nat) {fr : CborFrame}
    {rest : List CborFrame} {ws : List (BitVec 64)}
    (hm : CborStackMem maxDepth srcLen (fr :: rest) ws) (hm5 : 5 * maxDepth ≤ 2 ^ 61)
    (hne : ¬ ws[(5 * rest.length + 0) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(
      cborStack_idx_lt hm hm5 0 (by decide)) = BitVec.ofNat 64 k) : fr.kind ≠ k := fun h => by
  have hs := cborStack_slot hm hm5 0 (by decide)
  simp only [cborFrameWords, List.getElem_cons_zero] at hs
  exact hne (hs.trans (congrArg (BitVec.ofNat 64) h))

private theorem cborStack_rem_at {maxDepth srcLen : Nat} {fr : CborFrame} {rest : List CborFrame}
    {ws : List (BitVec 64)} (hm : CborStackMem maxDepth srcLen (fr :: rest) ws)
    (hm5 : 5 * maxDepth ≤ 2 ^ 61) :
    (ws[(5 * rest.length + 1) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(
      cborStack_idx_lt hm hm5 1 (by decide))).toNat = fr.rem := by
  have hfb := hm.2.2.1 fr (by simp); have hs := cborStack_slot hm hm5 1 (by decide)
  simp only [cborFrameWords, List.getElem_cons_succ, List.getElem_cons_zero] at hs
  rw [hs, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfb.2.1]

private theorem cborStack_word_get {maxDepth srcLen : Nat} {fr : CborFrame} {rest : List CborFrame}
    {ws : List (BitVec 64)} (hm : CborStackMem maxDepth srcLen (fr :: rest) ws)
    (hle : rest.length + 1 ≤ maxDepth) (hm5 : 5 * maxDepth ≤ 2 ^ 61) (k : Nat) (hk : k < 5)
    (kbv val : BitVec 64) (hkbv : kbv = BitVec.ofNat 64 k)
    (hval : (cborFrameWords fr)[k]'(by dsimp [cborFrameWords]; simp [hk]) = val := by
      simp [cborFrameWords]) :
    ws[((BitVec.ofNat 64 (5 * rest.length) + kbv) * 8#64).toNat / 8]'(by
      subst hkbv; rw [(cborStack_lin_idx hle hm5 k hk).1, hm.2.1]; omega) = val := by
  subst hkbv hval
  exact (list_getElem_congr_idx _ (by rw [hm.2.1]; omega)
    (cborStack_lin_idx hle hm5 k hk).1).trans (CborStackMem_head_word hm k hk)

private theorem cborPop_cons_facts {src : List UInt8} {maxDepth srcLen pos : Nat} {fr : CborFrame}
    {rest stk : List CborFrame} {ws : List (BitVec 64)} {spCur : BitVec 64}
    (hsLen : srcLen ≤ src.length) (hposLe : pos ≤ srcLen) (hsp1 : spCur.toNat = rest.length + 1)
    (hmCur : CborStackMem maxDepth srcLen (fr :: rest) ws) (hcfr : fr.curStart ≤ pos)
    (hpopEq : cborPopFrames src pos (fr :: rest) = cborPopFrames src pos stk) :
    (spCur - 1#64).toNat = rest.length ∧ (spCur - 1#64).toNat < spCur.toNat ∧
    (spCur - 1#64) * 5#64 = BitVec.ofNat 64 (5 * rest.length) ∧
    (fr.kind = 0 → 1 < fr.rem →
      cborPopFrames src pos stk = some ({ fr with rem := fr.rem - 1 } :: rest)) ∧
    (fr.kind = 0 → ¬ 1 < fr.rem → cborPopFrames src pos rest = cborPopFrames src pos stk) ∧
    (fr.kind = 1 → cborPopFrames src pos stk =
      some (⟨cborFrmMapVal, fr.rem, fr.curStart, pos, fr.curStart⟩ :: rest)) ∧
    ((BitVec.ofNat 64 fr.prevStart).toNat = fr.prevStart ∧
     (BitVec.ofNat 64 fr.prevEnd).toNat = fr.prevEnd ∧
     (BitVec.ofNat 64 fr.curStart).toNat = fr.curStart ∧
     (BitVec.ofNat 64 fr.prevStart).toNat ≤ (BitVec.ofNat 64 fr.prevEnd).toNat ∧
     (BitVec.ofNat 64 fr.prevEnd).toNat ≤ src.length ∧
     (BitVec.ofNat 64 fr.curStart).toNat ≤ pos ∧ pos ≤ src.length) ∧
    (fr.kind = 2 →
      cborLexLt (sliceRange src fr.prevStart fr.prevEnd) (sliceRange src fr.curStart pos) = true →
      cborPopFrames src pos stk =
        some (⟨cborFrmMapVal, fr.rem, fr.curStart, pos, fr.curStart⟩ :: rest)) ∧
    (fr.kind = 2 →
      cborLexLt (sliceRange src fr.prevStart fr.prevEnd) (sliceRange src fr.curStart pos) = false →
      cborPopFrames src pos stk = none) ∧
    (fr.kind ≠ 0 → fr.kind ≠ 1 → fr.kind ≠ 2 → 1 < fr.rem → cborPopFrames src pos stk =
      some (⟨cborFrmMapKeyNext, fr.rem - 1, fr.prevStart, fr.prevEnd, pos⟩ :: rest)) ∧
    (fr.kind ≠ 0 → fr.kind ≠ 1 → fr.kind ≠ 2 → ¬ 1 < fr.rem →
      cborPopFrames src pos rest = cborPopFrames src pos stk) := by
  have hfb := hmCur.2.2.1 fr (by simp)
  have hsub : (spCur - 1#64).toNat = rest.length := by
    rw [bv64_sub_toNat (by rw [hsp1]; exact Nat.le_add_left 1 _), hsp1]; rfl
  have hidxBv : (spCur - 1#64) * 5#64 = BitVec.ofNat 64 (5 * rest.length) := BitVec.eq_of_toNat_eq
    (by rw [BitVec.toNat_mul, hsub, show (5#64).toNat = 5 from rfl, BitVec.toNat_ofNat,
          Nat.mul_comm])
  have hpeEq := bv64_ofNat_toNat_of_lt hfb.2.2.2.2.1
  have hpsEq := bv64_ofNat_toNat_of_lt (Nat.lt_of_le_of_lt hfb.2.2.1 hfb.2.2.2.2.1)
  have hcsEq := bv64_ofNat_toNat_of_lt hfb.2.2.2.2.2.2
  refine ⟨hsub, by rw [hsub, hsp1]; exact Nat.lt_succ_self _, hidxBv,
    fun hk0 hr1 => by
      rw [← hpopEq]; unfold cborPopFrames; simp [hk0, cborFrmArr, Nat.not_le_of_lt hr1],
    fun hk0 hnr1 => by
      rw [← hpopEq]; conv => rhs; rw [cborPopFrames]; simp [hk0, cborFrmArr, Nat.le_of_not_lt hnr1],
    fun hk1 => by rw [← hpopEq]; unfold cborPopFrames; simp [hk1, cborFrmArr, cborFrmMapKeyFirst],
    ⟨hpsEq, hpeEq, hcsEq, by rw [hpsEq, hpeEq]; exact hfb.2.2.1,
     by rw [hpeEq]; exact Nat.le_trans hfb.2.2.2.1 hsLen,
     by rw [hcsEq]; exact hcfr, Nat.le_trans hposLe hsLen⟩,
    fun hk2 hltB => by
      rw [← hpopEq]; unfold cborPopFrames
      simp [hk2, cborFrmArr, cborFrmMapKeyFirst, cborFrmMapKeyNext, hltB],
    fun hk2 hltF => by
      rw [← hpopEq]; unfold cborPopFrames
      simp [hk2, cborFrmArr, cborFrmMapKeyFirst, cborFrmMapKeyNext, hltF],
    fun h0 h1 h2 hr1 => by
      rw [← hpopEq]; unfold cborPopFrames
      simp [cborFrmArr, cborFrmMapKeyFirst, cborFrmMapKeyNext, h0, h1, h2, Nat.not_le_of_lt hr1],
    fun h0 h1 h2 hnr1 => by
      rw [← hpopEq]; conv => rhs; rw [cborPopFrames]
      simp [cborFrmArr, cborFrmMapKeyFirst, cborFrmMapKeyNext, h0, h1, h2, Nat.le_of_not_lt hnr1]⟩

theorem cborPopFrames_wp (Γ : Env) (hLexLt : Γ.Has "cbor_lex_lt" cborLexLtSpec) :
    ∀ xs m Q X, cborPopFramesSpec xs m Q X → Func.wp Γ cbor_pop_frames_body xs m Q X := by
  rintro ⟨srcPtr, pos, workPtr, sp, ⟨⟩⟩ mem Q X
    ⟨src, ws, stk, maxDepth, srcLen, R, hposLe, hsLen, hsFit, hm5, hsp, hmStk, hcs, hm, hQ⟩
  unfold Func.wp cbor_pop_frames_body
  sym =>
    fsteps_nogrp
    tactic =>
      refine wp_loop_inv (ts := [i64]) (fun (spCur, ()) m => ∃ stkCur : List CborFrame, m = mem ∧
        spCur.toNat = stkCur.length ∧ CborStackMem maxDepth srcLen stkCur ws ∧
        (∀ fr ∈ stkCur, fr.curStart ≤ pos.toNat) ∧
        cborPopFrames src pos.toNat stkCur = cborPopFrames src pos.toNat stk)
        (fun (spCur, ()) _ => spCur.toNat)
        (fun _ _ => ?_) (fun _ ⟨spCur, ⟨⟩⟩ m hi _ => ?_)
      · sym => fsteps; tactic => exact ⟨stk, rfl, hsp, hmStk, hcs, rfl⟩
      · rcases hi with ⟨stkCur, rfl, hspCur, hmCur, hcsCur, hpopEq⟩
        by_cases hsp0 : spCur = 0#64
        · have hnil : stkCur = [] := List.length_eq_zero_iff.mp (by rw [← hspCur, hsp0]; rfl)
          subst hsp0 hnil
          have hmNil : CborStackMem maxDepth srcLen [] ws :=
            ⟨Nat.zero_le _, hmCur.2.1, (fun _ h => by cases h), by simp⟩
          have hpop : cborPopFrames src pos.toNat stk = some [] := by rw [← hpopEq]; rfl
          sym => fsteps_nogrp; tactic =>
            exact hQ 0#64 ws _ rfl
              (by simp only [hpop]; exact ⟨rfl, hmNil, fun _ h => by cases h⟩) hm
        · cases hstk : stkCur with
          | nil =>
              rw [hstk] at hspCur; simp at hspCur
              exact absurd (BitVec.eq_of_toNat_eq hspCur) hsp0
          | cons fr rest =>
              subst hstk
              have hsp1 : spCur.toNat = rest.length + 1 := by simp [hspCur]
              have hle : rest.length + 1 ≤ maxDepth := by simpa using hmCur.1
              have hws := hmCur.2.1; have hfb := hmCur.2.2.1 fr (by simp)
              have hcfr : fr.curStart ≤ pos.toNat := hcsCur fr (by simp)
              have hrestCs : ∀ f ∈ rest, f.curStart ≤ pos.toNat :=
                fun f hf => hcsCur f (by simp [hf])
              obtain ⟨hsub, hdecSp, hidxBv, hArrDec, hArrDrop, hMk1, hLexB,
                hMk2T, hMk2F, hMvDec, hMvDrop⟩ :=
                cborPop_cons_facts hsLen hposLe hsp1 hmCur hcfr hpopEq
              have j_of := fun k hk => (cborStack_lin_idx hle hm5 k hk).1
              have retTop (fr' : CborFrame) (hcs' : fr'.curStart ≤ pos.toNat)
                  (w' : List (BitVec 64)) (m' : Mem 64)
                  (hw : w'.length = ws.length ∧ CborStackMem maxDepth srcLen (fr' :: rest) w')
                  (hp : cborPopFrames src pos.toNat stk = some (fr' :: rest))
                  (hm' : (bytes srcPtr src ⋆ array64 workPtr w' ⋆ R) m') : Q (spCur, ()) m' := by
                refine hQ spCur w' m' hw.1 ?_ hm'; simp only [hp]
                refine ⟨by rw [List.length_cons, ← hsp1, bv64_ofNat_toNat], hw.2, fun f hf => ?_⟩
                rcases List.mem_cons.mp hf with rfl | hr; exact hcs'; exact hrestCs f hr
              have retMapVal (m2 : Mem 64) (w2 : List (BitVec 64))
                  (hw2' : w2 = ((ws.set (5 * rest.length + 0) 3#64).set (5 * rest.length + 2)
                    (BitVec.ofNat 64 fr.curStart)).set (5 * rest.length + 3)
                    (BitVec.ofNat 64 pos.toNat))
                  (hpop : cborPopFrames src pos.toNat stk =
                    some (⟨cborFrmMapVal, fr.rem, fr.curStart, pos.toNat, fr.curStart⟩ :: rest))
                  (hm2 : (bytes srcPtr src ⋆ (array64 workPtr w2 ⋆ R)) m2) : Q (spCur, ()) m2 :=
                retTop ⟨cborFrmMapVal, fr.rem, fr.curStart, pos.toNat, fr.curStart⟩ hcfr w2 m2
                  (cborPopFrames_set_mapVal hmCur hw2' hposLe pos.isLt hcfr) hpop
                  (by fperm hm2)
              have hremAt := cborStack_rem_at hmCur hm5
              have h1mod : OfNat.ofNat 1 % 2 ^ 64 = 1 := rfl
              have hlinLt (k : Nat) (kbv : BitVec 64) (hk : k < 5)
                  (heq : kbv = BitVec.ofNat 64 k) :
                  ((BitVec.ofNat 64 (5 * rest.length) + kbv) * 8#64).toNat / 8 < ws.length := by
                subst heq; rw [j_of k hk, hws]
                exact Nat.lt_of_lt_of_le (by omega) (Nat.mul_le_mul_left 5 hle)
              have hl0 := hlinLt 0 0#64 (by decide) rfl; have hl1 := hlinLt 1 1#64 (by decide) rfl
              have hl2 := hlinLt 2 2#64 (by decide) rfl; have hl3 := hlinLt 3 3#64 (by decide) rfl
              have hl4 := hlinLt 4 4#64 (by decide) rfl
              have hr0 := cborStack_idx_lt hmCur hm5 0 (by decide)
              have hr1 := cborStack_idx_lt hmCur hm5 1 (by decide)
              sym =>
                fstep; fstep; fstep; fstep; fstep; fstep; fstep; ftactic => rw [hidxBv]
                fsteps_nogrp; fstep; fsteps_nogrp
                · tactic =>
                    have hk0 := cborStack_kind_eq 0 hmCur hm5 (by decide) (by assumption)
                    rw [hremAt, h1mod] at hc
                    rename_i _ m0 w0 w0h _ hm0
                    have hs1 := cborStack_word_get hmCur hle hm5 1 (by decide)
                      1#64 (BitVec.ofNat 64 fr.rem) rfl
                    exact retTop { fr with rem := fr.rem - 1 } hcfr w0 m0
                      (cborPopFrames_set_arr hmCur (by
                        rw [w0h, hs1, list_set_congr_idx (j_of 1 (by decide)),
                          bv64_ofNat_sub1 hc hfb.2.1]))
                      (hArrDec hk0 hc) (by fperm hm0)
                · tactic => exact hdecSp
                · tactic =>
                    have hk0 := cborStack_kind_eq 0 hmCur hm5 (by decide) (by assumption)
                    rw [hremAt, h1mod] at hc
                    exact ⟨rest, rfl, hsub, CborStackMem_pop_drop hmCur, hrestCs, hArrDrop hk0 hc⟩
                · tactic =>
                    have hk1 := cborStack_kind_eq 1 hmCur hm5 (by decide) (by assumption)
                    rename_i _ _ w0 w0h _ _ _ w1 w1h _ _ m2 w2 w2h _ hm2
                    have hs4 := cborStack_word_get hmCur hle hm5 4 (by decide)
                      4#64 (BitVec.ofNat 64 fr.curStart) rfl
                    exact retMapVal m2 w2 (by
                      rw [w2h, w1h, w0h, hs4, bv64_ofNat_toNat,
                        list_set_congr_idx (j_of 0 (by decide)),
                        list_set_congr_idx (j_of 2 (by decide)),
                        list_set_congr_idx (j_of 3 (by decide))]) (hMk1 hk1) hm2
                · tactic =>
                    have hk2 := cborStack_kind_eq 2 hmCur hm5 (by decide) (by assumption)
                    have hp2 := cborStack_word_get hmCur hle hm5 2 (by decide)
                      2#64 (BitVec.ofNat 64 fr.prevStart) rfl
                    have hp3 := cborStack_word_get hmCur hle hm5 3 (by decide)
                      3#64 (BitVec.ofNat 64 fr.prevEnd) rfl
                    have hp4 := cborStack_word_get hmCur hle hm5 4 (by decide)
                      4#64 (BitVec.ofNat 64 fr.curStart) rfl
                    obtain ⟨hpsEq, hpeEq, hcsEq, hb1, hb2, hb3, hb4⟩ := hLexB
                    simp only [hp2, hp3, hp4]
                    sym =>
                      fcall hLexLt; ftactic => rw [hpsEq, hpeEq, hcsEq]
                      fsteps_nogrp
                      · tactic =>
                          exact hQ 0xffffffffffffffff#64 ws _ rfl
                            (by simp [hMk2F hk2 (ProofKit.bv64_ite_bool.1 hc)]) hm
                      · tactic =>
                          rename_i _ _ w0 w0h _ _ _ w1 w1h _ _ m2 w2 w2h _ hm2
                          exact retMapVal m2 w2 (by
                            rw [w2h, w1h, w0h, bv64_ofNat_toNat,
                              list_set_congr_idx (j_of 0 (by decide)),
                              list_set_congr_idx (j_of 2 (by decide)),
                              list_set_congr_idx (j_of 3 (by decide))])
                            (hMk2T hk2 (ProofKit.bv64_ite_bool.2 hc)) hm2
                · tactic =>
                    have hne0 := cborStack_kind_ne 0 hmCur hm5 (by assumption)
                    have hne1 := cborStack_kind_ne 1 hmCur hm5 (by assumption)
                    have hne2 := cborStack_kind_ne 2 hmCur hm5 (by assumption)
                    rw [hremAt, h1mod] at hc
                    rename_i _ _ w0 w0h _ _ _ w1 w1h _ _ m2 w2 w2h _ hm2
                    have hs1 := cborStack_word_get hmCur hle hm5 1 (by decide)
                      1#64 (BitVec.ofNat 64 fr.rem) rfl
                    exact retTop
                      ⟨cborFrmMapKeyNext, fr.rem - 1, fr.prevStart, fr.prevEnd, pos.toNat⟩
                      (le_refl _) w2 m2
                      (cborPopFrames_set_mapKeyNext hmCur (by
                        rw [w2h, w1h, w0h, hs1, bv64_ofNat_toNat, bv64_ofNat_sub1 hc hfb.2.1,
                          list_set_congr_idx (j_of 0 (by decide)),
                          list_set_congr_idx (j_of 1 (by decide)),
                          list_set_congr_idx (j_of 4 (by decide))]) hposLe pos.isLt)
                      (hMvDec hne0 hne1 hne2 hc) (by fperm hm2)
                · tactic => exact hdecSp
                · tactic =>
                    have hne0 := cborStack_kind_ne 0 hmCur hm5 (by assumption)
                    have hne1 := cborStack_kind_ne 1 hmCur hm5 (by assumption)
                    have hne2 := cborStack_kind_ne 2 hmCur hm5 (by assumption)
                    rw [hremAt, h1mod] at hc
                    exact ⟨rest, rfl, hsub, CborStackMem_pop_drop hmCur, hrestCs,
                      hMvDrop hne0 hne1 hne2 hc⟩

private theorem bv64_ushr1_div2 (x : BitVec 64) : (x >>> 1#64).toNat = x.toNat / 2 := by
  change (x >>> (1#64).toNat).toNat = x.toNat / 2
  rw [BitVec.toNat_ushiftRight, show (1#64).toNat = 1 from rfl,
    Nat.shiftRight_eq_div_pow, Nat.pow_one]

private theorem cborByte_mt_eq (src : List UInt8) (pos : Nat) (hlt : pos < src.length) :
    BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes (List.take 1 (List.drop pos src)))) >>> 5 =
      BitVec.ofNat 64 (src[pos].toNat / 32) := by
  rw [FC.ofInt_ofBytes_take1 src pos hlt]; apply BitVec.eq_of_toNat_eq
  rw [u8_bv64_div32, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.div_lt_of_lt_mul (by have := src[pos].toNat_lt; omega))
      (by decide : 8 < 2 ^ 64))]

private theorem cborValidateDet_exit_ret {srcPtr workPtr : BitVec 64} {src wb : List UInt8}
    {wsCur : List (BitVec 64)} {maxDepth : Nat} {R : Mem 64 → Prop} {m' : Mem 64}
    {Q : Post [i64]} {rc : BitVec 64} {bs : List UInt8} {b : Bool}
    (hoff : 40 * maxDepth ≤ wb.length) (hwbFit : wb.length ≤ 2 ^ 64)
    (hws : wsCur.length = 5 * maxDepth)
    (hm' : (bytes srcPtr src ⋆ array64 workPtr wsCur ⋆
      byteArr (workPtr + BitVec.ofNat 64 (40 * maxDepth)) (wb.drop (40 * maxDepth)) ⋆ R) m')
    (hrc : rc = (if b then 1#64 else 0#64)) (hb : cborValidDetDepth maxDepth bs = b)
    (hQ : ∀ (rc' : BitVec 64) (wb' : List UInt8) (m'' : Mem 64), wb'.length = wb.length →
      rc' = (if cborValidDetDepth maxDepth bs then 1#64 else 0#64) →
      (bytes srcPtr src ⋆ bytes workPtr wb' ⋆ R) m'' → Q (rc', ()) m'') : Q (rc, ()) m' := by
  obtain ⟨bs0, hbs0, h1⟩ := array64_to_byteArr_frame (by fperm hm' :
    (array64 workPtr wsCur ⋆
      (byteArr (workPtr + BitVec.ofNat 64 (40 * maxDepth)) (wb.drop (40 * maxDepth)) ⋆
        bytes srcPtr src ⋆ R)) m')
  rw [hws] at hbs0; have hbs0Eq : bs0.length = 40 * maxDepth := by omega
  have h2 : (byteArr workPtr (bs0 ++ wb.drop (40 * maxDepth)) ⋆ (bytes srcPtr src ⋆ R)) m' := by
    rw [← byteArr_join (a := workPtr) (p := workPtr + BitVec.ofNat 64 (40 * maxDepth))
      (xs := bs0) (ys := wb.drop (40 * maxDepth)) (by rw [hbs0Eq])]
    fperm h1
  have hlen : (bs0 ++ wb.drop (40 * maxDepth)).length = wb.length := by
    rw [List.length_append, hbs0Eq, List.length_drop]; omega
  have h3 := byteArr_to_bytes_frame (hlen ▸ hwbFit) h2
  exact hQ rc _ m' hlen (by rw [hrc, hb]) (by fperm h3)

private theorem cborValidateDet_step_fuel {maxDepth : Nat} {bs : List UInt8}
    {pos pos' : Nat} {stk stk' : List CborFrame}
    (hs : cborStepDet maxDepth bs pos stk = some (pos', stk', false)) :
    cborRunDet maxDepth bs (bs.length - pos' + 1) pos' stk' =
      cborRunDet maxDepth bs (bs.length - pos + 1) pos stk := by
  obtain ⟨_, hle'⟩ := cborStepDet_pos_gt hs
  conv => rhs; simp only [cborRunDet, hs]
  exact cborRunDet_fuel_irrel maxDepth bs pos' stk'
    (bs.length - pos' + 1) (bs.length - pos) hle' (by omega) (by omega)

private theorem cborValidateDet_pop_of_rc {maxDepth pEndNat srcLen : Nat}
    {bs src : List UInt8} {stkCur : List CborFrame} {ws1 : List (BitVec 64)} {rc : BitVec 64}
    (hm5 : 5 * maxDepth ≤ 2 ^ 61)
    (hpopEq : cborPopFrames bs pEndNat stkCur = cborPopFrames src pEndNat stkCur)
    (hpopRes : match cborPopFrames src pEndNat stkCur with
      | some stk' => rc = BitVec.ofNat 64 stk'.length ∧
          CborStackMem maxDepth srcLen stk' ws1 ∧ (∀ fr ∈ stk', fr.curStart ≤ pEndNat)
      | none => rc = 0xffffffffffffffff#64) :
    (rc = 0xffffffffffffffff#64 → cborPopFrames bs pEndNat stkCur = none) ∧
    (rc ≠ 0xffffffffffffffff#64 → ∃ stk', cborPopFrames bs pEndNat stkCur = some stk' ∧
      rc.toNat = stk'.length ∧ CborStackMem maxDepth srcLen stk' ws1 ∧
      (∀ fr ∈ stk', fr.curStart ≤ pEndNat)) := by
  rw [hpopEq]; cases hp : cborPopFrames src pEndNat stkCur with
  | none => rw [hp] at hpopRes; exact ⟨fun _ => rfl, fun h => absurd hpopRes h⟩
  | some s' =>
      rw [hp] at hpopRes; have hlt : s'.length ≤ maxDepth := hpopRes.2.1.1
      have hnat : rc.toNat = s'.length := by
        rw [hpopRes.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      refine ⟨fun h => False.elim ?_, fun _ => ⟨s', rfl, hnat, hpopRes.2.1, hpopRes.2.2⟩⟩
      have heq := congrArg BitVec.toNat (hpopRes.1.symm.trans h)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        show (0xffffffffffffffff#64).toNat = 2 ^ 64 - 1 from by decide] at heq; omega

private structure CborValCtx (srcPtr srcLen workPtr workCap : BitVec 64)
    (src wb : List UInt8) (R : Mem 64 → Prop) (Q : Post [i64]) where
  hsLen : srcLen.toNat ≤ src.length
  h40 : 40 * (workCap.toNat / 40) ≤ workCap.toNat
  hwbLe : workCap.toNat ≤ wb.length
  hm5 : 5 * (workCap.toNat / 40) ≤ 2 ^ 61
  hwbFit : wb.length ≤ 2 ^ 64
  hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
    rc = (if cborValidDetDepth (workCap.toNat / 40) (src.take srcLen.toNat)
          then 1#64 else 0#64) →
    (bytes srcPtr src ⋆ bytes workPtr wb' ⋆ R) m' → Q (rc, ()) m'

private def CborValInv (srcPtr srcLen workPtr workCap : BitVec 64)
    (src wb : List UInt8) (R : Mem 64 → Prop) (posCur spCur : BitVec 64) (m : Mem 64) : Prop :=
  ∃ (wsCur : List (BitVec 64)) (stkCur : List CborFrame),
    wsCur.length = 5 * (workCap.toNat / 40) ∧ posCur.toNat ≤ srcLen.toNat ∧
    spCur.toNat = stkCur.length ∧ CborStackMem (workCap.toNat / 40) srcLen.toNat stkCur wsCur ∧
    (∀ fr ∈ stkCur, fr.curStart ≤ posCur.toNat) ∧
    (bytes srcPtr src ⋆ array64 workPtr wsCur ⋆
      byteArr (workPtr + BitVec.ofNat 64 (40 * (workCap.toNat / 40)))
        (wb.drop (40 * (workCap.toNat / 40))) ⋆ R) m ∧
    cborRunDet (workCap.toNat / 40) (src.take srcLen.toNat)
      ((src.take srcLen.toNat).length - posCur.toNat + 1) posCur.toNat stkCur =
      cborValidDetDepth (workCap.toNat / 40) (src.take srcLen.toNat)

private theorem bv64_sub_lt_iff {a b c : Nat} (ha : a ≤ b) (hb : b < 2 ^ 64) (hc : c < 2 ^ 64) :
    (2 ^ 64 - a % 2 ^ 64 + b) % 2 ^ 64 < c % 2 ^ 64 ↔ ¬ c ≤ b - a := by
  rw [ProofKit.raw_sub64_mod_eq ha hb, Nat.mod_eq_of_lt hc]; omega

private theorem bv64_sub_ushr1_lt_iff {p1 val : Nat} {srcLen : BitVec 64}
    (hp1 : p1 ≤ srcLen.toNat) (hval : val < 2 ^ 64) :
    ((srcLen - BitVec.ofNat 64 p1) >>> (1 : Nat)).toNat < val % 2 ^ 64 ↔
      ¬ val ≤ (srcLen.toNat - p1) / 2 := by
  have hp164 : p1 < 2 ^ 64 := lt_of_le_of_lt hp1 srcLen.isLt
  have hle : (BitVec.ofNat 64 p1).toNat ≤ srcLen.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp164]; exact hp1
  change ((srcLen - BitVec.ofNat 64 p1) >>> 1#64).toNat < val % 2 ^ 64 ↔ _
  rw [bv64_ushr1_div2, (ProofKit.bv64_sub_of_le hle).1, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hp164, Nat.mod_eq_of_lt hval]; omega

private abbrev cborPopStep (bs : List UInt8) (p : Nat) (stk : List CborFrame) :
    Option (Nat × List CborFrame × Bool) :=
  match cborPopFrames bs p stk with | none => none | some stk' => some (p, stk', stk'.isEmpty)

section CborValHelpers
variable {srcPtr srcLen workPtr workCap : BitVec 64} {src wb : List UInt8}
  {R : Mem 64 → Prop} {Q : Post [i64]}

private theorem cborVal_doFail (ctx : CborValCtx srcPtr srcLen workPtr workCap src wb R Q)
    (posCur : Nat) (stkCur : List CborFrame) {ws' : List (BitVec 64)} {m' : Mem 64}
    (hrunEq : cborRunDet (workCap.toNat / 40) (src.take srcLen.toNat)
      ((src.take srcLen.toNat).length - posCur + 1) posCur stkCur =
      cborValidDetDepth (workCap.toNat / 40) (src.take srcLen.toNat))
    (hsNone : cborStepDet (workCap.toNat / 40) (src.take srcLen.toNat) posCur stkCur = none)
    (hws' : ws'.length = 5 * (workCap.toNat / 40))
    (hm' : (bytes srcPtr src ⋆ array64 workPtr ws' ⋆
      byteArr (workPtr + BitVec.ofNat 64 (40 * (workCap.toNat / 40)))
        (wb.drop (40 * (workCap.toNat / 40))) ⋆ R) m') : Q (0#64, ()) m' := by
  have hnone : cborValidDetDepth (workCap.toNat / 40) (src.take srcLen.toNat) = false := by
    rw [← hrunEq, show (src.take srcLen.toNat).length - posCur + 1 =
      ((src.take srcLen.toNat).length - posCur) + 1 from rfl, cborRunDet]; simp [hsNone]
  exact cborValidateDet_exit_ret (Nat.le_trans ctx.h40 ctx.hwbLe) ctx.hwbFit hws' hm' rfl hnone
      ctx.hQ

private theorem cborVal_doPop (ctx : CborValCtx srcPtr srcLen workPtr workCap src wb R Q)
    {posCur pEndNat : Nat} {stkCur : List CborFrame} {wsCur ws1 : List (BitVec 64)}
    {m1 : Mem 64} {rc : BitVec 64} (hwsCur : wsCur.length = 5 * (workCap.toNat / 40))
    (hstkCur : CborStackMem (workCap.toNat / 40) srcLen.toNat stkCur wsCur)
    (hrunEq : cborRunDet (workCap.toNat / 40) (src.take srcLen.toNat)
      ((src.take srcLen.toNat).length - posCur + 1) posCur stkCur =
      cborValidDetDepth (workCap.toNat / 40) (src.take srcLen.toNat))
    (hLe : pEndNat ≤ srcLen.toNat) (hGt : posCur < pEndNat)
    (hStep : cborStepDet (workCap.toNat / 40) (src.take srcLen.toNat) posCur stkCur =
      cborPopStep (src.take srcLen.toNat) pEndNat stkCur)
    (hm1 : (bytes srcPtr src ⋆ (array64 workPtr ws1 ⋆
      (byteArr (workPtr + BitVec.ofNat 64 (40 * (workCap.toNat / 40)))
        (wb.drop (40 * (workCap.toNat / 40))) ⋆ R))) m1) (hws1 : ws1.length = wsCur.length)
    (hpopRes : match cborPopFrames src (BitVec.ofNat 64 pEndNat).toNat stkCur with
      | some stk' => rc = BitVec.ofNat 64 stk'.length ∧
          CborStackMem (workCap.toNat / 40) srcLen.toNat stk' ws1 ∧
          (∀ fr ∈ stk', fr.curStart ≤ (BitVec.ofNat 64 pEndNat).toNat)
      | none => rc = 0xffffffffffffffff#64) :
    (rc = 0xffffffffffffffff#64 → Q (0#64, ()) m1) ∧
    (∀ b : Bool, rc ≠ 0xffffffffffffffff#64 → rc = 0#64 →
      (b = true ↔ BitVec.ofNat 64 pEndNat = srcLen) → Q (if b then 1#64 else 0#64, ()) m1) ∧
    srcLen.toNat - (BitVec.ofNat 64 pEndNat).toNat < srcLen.toNat - posCur ∧
    (rc ≠ 0xffffffffffffffff#64 → rc ≠ 0#64 →
      CborValInv srcPtr srcLen workPtr workCap src wb R (BitVec.ofNat 64 pEndNat) rc m1) := by
  have hpNat : (BitVec.ofNat 64 pEndNat).toNat = pEndNat :=
    bv64_ofNat_toNat_of_lt (Nat.lt_of_le_of_lt hLe srcLen.isLt)
  have hpopEq := cborPopFrames_take_prefix src srcLen.toNat pEndNat stkCur ctx.hsLen hLe
    (fun f hf => ⟨(hstkCur.2.2.1 f hf).2.2.2.1, (hstkCur.2.2.1 f hf).2.2.2.2.2.1⟩)
  obtain ⟨hNone, hSome⟩ := cborValidateDet_pop_of_rc ctx.hm5 hpopEq (by simpa [hpNat] using hpopRes)
  refine ⟨fun h => cborVal_doFail ctx posCur stkCur hrunEq
      (by rw [hStep]; dsimp only [cborPopStep]; rw [hNone h])
      (by rw [hws1, hwsCur]) (by fperm hm1),
    fun b hneF hrc0 hb => ?_, by rw [hpNat]; omega, fun hneF hne0 => ?_⟩
  · obtain ⟨stk', hpn, hrcLen, _, _⟩ := hSome hneF
    have hnil : stk' = [] := List.length_eq_zero_iff.mp (by rw [← hrcLen, hrc0]; rfl)
    subst hnil
    have hstop : cborValidDetDepth (workCap.toNat / 40) (src.take srcLen.toNat) =
        decide (pEndNat = (src.take srcLen.toNat).length) := by
      rw [← hrunEq, show (src.take srcLen.toNat).length - posCur + 1 =
        ((src.take srcLen.toNat).length - posCur) + 1 from rfl, cborRunDet]
      simp [hStep, cborPopStep, hpn]; rfl
    have hbl : (src.take srcLen.toNat).length = srcLen.toNat := List.length_take_of_le ctx.hsLen
    have hdec : decide (pEndNat = (src.take srcLen.toNat).length) = b := by
      cases b
      · exact decide_eq_false fun h => Bool.noConfusion
          (hb.mpr (BitVec.eq_of_toNat_eq (by rwa [hpNat, ← hbl])))
      · have hnat := congrArg BitVec.toNat (hb.mp rfl); rw [hpNat, ← hbl] at hnat; simp [hnat]
    exact cborValidateDet_exit_ret (Nat.le_trans ctx.h40 ctx.hwbLe) ctx.hwbFit
      (by rw [hws1, hwsCur]) (by fperm hm1) rfl (hstop.trans hdec) ctx.hQ
  · obtain ⟨stk', hpn, hrcLen, hstk', hcs'⟩ := hSome hneF
    have hfinF : stk'.isEmpty = false := by
      cases hst : stk' with
      | nil => exact absurd (BitVec.eq_of_toNat_eq (by rw [hst] at hrcLen; rw [hrcLen]; rfl)) hne0
      | cons _ _ => rfl
    have hsStep : cborStepDet (workCap.toNat / 40) (src.take srcLen.toNat) posCur stkCur =
        some (pEndNat, stk', false) := by rw [hStep]; simp [cborPopStep, hpn, hfinF]
    exact ⟨ws1, stk', by rw [hws1, hwsCur], by rw [hpNat]; exact hLe, hrcLen, hstk',
      by rw [hpNat]; exact hcs', by fperm hm1,
      by rw [hpNat]; exact (cborValidateDet_step_fuel hsStep).trans hrunEq⟩

private theorem cborVal_doPush (_ctx : CborValCtx srcPtr srcLen workPtr workCap src wb R Q)
    {posCur p1 : Nat} {spCur : BitVec 64} {stkCur : List CborFrame} (fr : CborFrame)
    (hfrCs : fr.curStart ≤ p1) (hp1LeLen : p1 ≤ srcLen.toNat) (hspCur : spCur.toNat = stkCur.length)
    (hcsCur : ∀ f ∈ stkCur, f.curStart ≤ posCur) (hp1gt : posCur < p1)
    (hrunEq : cborRunDet (workCap.toNat / 40) (src.take srcLen.toNat)
      ((src.take srcLen.toNat).length - posCur + 1) posCur stkCur =
      cborValidDetDepth (workCap.toNat / 40) (src.take srcLen.toNat))
    (hsStep : cborStepDet (workCap.toNat / 40) (src.take srcLen.toNat) posCur stkCur =
      some (p1, fr :: stkCur, false)) {ws1 : List (BitVec 64)} {m1 : Mem 64}
    (hm1 : (bytes srcPtr src ⋆ (array64 workPtr ws1 ⋆
      (byteArr (workPtr + BitVec.ofNat 64 (40 * (workCap.toNat / 40)))
        (wb.drop (40 * (workCap.toNat / 40))) ⋆ R))) m1)
    (hstk1 : CborStackMem (workCap.toNat / 40) srcLen.toNat (fr :: stkCur) ws1) :
    srcLen.toNat - (BitVec.ofNat 64 p1).toNat < srcLen.toNat - posCur ∧
    CborValInv srcPtr srcLen workPtr workCap src wb R (BitVec.ofNat 64 p1) (spCur + 1#64) m1 := by
  have hpNat := bv64_ofNat_toNat_of_lt (Nat.lt_of_le_of_lt hp1LeLen srcLen.isLt)
  have hlt64 : stkCur.length + 1 < 2 ^ 64 := by
    have h1 := hstk1.1; simp only [List.length_cons] at h1
    have h2 := _ctx.hm5; omega
  have hsp1 : (spCur + 1#64).toNat = (fr :: stkCur).length := by
    rw [BitVec.toNat_add, hspCur, show (1#64).toNat = 1 from rfl, Nat.mod_eq_of_lt hlt64]; simp
  refine ⟨by rw [hpNat]; omega, ws1, fr :: stkCur, hstk1.2.1, by rw [hpNat]; exact hp1LeLen,
    hsp1, hstk1, fun f hf => ?_, by fperm hm1,
    by rw [hpNat]; exact (cborValidateDet_step_fuel hsStep).trans hrunEq⟩
  rcases List.mem_cons.mp hf with rfl | hr
  · rw [hpNat]; exact hfrCs
  · rw [hpNat]; exact Nat.le_trans (hcsCur f hr) (Nat.le_of_lt hp1gt)

end CborValHelpers

private theorem cborVal_sub_ok {p1 val : Nat} {srcLen : BitVec 64}
    (hp1 : p1 ≤ srcLen.toNat) (hv : val < 2 ^ 64)
    (hleSub : ¬ (2 ^ 64 - p1 % 2 ^ 64 + srcLen.toNat) % 2 ^ 64 < val % 2 ^ 64) :
    val ≤ srcLen.toNat - p1 ∧ p1 + val ≤ srcLen.toNat ∧
    BitVec.ofNat 64 p1 + BitVec.ofNat 64 val = BitVec.ofNat 64 (p1 + val) := by
  have hle : val ≤ srcLen.toNat - p1 := Decidable.not_not.mp
    (mt (bv64_sub_lt_iff hp1 srcLen.isLt hv).mpr hleSub)
  have := srcLen.isLt
  refine ⟨hle, by omega, BitVec.eq_of_toNat_eq ?_⟩
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : p1 < 2 ^ 64), Nat.mod_eq_of_lt hv,
    Nat.mod_eq_of_lt (by omega : p1 + val < 2 ^ 64)]

private theorem cborVal_depth_lt_iff {maxDepth : Nat} {workCap spCur : BitVec 64}
    {stkCur : List CborFrame} (hmdBv : workCap / 40#64 = BitVec.ofNat 64 maxDepth)
    (hspCur : spCur.toNat = stkCur.length) (hmd : maxDepth = workCap.toNat / 40 := by rfl) :
    stkCur.length < maxDepth ↔ ¬ (workCap / 40#64).toNat ≤ spCur.toNat := by
  have h64 : maxDepth < 2 ^ 64 := by
    rw [hmd]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) workCap.isLt
  rw [hmdBv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64, hspCur]; omega

private theorem cborVal_val_ne0 {val : Nat} (hvn : (BitVec.ofNat 64 val).toNat = val)
    (hne : BitVec.ofNat 64 val ≠ 0#64) : (val == 0) = false :=
  beq_false_of_ne (fun h => hne (BitVec.eq_of_toNat_eq (by rw [hvn, h]; rfl)))

private theorem cborVal_popLe {p posCur srcLen : Nat} {stkCur : List CborFrame}
    (hpNat : (BitVec.ofNat 64 p).toNat = p) (hLe : p ≤ srcLen) (hpos : posCur ≤ p)
    (hcs : ∀ f ∈ stkCur, f.curStart ≤ posCur) :
    (BitVec.ofNat 64 p).toNat ≤ srcLen ∧ ∀ f ∈ stkCur, f.curStart ≤ (BitVec.ofNat 64 p).toNat :=
  ⟨by rw [hpNat]; exact hLe, fun f hf => by rw [hpNat]; exact Nat.le_trans (hcs f hf) hpos⟩

private theorem cborVal_head_facts {src : List UInt8} {srcLen posCur : BitVec 64}
    (hsLen : srcLen.toNat ≤ src.length) (hlt : posCur.toNat < srcLen.toNat)
    (hc : (if (cborDecodeDetHeadAt (src.take srcLen.toNat) posCur.toNat).isSome
      then (1#64 : BitVec 64) else 0#64) ≠ 0#64) :
    ∃ mt val p1 : Nat,
      cborDecodeDetHeadAt (src.take srcLen.toNat) posCur.toNat = some (mt, val, p1) ∧
      cborDecodeDetHeadAt src posCur.toNat = some (mt, val, p1) ∧
      posCur.toNat < src.length ∧
      (src[posCur.toNat]'(Nat.lt_of_lt_of_le hlt hsLen)).toNat / 32 = mt ∧
      val < 2 ^ 64 ∧ posCur.toNat < p1 ∧ p1 ≤ srcLen.toNat ∧ p1 < 2 ^ 64 ∧
      (BitVec.ofNat 64 mt).toNat = mt ∧ (BitVec.ofNat 64 val).toNat = val ∧
      (∀ n ≤ srcLen.toNat, (BitVec.ofNat 64 n).toNat = n) := by
  have hsome := ProofKit.bv64_ite_bool.2 hc
  obtain ⟨⟨mt, val, p1⟩, hdec⟩ := Option.isSome_iff_exists.mp hsome
  have hdecSrc := cborDecodeDetHeadAt_of_take hsLen hdec
  have hposSrc := Nat.lt_of_lt_of_le hlt hsLen
  obtain ⟨hmt, -, -, -, hvlt, hp1gt, -⟩ := cborDecodeDetHeadAt_spec hposSrc hdecSrc
  obtain ⟨-, -, -, -, -, -, hp1leBs⟩ :=
    cborDecodeDetHeadAt_spec (by rw [List.length_take_of_le hsLen]; exact hlt) hdec
  have hp1LeLen : p1 ≤ srcLen.toNat := List.length_take_of_le hsLen ▸ hp1leBs
  have hp1Lt64 : p1 < 2 ^ 64 := Nat.lt_of_le_of_lt hp1LeLen srcLen.isLt
  have hmt64 : mt < 2 ^ 64 := by
    rw [← hmt]; have := (src[posCur.toNat]'hposSrc).toNat_lt; omega
  exact ⟨mt, val, p1, hdec, hdecSrc, hposSrc, hmt, hvlt, hp1gt, hp1LeLen, hp1Lt64,
    bv64_ofNat_toNat_of_lt hmt64, bv64_ofNat_toNat_of_lt hvlt,
    fun n hn => bv64_ofNat_toNat_of_lt (Nat.lt_of_le_of_lt hn srcLen.isLt)⟩

private theorem cborStep_scalar {maxDepth pos mt val p1 : Nat} {bs : List UInt8}
    {stk : List CborFrame} (hdec : cborDecodeDetHeadAt bs pos = some (mt, val, p1))
    (hsc : mt ≤ 1 ∨ mt = 7) : cborStepDet maxDepth bs pos stk = cborPopStep bs p1 stk := by
  have hscB : (mt == 0 || mt == 1 || mt == 7) = true := by
    rcases hsc with h | rfl
    · rcases (by omega : mt = 0 ∨ mt = 1) with rfl | rfl <;> rfl
    · rfl
  cases h : cborPopFrames bs p1 stk <;> simp [cborStepDet, cborPopStep, hdec, hscB, h]

private theorem cborStep_mt_cases {mt : Nat} (hmt : mt < 8) (hnsc : ¬ (mt ≤ 1 ∨ mt = 7)) :
    mt = 2 ∨ mt = 3 ∨ mt = 4 ∨ mt = 5 ∨ mt = 6 := by omega

private theorem cborStep_mt2 {maxDepth pos val p1 : Nat} {bs : List UInt8} {stk : List CborFrame}
    (hdec : cborDecodeDetHeadAt bs pos = some (2, val, p1)) :
    (¬ val ≤ bs.length - p1 → cborStepDet maxDepth bs pos stk = none) ∧
    (val ≤ bs.length - p1 → cborStepDet maxDepth bs pos stk = cborPopStep bs (p1 + val) stk) :=
  ⟨fun hn => by simp [cborStepDet, hdec, hn],
   fun hle => by
     cases h : cborPopFrames bs (p1 + val) stk <;> simp [cborStepDet, cborPopStep, hdec, hle, h]⟩

private theorem cborStep_mt3 {maxDepth pos val p1 : Nat} {bs : List UInt8} {stk : List CborFrame}
    (hdec : cborDecodeDetHeadAt bs pos = some (3, val, p1)) :
    (¬ val ≤ bs.length - p1 → cborStepDet maxDepth bs pos stk = none) ∧
    (val ≤ bs.length - p1 → validUtf8 (sliceRange bs p1 (p1 + val)) = false →
      cborStepDet maxDepth bs pos stk = none) ∧
    (val ≤ bs.length - p1 → validUtf8 (sliceRange bs p1 (p1 + val)) = true →
      cborStepDet maxDepth bs pos stk = cborPopStep bs (p1 + val) stk) :=
  ⟨fun hn => by simp [cborStepDet, hdec, hn],
   fun hle huf => by simp [cborStepDet, hdec, hle, huf],
   fun hle hut => by
     cases h : cborPopFrames bs (p1 + val) stk <;>
       simp [cborStepDet, cborPopStep, hdec, hle, hut, h]⟩

private theorem cborStep_mt4 {maxDepth pos val p1 : Nat} {bs : List UInt8} {stk : List CborFrame}
    (hdec : cborDecodeDetHeadAt bs pos = some (4, val, p1)) :
    (val = 0 → cborStepDet maxDepth bs pos stk = cborPopStep bs p1 stk) ∧
    ((val == 0) = false → ¬ val ≤ bs.length - p1 → cborStepDet maxDepth bs pos stk = none) ∧
    ((val == 0) = false → ¬ stk.length < maxDepth → cborStepDet maxDepth bs pos stk = none) ∧
    ((val == 0) = false → val ≤ bs.length - p1 → stk.length < maxDepth →
      cborStepDet maxDepth bs pos stk = some (p1, ⟨0, val, 0, 0, 0⟩ :: stk, false)) :=
  ⟨fun hv0 => by
     cases h : cborPopFrames bs p1 stk <;> simp [cborStepDet, cborPopStep, hdec, hv0, h],
   fun hne hn => by simp [cborStepDet, hdec, hne, hn],
   fun hne hnd => by by_cases h : val ≤ bs.length - p1 <;> simp [cborStepDet, hdec, hne, h, hnd],
   fun hne hle hlt => by simp [cborStepDet, hdec, hne, hle, hlt, cborFrmArr]⟩

private theorem cborStep_mt5 {maxDepth pos val p1 : Nat} {bs : List UInt8} {stk : List CborFrame}
    (hdec : cborDecodeDetHeadAt bs pos = some (5, val, p1)) :
    (val = 0 → cborStepDet maxDepth bs pos stk = cborPopStep bs p1 stk) ∧
    ((val == 0) = false → ¬ val ≤ (bs.length - p1) / 2 → cborStepDet maxDepth bs pos stk = none) ∧
    ((val == 0) = false → ¬ stk.length < maxDepth → cborStepDet maxDepth bs pos stk = none) ∧
    ((val == 0) = false → val ≤ (bs.length - p1) / 2 → stk.length < maxDepth →
      cborStepDet maxDepth bs pos stk = some (p1, ⟨1, val, 0, 0, p1⟩ :: stk, false)) :=
  ⟨fun hv0 => by
     cases h : cborPopFrames bs p1 stk <;> simp [cborStepDet, cborPopStep, hdec, hv0, h],
   fun hne hn => by simp [cborStepDet, hdec, hne, hn],
   fun hne hnd => by
     by_cases h : val ≤ (bs.length - p1) / 2 <;> simp [cborStepDet, hdec, hne, h, hnd],
   fun hne hle hlt => by simp [cborStepDet, hdec, hne, hle, hlt, cborFrmMapKeyFirst]⟩

private theorem cborStep_mt6 {maxDepth pos val p1 : Nat} {bs : List UInt8} {stk : List CborFrame}
    (hdec : cborDecodeDetHeadAt bs pos = some (6, val, p1)) :
    (¬ p1 < bs.length → cborStepDet maxDepth bs pos stk = none) ∧
    (¬ stk.length < maxDepth → cborStepDet maxDepth bs pos stk = none) ∧
    (p1 < bs.length → stk.length < maxDepth →
      cborStepDet maxDepth bs pos stk = some (p1, ⟨0, 1, 0, 0, 0⟩ :: stk, false)) :=
  ⟨fun hge => by simp [cborStepDet, hdec, hge],
   fun hnd => by by_cases h : p1 < bs.length <;> simp [cborStepDet, hdec, h, hnd],
   fun hlt hstk => by simp [cborStepDet, hdec, hlt, hstk, cborFrmArr]⟩

private def cborPopFramesSpecPin (md sl : Nat) : Spec [i64, i64, i64, i64] [i64] :=
  fun (srcPtr, pos, workPtr, sp, ()) m Q _ =>
    ∃ (src : List UInt8) (ws : List (BitVec 64)) (stk : List CborFrame) (R : Mem 64 → Prop),
      pos.toNat ≤ sl ∧ sl ≤ src.length ∧ src.length ≤ 2 ^ 64 ∧ 5 * md ≤ 2 ^ 61 ∧
      sp.toNat = stk.length ∧ CborStackMem md sl stk ws ∧ (∀ fr ∈ stk, fr.curStart ≤ pos.toNat) ∧
      (bytes srcPtr src ⋆ array64 workPtr ws ⋆ R) m ∧
      ∀ (rc : BitVec 64) (ws' : List (BitVec 64)) (m' : Mem 64), ws'.length = ws.length →
        (match cborPopFrames src pos.toNat stk with
         | some stk' => rc = BitVec.ofNat 64 stk'.length ∧ CborStackMem md sl stk' ws' ∧
             (∀ fr ∈ stk', fr.curStart ≤ pos.toNat)
         | none => rc = 0xffffffffffffffff#64) →
        (bytes srcPtr src ⋆ array64 workPtr ws' ⋆ R) m' → Q (rc, ()) m'

private def cborPushFrameSpecPin (md sl : Nat) : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (workPtr, sp, kind, rem, cstart, ()) m Q _ =>
    ∃ (ws : List (BitVec 64)) (stk : List CborFrame) (R : Mem 64 → Prop),
      sp.toNat = stk.length ∧ stk.length < md ∧ 5 * md ≤ 2 ^ 61 ∧
      kind.toNat ≤ 3 ∧ cstart.toNat ≤ sl ∧ CborStackMem md sl stk ws ∧ (array64 workPtr ws ⋆ R) m ∧
      ∀ (ws' : List (BitVec 64)) (m' : Mem 64),
        CborStackMem md sl (⟨kind.toNat, rem.toNat, 0, 0, cstart.toNat⟩ :: stk) ws' →
        (array64 workPtr ws' ⋆ R) m' → Q (sp + 1#64, ()) m'

private theorem hPopFrames_pin {Γ : Env} (hPop : Γ.Has "cbor_pop_frames" cborPopFramesSpec)
    (md sl : Nat) : Γ.Has "cbor_pop_frames" (cborPopFramesSpecPin md sl) :=
  fun _ _ _ _ h =>
    hPop _ _ _ _ (by
      rcases h with ⟨src, ws, stk, R, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      exact ⟨src, ws, stk, md, sl, R, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩)

private theorem hPushFrame_pin {Γ : Env} (hPush : Γ.Has "cbor_push_frame" cborPushFrameSpec)
    (md sl : Nat) : Γ.Has "cbor_push_frame" (cborPushFrameSpecPin md sl) :=
  fun _ _ _ _ h =>
    hPush _ _ _ _ (by
      rcases h with ⟨ws, stk, R, h1, h2, h3, h4, h5, h6, h7, h8⟩
      exact ⟨ws, stk, md, sl, R, h1, h2, h3, h4, h5, h6, h7, h8⟩)

private theorem cborVal_wp_pop {Γ : Env} {Q : Post [i64]} {X : XPost}
    {srcPtr srcLen workPtr workCap spCur : BitVec 64} {src wb : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} {posCur pEndNat : Nat}
    {stkCur : List CborFrame} {wsCur : List (BitVec 64)} {J J' : Cont [i64, i64]}
    (hPopFrames : Γ.Has "cbor_pop_frames" (cborPopFramesSpecPin (workCap.toNat / 40) srcLen.toNat))
    (ctx : CborValCtx srcPtr srcLen workPtr workCap src wb R Q)
    (hsFit : src.length ≤ 2 ^ 64) (hspCur : spCur.toNat = stkCur.length)
    (hwsCur : wsCur.length = 5 * (workCap.toNat / 40))
    (hstkCur : CborStackMem (workCap.toNat / 40) srcLen.toNat stkCur wsCur)
    (hcsCur : ∀ fr ∈ stkCur, fr.curStart ≤ posCur)
    (hmCur : (bytes srcPtr src ⋆ array64 workPtr wsCur ⋆
      byteArr (workPtr + BitVec.ofNat 64 (40 * (workCap.toNat / 40)))
        (wb.drop (40 * (workCap.toNat / 40))) ⋆ R) m)
    (hrunEq : cborRunDet (workCap.toNat / 40) (src.take srcLen.toNat)
      ((src.take srcLen.toNat).length - posCur + 1) posCur stkCur =
      cborValidDetDepth (workCap.toNat / 40) (src.take srcLen.toNat))
    (hLe : pEndNat ≤ srcLen.toNat) (hGt : posCur < pEndNat)
    (hStep : cborStepDet (workCap.toNat / 40) (src.take srcLen.toNat) posCur stkCur =
      cborPopStep (src.take srcLen.toNat) pEndNat stkCur)
    (ih : ∀ (ys : Tup Val [i64, i64]) (m' : Mem 64),
      srcLen.toNat - ys.1.toNat < srcLen.toNat - posCur →
      CborValInv srcPtr srcLen workPtr workCap src wb R ys.1 ys.2.1 m' → J ys m')
    (hJ' : ∀ a b m', J (a, b, ()) m' → wp Γ Q X (.jump J' (Arg.var a, Arg.var b, ())) m') :
    wp Γ Q X
      (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "cbor_pop_frames"
        (.var srcPtr, .var (BitVec.ofNat 64 pEndNat), .var workPtr, .var spCur, ()) fun p =>
        .let_ ⟨OpCode.cmp CmpOp.eq i64 .bool (by decide),
          (.var p.fst, .imm 0xffffffffffffffff#64, ())⟩ fun p_1 =>
        .jnz (.var p_1.fst)
          (.let_ ⟨OpCode.sext 32 64, (.imm 0, ())⟩ fun p => .ret (.var p.fst, ()))
          (.let_ ⟨OpCode.sext 32 64, (.imm 0, ())⟩ fun p_2 =>
            .let_ ⟨OpCode.cmp CmpOp.eq i64 .bool (by decide),
              (.var p.fst, .var p_2.fst, ())⟩ fun p_3 =>
            .jnz (.var p_3.fst)
              (.let_ ⟨OpCode.cmp CmpOp.eq i64 .bool (by decide),
                (.var (BitVec.ofNat 64 pEndNat), .var srcLen, ())⟩ fun p_4 =>
                .jnz (.var p_4.fst)
                  (.let_ ⟨OpCode.sext 32 64, (.imm 1, ())⟩ fun p => .ret (.var p.fst, ()))
                  (.let_ ⟨OpCode.sext 32 64, (.imm 0, ())⟩ fun p => .ret (.var p.fst, ())))
              (.jump J' (.var (BitVec.ofNat 64 pEndNat), .var p.fst, ())))) m := by
  have hpNat := bv64_ofNat_toNat_of_lt (Nat.lt_of_le_of_lt hLe srcLen.isLt)
  obtain ⟨hLe', hcs'⟩ := cborVal_popLe hpNat hLe (Nat.le_of_lt hGt) hcsCur
  have hhm := ctx.hm5; have hhs := ctx.hsLen
  sym =>
    fcall hPopFrames
    fsteps_nogrp
    · tactic =>
        exact (cborVal_doPop ctx hwsCur hstkCur hrunEq hLe hGt hStep
          (by assumption) (by assumption) (by assumption)).1 hc
    · tactic =>
        exact (cborVal_doPop ctx hwsCur hstkCur hrunEq hLe hGt hStep
          (by assumption) (by assumption) (by assumption)).2.1 true
          (by assumption) (by assumption) ⟨fun _ => hc, fun _ => rfl⟩
    · tactic =>
        exact (cborVal_doPop ctx hwsCur hstkCur hrunEq hLe hGt hStep
          (by assumption) (by assumption) (by assumption)).2.1 false
          (by assumption) (by assumption)
          ⟨fun h => Bool.noConfusion h, fun h => absurd h hc⟩
    · tactic =>
        have hd := cborVal_doPop ctx hwsCur hstkCur hrunEq hLe hGt hStep
          (by assumption) (by assumption) (by assumption)
        exact hJ' _ _ _ (ih (_, _, ()) _ hd.2.2.1 (hd.2.2.2 (by assumption) hc))

private theorem cborVal_wp_push {Γ : Env} {Q : Post [i64]} {X : XPost}
    {srcPtr srcLen workPtr workCap spCur kindBv remBv csBv : BitVec 64}
    {src wb : List UInt8} {R : Mem 64 → Prop} {m : Mem 64} {posCur p1 : Nat}
    {stkCur : List CborFrame} {wsCur : List (BitVec 64)} {J J' : Cont [i64, i64]}
    (hPushFrame : Γ.Has "cbor_push_frame" (cborPushFrameSpecPin (workCap.toNat / 40) srcLen.toNat))
    (ctx : CborValCtx srcPtr srcLen workPtr workCap src wb R Q)
    (hstkLt : stkCur.length < workCap.toNat / 40) (hspCur : spCur.toNat = stkCur.length)
    (hkind : kindBv.toNat ≤ 3) (hcsLe : csBv.toNat ≤ srcLen.toNat)
    (hstkCur : CborStackMem (workCap.toNat / 40) srcLen.toNat stkCur wsCur)
    (hcsCur : ∀ fr ∈ stkCur, fr.curStart ≤ posCur)
    (hmCur : (bytes srcPtr src ⋆ array64 workPtr wsCur ⋆
      byteArr (workPtr + BitVec.ofNat 64 (40 * (workCap.toNat / 40)))
        (wb.drop (40 * (workCap.toNat / 40))) ⋆ R) m)
    (hfrCs : csBv.toNat ≤ p1) (hp1LeLen : p1 ≤ srcLen.toNat) (hp1gt : posCur < p1)
    (hrunEq : cborRunDet (workCap.toNat / 40) (src.take srcLen.toNat)
      ((src.take srcLen.toNat).length - posCur + 1) posCur stkCur =
      cborValidDetDepth (workCap.toNat / 40) (src.take srcLen.toNat))
    (hsStep : cborStepDet (workCap.toNat / 40) (src.take srcLen.toNat) posCur stkCur =
      some (p1, ⟨kindBv.toNat, remBv.toNat, 0, 0, csBv.toNat⟩ :: stkCur, false))
    (ih : ∀ (ys : Tup Val [i64, i64]) (m' : Mem 64),
      srcLen.toNat - ys.1.toNat < srcLen.toNat - posCur →
      CborValInv srcPtr srcLen workPtr workCap src wb R ys.1 ys.2.1 m' → J ys m')
    (hJ' : ∀ a b m', J (a, b, ()) m' → wp Γ Q X (.jump J' (Arg.var a, Arg.var b, ())) m') :
    wp Γ Q X
      (.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "cbor_push_frame"
        (.var workPtr, .var spCur, .var kindBv, .var remBv, .var csBv, ()) fun p =>
        .jump J' (.var (BitVec.ofNat 64 p1), .var p.fst, ())) m := by
  have hhm := ctx.hm5
  sym =>
    fcall hPushFrame
    fsteps_nogrp
    tactic =>
      have hd := cborVal_doPush ctx ⟨kindBv.toNat, remBv.toNat, 0, 0, csBv.toNat⟩
        hfrCs hp1LeLen hspCur hcsCur hp1gt hrunEq hsStep (by assumption) (by assumption)
      exact hJ' _ _ _ (ih (_, _, ()) _ hd.1 hd.2)

theorem cborValidateDet_wp (Γ : Env)
    (hDetHeadValid : Γ.Has "cbor_det_head_valid" cborDetHeadValidSpec)
    (hDetHeadP1 : Γ.Has "cbor_det_head_p1" cborDetHeadP1Spec)
    (hDetHeadVal : Γ.Has "cbor_det_head_val" cborDetHeadValSpec)
    (hIsScalar : Γ.Has "cbor_is_scalar_mt" cborIsScalarMtSpec)
    (hPopFrames : Γ.Has "cbor_pop_frames" cborPopFramesSpec)
    (hUtf8Range : Γ.Has "cbor_utf8_range" cborUtf8RangeSpec)
    (hPushFrame : Γ.Has "cbor_push_frame" cborPushFrameSpec) :
    ∀ xs m Q X, cborValidateDetSpec xs m Q X → Func.wp Γ cbor_validate_det_body xs m Q X := by
  rintro ⟨srcPtr, srcLen, workPtr, workCap, ⟨⟩⟩ mem Q X
    ⟨src, wb, R, hsLen, hsFit, hwbLe, hwbFit, hm, hQ⟩
  unfold Func.wp cbor_validate_det_body
  let bs := src.take srcLen.toNat; let maxDepth := workCap.toNat / 40
  by_cases h0 : srcLen = 0#64
  · subst h0
    sym =>
      fsteps
      tactic =>
        exact hQ 0#64 wb mem rfl (by
          rw [show cborValidDetDepth (workCap.toNat / 40) (src.take (0#64).toNat) = false from by
            rw [show (0#64).toNat = 0 from rfl, List.take_zero]; rfl]; rfl) hm
  · have hpos0 : 0 < srcLen.toNat :=
      Nat.pos_of_ne_zero fun hz => h0 (BitVec.eq_of_toNat_eq (by simpa using hz))
    have hbsLen : bs.length = srcLen.toNat := List.length_take_of_le hsLen
    have h40 : 40 * maxDepth ≤ workCap.toNat := Nat.mul_div_le _ 40
    have hm5 : 5 * maxDepth ≤ 2 ^ 61 := by have := workCap.isLt; omega
    have hm1 : (byteArr workPtr wb ⋆ (bytes srcPtr src ⋆ R)) mem :=
      bytes_to_byteArr_frame hwbFit (by fperm hm)
    rw [byteArr_split workPtr wb (off := 40 * maxDepth) (Nat.le_trans h40 hwbLe)] at hm1
    have hm1' : (byteArr workPtr (wb.take (40 * maxDepth)) ⋆
        (byteArr (workPtr + BitVec.ofNat 64 (40 * maxDepth))
          (wb.drop (40 * maxDepth)) ⋆ bytes srcPtr src ⋆ R)) mem := by fperm hm1
    obtain ⟨ws0, hws0, hm2⟩ := byteArr_to_array64_frame (5 * maxDepth)
      (by rw [List.length_take_of_le (Nat.le_trans h40 hwbLe)]; omega) (by omega) hm1'
    have hmdBv : workCap / 40#64 = BitVec.ofNat 64 maxDepth := BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_udiv, show (40#64).toNat = 40 from rfl, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) workCap.isLt)])
    have hneEmpty : (!bs.isEmpty) = true := by
      simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff]
      exact fun he => Nat.ne_of_gt hpos0 (hbsLen.symm.trans (congrArg List.length he))
    let ctx : CborValCtx srcPtr srcLen workPtr workCap src wb R Q :=
      ⟨hsLen, h40, hwbLe, hm5, hwbFit, hQ⟩
    have hPopFrames := hPopFrames_pin hPopFrames maxDepth srcLen.toNat
    have hPushFrame := hPushFrame_pin hPushFrame maxDepth srcLen.toNat
    sym =>
      fsteps_nogrp
      tactic =>
        refine wp_loop_inv (ts := [i64, i64])
          (fun (posCur, spCur, ()) m =>
            CborValInv srcPtr srcLen workPtr workCap src wb R posCur spCur m)
          (fun (posCur, _, ()) _ => srcLen.toNat - posCur.toNat)
          (fun _ _ => by
            sym => fsteps; tactic =>
              exact ⟨ws0, [], hws0, Nat.zero_le _, rfl,
                ⟨Nat.zero_le _, hws0, (fun _ h => by cases h), by simp⟩,
                (fun _ h => by cases h), by fperm hm2,
                by simp [cborValidDetDepth, hneEmpty, bs]⟩)
          (fun J ⟨posCur, spCur, ⟨⟩⟩ m
            ⟨wsCur, stkCur, hwsCur, hposLe, hspCur, hstkCur, hcsCur, hmCur, hrunEq⟩ ih => ?_)
        let doFail (hsn : cborStepDet maxDepth bs posCur.toNat stkCur = none) : Q (0#64, ()) m :=
          cborVal_doFail ctx posCur.toNat stkCur (by simpa [bs, maxDepth, hbsLen] using hrunEq)
            (by simpa [bs, maxDepth] using hsn) hwsCur hmCur
        let doPop {J' : Cont [i64, i64]}
            (hJ' : ∀ a b m', J (a, b, ()) m' →
              wp (rs := [i64]) Γ Q X (.jump J' (Arg.var a, Arg.var b, ())) m')
            (pEndNat : Nat) (hLe : pEndNat ≤ srcLen.toNat) (hGt : posCur.toNat < pEndNat)
            (hStep : cborStepDet maxDepth bs posCur.toNat stkCur = cborPopStep bs pEndNat stkCur) :=
          cborVal_wp_pop (X := X) (J := J) (J' := J') hPopFrames ctx hsFit hspCur hwsCur hstkCur
            hcsCur hmCur hrunEq hLe hGt hStep ih hJ'
        let doPush {J' : Cont [i64, i64]}
            (hJ' : ∀ a b m', J (a, b, ()) m' →
              wp (rs := [i64]) Γ Q X (.jump J' (Arg.var a, Arg.var b, ())) m')
            (kBv rBv csBv : BitVec 64) (hstkLt : stkCur.length < maxDepth)
            (hk : kBv.toNat ≤ 3) (hcsLe : csBv.toNat ≤ srcLen.toNat) (p1 : Nat)
            (hfrCs : csBv.toNat ≤ p1) (hp1Le : p1 ≤ srcLen.toNat) (hp1gt : posCur.toNat < p1)
            (hsStep : cborStepDet maxDepth bs posCur.toNat stkCur =
              some (p1, ⟨kBv.toNat, rBv.toNat, 0, 0, csBv.toNat⟩ :: stkCur, false)) :=
          cborVal_wp_push (X := X) (J := J) (J' := J') hPushFrame ctx hstkLt hspCur hk hcsLe
            hstkCur hcsCur hmCur hfrCs hp1Le hp1gt hrunEq hsStep ih hJ'
        by_cases hlt : posCur.toNat < srcLen.toNat
        · have hult : BitVec.ult posCur srcLen = true := by simp [BitVec.ult, hlt]
          sym =>
            fsteps_nogrp; fcall hDetHeadValid; fsteps_nogrp
            · tactic =>
                have hnone := Option.not_isSome_iff_eq_none.mp
                  (Bool.eq_false_iff.mp (ProofKit.bv64_ite_bool.1 hc))
                exact doFail (by simp [cborStepDet, bs, hnone])
            · tactic =>
                obtain ⟨mt, val, p1, hdec, hdecSrc, hposSrc, hmt, hvlt, hp1gt, hp1LeLen,
                  hp1Lt64, hmtToNat, hvalNat, hpEndNatEq⟩ := cborVal_head_facts hsLen hlt hc
                clear hm1 hm1' hm2 ws0 hws0 hm h0 hpos0
                have hmt8 : mt < 8 :=
                  hmt ▸ Nat.div_lt_of_lt_mul (src[posCur.toNat]'hposSrc).toNat_lt
                have hdepthIff := cborVal_depth_lt_iff hmdBv hspCur
                have hp1Nat := hpEndNatEq p1 hp1LeLen
                sym =>
                  fcall hDetHeadP1; fsteps_nogrp; fcall hDetHeadVal; fsteps_nogrp; fstep
                  ftactic => rw [cborByte_mt_eq src posCur.toNat hposSrc, hmt]
                  fcall hIsScalar
                  ftactic =>
                    by_cases hsc : mt ≤ 1 ∨ mt = 7
                    · simp only [hmtToNat, hsc, ↓reduceIte]
                      sym =>
                        fsteps_nogrp
                        tactic =>
                          exact doPop (fun _ _ _ h => by sym => fsteps; tactic => exact h)
                            p1 hp1LeLen hp1gt (cborStep_scalar hdec hsc)
                    · simp only [hmtToNat, hsc, ↓reduceIte]
                      rcases cborStep_mt_cases hmt8 hsc with rfl | rfl | rfl | rfl | rfl
                      · sym =>
                          fsteps
                          · tactic =>
                              exact doFail ((cborStep_mt2 hdec).1
                                (hbsLen.symm ▸ (bv64_sub_lt_iff hp1LeLen srcLen.isLt hvlt).mp hc))
                          · tactic =>
                              obtain ⟨hle, hp2LeLen, hp2Bv⟩ := cborVal_sub_ok hp1LeLen hvlt hc
                              rw [hp2Bv]
                              exact doPop (fun _ _ _ h => by sym => fsteps; tactic => exact h)
                                (p1 + val) hp2LeLen
                                (Nat.lt_of_lt_of_le hp1gt (Nat.le_add_right _ _))
                                ((cborStep_mt2 hdec).2 (hbsLen.symm ▸ hle))
                      · sym =>
                          fsteps
                          · tactic =>
                              exact doFail ((cborStep_mt3 hdec).1
                                (hbsLen.symm ▸ (bv64_sub_lt_iff hp1LeLen srcLen.isLt hvlt).mp hc))
                          · tactic =>
                              obtain ⟨hle, hp2LeLen, hp2Bv⟩ := cborVal_sub_ok hp1LeLen hvlt hc
                              sym =>
                                fcall hUtf8Range; fsteps
                                · tactic =>
                                    rw [Nat.mod_eq_of_lt hp1Lt64, Nat.mod_eq_of_lt hvlt] at hc
                                    have huf : validUtf8 (sliceRange bs p1 (p1 + val)) = false := by
                                      rw [sliceRange_take_prefix src srcLen.toNat p1 _ hp2LeLen]
                                      exact ProofKit.bv64_ite_bool.1 hc
                                    exact doFail ((cborStep_mt3 hdec).2.1 (hbsLen.symm ▸ hle) huf)
                                · tactic =>
                                    rw [Nat.mod_eq_of_lt hp1Lt64, Nat.mod_eq_of_lt hvlt] at hc
                                    have hut : validUtf8 (sliceRange bs p1 (p1 + val)) = true := by
                                      rw [sliceRange_take_prefix src srcLen.toNat p1 _ hp2LeLen]
                                      exact ProofKit.bv64_ite_bool.2 hc
                                    rw [hp2Bv]
                                    exact doPop (fun _ _ _ h => by sym => fsteps; tactic => exact h)
                                      (p1 + val) hp2LeLen
                                      (Nat.lt_of_lt_of_le hp1gt (Nat.le_add_right _ _))
                                      ((cborStep_mt3 hdec).2.2 (hbsLen.symm ▸ hle) hut)
                      · sym =>
                          fsteps
                          · tactic =>
                              have hv0 : val = 0 := hvalNat ▸ congrArg BitVec.toNat hc
                              exact doPop (fun _ _ _ h => by sym => fsteps; tactic => exact h)
                                p1 hp1LeLen hp1gt ((cborStep_mt4 hdec).1 hv0)
                          · tactic =>
                              exact doFail ((cborStep_mt4 hdec).2.1
                                (cborVal_val_ne0 hvalNat (by assumption))
                                (hbsLen.symm ▸ (bv64_sub_lt_iff hp1LeLen srcLen.isLt hvlt).mp hc))
                          · tactic =>
                              exact doFail ((cborStep_mt4 hdec).2.2.1
                                (cborVal_val_ne0 hvalNat (by assumption))
                                (fun h => hdepthIff.mp h hc))
                          · tactic =>
                              have hvNe0 := cborVal_val_ne0 hvalNat (by assumption)
                              have hle := hbsLen.symm ▸
                                (cborVal_sub_ok hp1LeLen hvlt (by assumption)).1
                              have hstkLt : stkCur.length < maxDepth := hdepthIff.mpr hc
                              exact doPush (fun _ _ _ h => by sym => fsteps; tactic => exact h)
                                0#64 (BitVec.ofNat 64 val) 0#64 hstkLt
                                (Nat.zero_le _) (Nat.zero_le _) p1 (Nat.zero_le _) hp1LeLen hp1gt
                                (by rw [show (0#64).toNat = 0 from rfl, hvalNat]
                                    exact (cborStep_mt4 hdec).2.2.2 hvNe0 hle hstkLt)
                      · sym =>
                          fsteps
                          · tactic =>
                              have hv0 : val = 0 := hvalNat ▸ congrArg BitVec.toNat hc
                              exact doPop (fun _ _ _ h => by sym => fsteps; tactic => exact h)
                                p1 hp1LeLen hp1gt ((cborStep_mt5 hdec).1 hv0)
                          · tactic =>
                              exact doFail ((cborStep_mt5 hdec).2.1
                                (cborVal_val_ne0 hvalNat (by assumption))
                                (hbsLen.symm ▸ (bv64_sub_ushr1_lt_iff hp1LeLen hvlt).mp hc))
                          · tactic =>
                              exact doFail ((cborStep_mt5 hdec).2.2.1
                                (cborVal_val_ne0 hvalNat (by assumption))
                                (fun h => hdepthIff.mp h hc))
                          · tactic =>
                              have hvNe0 := cborVal_val_ne0 hvalNat (by assumption)
                              have hle := hbsLen.symm ▸ Decidable.not_not.mp
                                (mt (bv64_sub_ushr1_lt_iff hp1LeLen hvlt).mpr (by assumption))
                              have hstkLt : stkCur.length < maxDepth := hdepthIff.mpr hc
                              exact doPush (fun _ _ _ h => by sym => fsteps; tactic => exact h)
                                1#64 (BitVec.ofNat 64 val) (BitVec.ofNat 64 p1) hstkLt
                                (by decide) (by rw [hp1Nat]; exact hp1LeLen) p1
                                (by rw [hp1Nat]; exact le_refl _) hp1LeLen hp1gt
                                (by rw [show (1#64).toNat = 1 from rfl, hvalNat, hp1Nat]
                                    exact (cborStep_mt5 hdec).2.2.2 hvNe0 hle hstkLt)
                      · sym =>
                          fsteps
                          · tactic =>
                              rw [Nat.mod_eq_of_lt hp1Lt64] at hc
                              exact doFail ((cborStep_mt6 hdec).1 (hbsLen.symm ▸ Nat.not_lt.mpr hc))
                          · tactic =>
                              exact doFail ((cborStep_mt6 hdec).2.1 (fun h => hdepthIff.mp h hc))
                          · tactic =>
                              have hlt' : ¬ srcLen.toNat ≤ p1 % 2 ^ 64 := by assumption
                              rw [Nat.mod_eq_of_lt hp1Lt64] at hlt'
                              have hstkLt : stkCur.length < maxDepth := hdepthIff.mpr hc
                              exact doPush (fun _ _ _ h => by sym => fsteps; tactic => exact h)
                                0#64 1#64 0#64 hstkLt (Nat.zero_le _) (Nat.zero_le _)
                                p1 (Nat.zero_le _) hp1LeLen hp1gt
                                ((cborStep_mt6 hdec).2.2 (hbsLen.symm ▸ Nat.lt_of_not_le hlt')
                                  hstkLt)
        · have heq := ProofKit.nat_eq_of_le_not_lt hposLe hlt
          have hultF : BitVec.ult posCur srcLen = false := by simp [BitVec.ult, hlt]
          have hf : cborValidDetDepth maxDepth bs = false := by
            rw [← hrunEq, show bs.length - posCur.toNat + 1 = 1 by rw [hbsLen, heq, Nat.sub_self]]
            unfold cborRunDet
            have hnone := Option.not_isSome_iff_eq_none.mp
              (by simpa [bs] using cborDecodeDetHeadAt_isSome_ge hsLen (Nat.le_of_eq heq.symm))
            simp [cborStepDet, hnone]
          sym => fsteps; tactic =>
            exact cborValidateDet_exit_ret (Nat.le_trans h40 hwbLe) hwbFit hwsCur hmCur rfl hf hQ

end

end LeanQbe.T.Examples.Codecs
