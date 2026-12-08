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
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Arith
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.C0Grind
meta import LeanQbe.T.Logic.C0Grind

/-!
# Verified Deterministic CBOR Codec Separation-Logic Proofs (`Codecs.CborProofs2`)

Decoder header validation, byte/text decoding, frame-stack popping, and
full RFC 8949 deterministic CBOR validation WP proofs (`<= std3`).
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option framecalc.check true

namespace LeanQbe.T.Examples.Codecs

open Std Std.ExtHashMap LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.RegionBytes

public section

theorem cborDetHeadValid_wp (Γ : Env) (hExtLen : Γ.Has "cbor_ext_len" cborExtLenSpec)
    (hReadBe : Γ.Has "cbor_read_be" cborReadBeSpec) (hFloat : Γ.Has "cbor_float_ok" cborFloatOkSpec)
    (hExtMin : Γ.Has "cbor_ext_min" cborExtMinSpec) :
    ∀ xs m Q X, cborDetHeadValidSpec xs m Q X → Func.wp Γ cbor_det_head_valid_body xs m Q X := by
  rintro ⟨srcPtr, pos, srcLen, ⟨⟩⟩ mem Q X ⟨src, R, hsLen, hsFit, hm, hQ⟩
  unfold Func.wp cbor_det_head_valid_body
  sym =>
    fsteps_nogrp
    · tactic => simpa [cborDecodeDetHeadAt_isSome_ge hsLen (by omega)] using hQ
    · tactic =>
        have hpos : pos.toNat < srcLen.toNat := by omega
        have hlt_src : pos.toNat < (src.take srcLen.toNat).length := by
          rw [List.length_take_of_le hsLen]; exact hpos
        have hb0 : (src.take srcLen.toNat)[pos.toNat]'hlt_src = src[pos.toNat]'(by omega) :=
          List.getElem_take
        dsimp +zetaDelta only at hc
        simp only [FC.ofInt_ofBytes_take1 src pos.toNat (by omega), bv64_and31_toNat] at hc
        have hsome : (cborDecodeDetHeadAt (src.take srcLen.toNat) pos.toNat).isSome = true := by
          unfold cborDecodeDetHeadAt; rw [dite_eq_left hlt_src]; simp [hb0, hc]
        rwa [hsome] at hQ
    · tactic =>
        have hpos : pos.toNat < srcLen.toNat := by omega
        have hlt_src : pos.toNat < (src.take srcLen.toNat).length := by
          rw [List.length_take_of_le hsLen]; exact hpos
        have hlt_orig : pos.toNat < src.length := by omega
        have hb0 : (src.take srcLen.toNat)[pos.toNat]'hlt_src = src[pos.toNat]'hlt_orig :=
          List.getElem_take
        have hmtEq := u8_bv64_div32 src[pos.toNat]; have haiEq := bv64_and31_toNat src[pos.toNat]
        have htkLen : (src.take srcLen.toNat).length = srcLen.toNat := List.length_take_of_le hsLen
        sym =>
          fcall hExtLen; fsteps_nogrp
          · tactic =>
              dsimp +zetaDelta only at *
              simp only [FC.ofInt_ofBytes_take1 src pos.toNat hlt_orig] at *
              have hai : ¬ src[pos.toNat].toNat % 32 < 24 := by
                have := (by assumption : ¬ (BitVec.setWidth 64 _ &&& 31#64).toNat < 24)
                rwa [haiEq] at this
              have h27 := cborExtLen_eq0_gt27 src[pos.toNat] hai (by assumption)
              have hnone : (cborDecodeDetHeadAt (src.take srcLen.toNat) pos.toNat).isSome = false :=
                by
                unfold cborDecodeDetHeadAt; rw [dite_eq_left hlt_src]; simp [hb0, hai, h27]
              rwa [hnone] at hQ
          · tactic =>
              dsimp +zetaDelta only at *
              simp only [FC.ofInt_ofBytes_take1 src pos.toNat hlt_orig] at *
              have hai : ¬ src[pos.toNat].toNat % 32 < 24 := by
                have := (by assumption : ¬ (BitVec.setWidth 64 _ &&& 31#64).toNat < 24)
                rwa [haiEq] at this
              rcases cborExtLen_ne0_bounds src[pos.toNat] hai (by assumption) with
                ⟨hge24, hle27, _, _, _⟩
              have hc2 := bv64_extLen_lt_elim src[pos.toNat] hge24 hle27 (by assumption)
              rw [bv64_sub_sub1_eq hpos] at hc2
              have hno
                : ¬ pos.toNat + 1 + cborArgBytes (src[pos.toNat].toNat % 32) ≤ srcLen.toNat := by
                omega
              have hnone : (cborDecodeDetHeadAt (src.take srcLen.toNat) pos.toNat).isSome = false :=
                by
                unfold cborDecodeDetHeadAt; rw [dite_eq_left hlt_src]
                simp [hb0, hai, hle27, htkLen, hno]
              rwa [hnone] at hQ
          · tactic =>
              dsimp +zetaDelta only at *
              simp only [FC.ofInt_ofBytes_take1 src pos.toNat hlt_orig] at *
              have hai : ¬ src[pos.toNat].toNat % 32 < 24 := by
                have := (by assumption : ¬ (BitVec.setWidth 64 _ &&& 31#64).toNat < 24)
                rwa [haiEq] at this
              rcases cborExtLen_ne0_bounds src[pos.toNat] hai (by assumption) with
                ⟨hge24, hle27, hkpos, hk8, hamin⟩
              have hc2 := bv64_extLen_not_lt_elim src[pos.toNat] hge24 hle27 (by assumption)
              rw [bv64_sub_sub1_eq hpos] at hc2
              have hbound
                : pos.toNat + 1 + cborArgBytes (src[pos.toNat].toNat % 32) ≤ srcLen.toNat := by
                omega
              have htake := sliceRange_take_prefix src srcLen.toNat (pos.toNat + 1)
                (pos.toNat + 1 + cborArgBytes (src[pos.toNat].toNat % 32)) hbound
              have hvlt : decodeBeNat (sliceRange src (pos.toNat + 1)
                  (pos.toNat + 1 + cborArgBytes (src[pos.toNat].toNat % 32))) < 2 ^ 64 :=
                decodeBeNat_lt_u64 (by rw [sliceRange_len src _ _ (by omega) (by omega)]; omega)
              have hp1 : (pos + 1#64).toNat = pos.toNat + 1 := bv64_add1_toNat (by omega)
              have hp1m : (pos.toNat + (OfNat.ofNat 1 : Nat)) % 2 ^ 64 = pos.toNat + 1 :=
                Nat.mod_eq_of_lt (by have := srcLen.isLt; change pos.toNat + 1 < 2 ^ 64; omega)
              have hkm : cborArgBytes (src[pos.toNat].toNat % 32) % 2 ^ 64 =
                  cborArgBytes (src[pos.toNat].toNat % 32) := Nat.mod_eq_of_lt (by omega)
              let v := decodeBeNat (sliceRange src (pos.toNat + 1)
                (pos.toNat + 1 + cborArgBytes (src[pos.toNat].toNat % 32)))
              have hExtB : bv64_extLen_toNat src[pos.toNat] hge24 hle27 =
                  bv64_extLen_toNat src[pos.toNat] hge24 hle27 := rfl
              sym =>
                fcall hReadBe; fsteps_nogrp
                · tactic =>
                    obtain ⟨h24e, hspec⟩ := cborDetHeadAt_mt7_ai24_isSome src pos.toNat srcLen.toNat
                      hsLen hlt_orig hlt_src hb0 hmtEq haiEq (by assumption) (by assumption)
                          hbound htake
                    have hv32 : v < 32 := by
                      rw [show BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 31) = 31#64 from rfl,
                        bv64_extLen_toNat src[pos.toNat] hge24 hle27, hp1m,
                        Nat.mod_eq_of_lt hvlt, show OfNat.ofNat 32 % 2 ^ 64 = 32 from by decide]
                            at hc
                      exact hc
                    rw [hspec, decide_eq_true (by simpa [v, h24e, cborArgBytes] using hv32)] at hQ
                    exact hQ
                · tactic =>
                    obtain ⟨h24e, hspec⟩ := cborDetHeadAt_mt7_ai24_isSome src pos.toNat srcLen.toNat
                      hsLen hlt_orig hlt_src hb0 hmtEq haiEq (by assumption) (by assumption)
                          hbound htake
                    have hv32 : ¬ v < 32 := by
                      rw [show BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 31) = 31#64 from rfl,
                        bv64_extLen_toNat src[pos.toNat] hge24 hle27, hp1m,
                        Nat.mod_eq_of_lt hvlt, show OfNat.ofNat 32 % 2 ^ 64 = 32 from by decide]
                            at hc
                      exact hc
                    rw [hspec, decide_eq_false (by simpa [v, h24e, cborArgBytes] using hv32)] at hQ
                    exact hQ
                · fcall hFloat; fsteps_nogrp; tactic =>
                    have hm7 : src[pos.toNat].toNat / 32 = 7 := by
                      have := congrArg BitVec.toNat (by assumption : _ = _)
                      rw [show (OfNat.ofNat 5 : Nat) = 5 from rfl, hmtEq] at this; simpa using this
                    have haiBv : BitVec.setWidth 64 src[pos.toNat].toBitVec &&& 31#64 =
                        BitVec.ofNat 64 (src[pos.toNat].toNat % 32) := BitVec.eq_of_toNat_eq (by
                      simp [haiEq, Nat.mod_eq_of_lt (by omega : src[pos.toNat].toNat % 32 < 2 ^
                          64)])
                    have ha25 : src[pos.toNat].toNat % 32 = 25 ∨ src[pos.toNat].toNat % 32 = 26 ∨
                        src[pos.toNat].toNat % 32 = 27 := by
                      have hne24 : src[pos.toNat].toNat % 32 ≠ 24 := fun h =>
                        (by assumption : _ ≠ _) (BitVec.eq_of_toNat_eq (by
                          rw [show BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 31) = 31#64 from rfl]
                          simp [haiEq, h]))
                      omega
                    have hbSrc : pos.toNat + 1 +
                        cborArgBytes ((src.take srcLen.toNat)[pos.toNat].toNat % 32) ≤
                        (src.take srcLen.toNat).length := by rw [hb0, htkLen]; exact hbound
                    have hfSpec := cborDecodeDetHeadAt_mt7_float (src.take srcLen.toNat) pos.toNat
                      hlt_src (by rw [hb0]; exact hm7) (by rw [hb0]; exact ha25) hbSrc
                    simp only [hb0] at hfSpec; rw [hfSpec] at hQ; change Q _ mem
                    rcases ha25 with ha | ha | ha <;>
                      (have hbd := hbound; simp [ha, cborArgBytes] at hbd; rw [haiBv]
                       simp only [ha, BitVec.toNat_ofNat, hp1, cborArgBytes] at hQ ⊢
                       rw [sliceRange_take_prefix src srcLen.toNat (pos.toNat + 1) _ hbd] at hQ
                       simpa [ha, hge24, hle27, cborArgBytes, UInt64.ofNat] using hQ)
                · fcall hExtMin; fsteps_nogrp
                  · tactic =>
                      have hne7 : BitVec.setWidth 64 src[pos.toNat].toBitVec >>> 5 ≠ 7#64 :=
                        (by assumption)
                      have hspec :=
                        cborDetHeadAt_ext_isSome src pos.toNat srcLen.toNat hsLen hlt_orig
                        hlt_src hb0 hmtEq hne7 hai hle27 hbound htake
                      have hlow : v < cborArgMin (src[pos.toNat].toNat % 32) := by
                        rw [show BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 31) = 31#64 from rfl,
                          bv64_extLen_toNat src[pos.toNat] hge24 hle27, hp1m, Nat.mod_eq_of_lt
                              hvlt] at hc
                        simpa [hne7, haiEq, hge24, hle27, Nat.mod_eq_of_lt hamin] using hc
                      rw [hspec, decide_eq_true hlow] at hQ; exact hQ
                  · tactic =>
                      have hne7 : BitVec.setWidth 64 src[pos.toNat].toBitVec >>> 5 ≠ 7#64 :=
                        (by assumption)
                      have hspec :=
                        cborDetHeadAt_ext_isSome src pos.toNat srcLen.toNat hsLen hlt_orig
                        hlt_src hb0 hmtEq hne7 hai hle27 hbound htake
                      have hnotlow : ¬ v < cborArgMin (src[pos.toNat].toNat % 32) := by
                        rw [show BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 31) = 31#64 from rfl,
                          bv64_extLen_toNat src[pos.toNat] hge24 hle27, hp1m, Nat.mod_eq_of_lt
                              hvlt] at hc
                        simpa [hne7, haiEq, hge24, hle27, Nat.mod_eq_of_lt hamin] using hc
                      rw [hspec, decide_eq_false hnotlow] at hQ; exact hQ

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
                simp [bne_iff_ne.mpr (by omega : mt ≠ emt)]

private theorem cborDecodeBytes_cap_fail {emt : Nat} {enc payload : List UInt8} {dstCap : Nat}
    {dst : List UInt8} (hdec : cborDecodeHead enc = some (emt, payload.length, payload))
    (hnc : ¬ payload.length ≤ dstCap) :
    (match cborDecodeBytes emt enc with
     | some p => if p.length ≤ dstCap then 0xffffffffffffffff#64 = BitVec.ofNat 64 p.length ∧
         dst.take p.length = p else 0xffffffffffffffff#64 = 0xffffffffffffffff#64 ∧ dst = dst
     | none => 0xffffffffffffffff#64 = 0xffffffffffffffff#64 ∧ dst = dst) := by
  unfold cborDecodeBytes
  by_cases hbad : (emt != 2 && emt != 3) = true
  · simp [hbad]
  · simp only [hbad, ↓reduceIte, hdec, bne_self_eq_false, Bool.false_or, Bool.false_eq_true]
    by_cases h3 : (emt == 3 && !validUtf8 payload) = true <;> simp [h3, hnc]

private theorem cborDecodeBytes_none_eq {emt : Nat} {enc : List UInt8}
    (h : cborDecodeBytes emt enc = none) {dstCap : Nat} {dst : List UInt8} :
    (match cborDecodeBytes emt enc with
     | some p => if p.length ≤ dstCap then 0xffffffffffffffff#64 = BitVec.ofNat 64 p.length ∧
         dst.take p.length = p else 0xffffffffffffffff#64 = 0xffffffffffffffff#64 ∧ dst = dst
     | none => 0xffffffffffffffff#64 = 0xffffffffffffffff#64 ∧ dst = dst) := by simp [h]

private theorem cborDecodeBytes_copy_match {src dst dst' : List UInt8}
    {srcLen dstCap hlen val emt : Nat} (hmt : emt = 2 ∨ emt = 3) (hsLen : srcLen ≤ src.length)
    (hdec : cborDecodeHead (src.take srcLen) = some (emt, val, (src.take srcLen).drop hlen))
    (hdstLen : (src.take srcLen).drop hlen = sliceRange src hlen (hlen + val))
    (hvlen : val = srcLen - hlen) (hcap : val ≤ dstCap) {rc : BitVec 64}
    (hcopy : let seg := sliceRange src hlen (hlen + val)
      if BitVec.ofNat 64 emt == 3#64 && !validUtf8 seg then rc = 0xffffffffffffffff#64 ∧ dst' = dst
      else rc = BitVec.ofNat 64 val ∧ dst'.take val = seg) :
    (match cborDecodeBytes emt (src.take srcLen) with
     | some p => if p.length ≤ dstCap then rc = BitVec.ofNat 64 p.length ∧ dst'.take p.length = p
                 else rc = 0xffffffffffffffff#64 ∧ dst' = dst
     | none => rc = 0xffffffffffffffff#64 ∧ dst' = dst) := by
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
  have hsub : (srcLen - 1#64).toNat = srcLen.toNat - 1 := by
    rw [BitVec.toNat_sub, show (1#64).toNat = 1 from rfl]; omega
  exact ⟨hmtSame, hai, by rw [htk]; simp [cborDecodeHead, hai, hmtSame], hsub⟩

private theorem bv64_sub_add1_eq {srcLen : BitVec 64} {k : Nat} (hle : 1 + k ≤ srcLen.toNat) :
    srcLen - (BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 1) + BitVec.ofNat 64 k) =
      BitVec.ofNat 64 (srcLen.toNat - (1 + k)) := by
  have h64 : 1 + k < 2 ^ 64 := lt_of_le_of_lt hle srcLen.isLt; have hk64 : k < 2 ^ 64 := by omega
  have hs : 1#64 + BitVec.ofNat 64 k = BitVec.ofNat 64 (1 + k) := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_add, show (1#64).toNat = 1 from rfl, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hk64, Nat.mod_eq_of_lt h64])
  have hleBv : BitVec.ofNat 64 (1 + k) ≤ srcLen := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64]; exact hle
  rw [show BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 1) = 1#64 from rfl, hs]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le hleBv, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt (by have := srcLen.isLt; omega)]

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
  have hnl
    : ¬ decodeBeNat (rest.take (cborArgBytes (b0.toNat % 32))) < cborArgMin (b0.toNat % 32) := by
    rwa [← hvDef]
  exact ⟨by
    rw [← hdrop, htk]
    simp [cborDecodeHead, hai, hle27, hrnlt, hnl, hmtSame, hmtnf7, hvDef],
    by simp [List.length_take_of_le hsLen]⟩

private theorem cborDecBytes_ext_eq_val {srcLen : BitVec 64} {k v
  : Nat} (hle : 1 + k ≤ srcLen.toNat)
    (hvlt : v < 2 ^ 64) (hc : BitVec.ofNat 64 (srcLen.toNat - (1 + k)) = BitVec.ofNat 64 v) :
    srcLen.toNat - (1 + k) = v := by
  simpa [Nat.mod_eq_of_lt hvlt,
    Nat.mod_eq_of_lt (by have := srcLen.isLt; omega : srcLen.toNat - (1 + k) < 2 ^ 64)] using
    congrArg BitVec.toNat hc

private theorem cborDecBytes_seg_eq {src : List UInt8} {srcLen hlen val : Nat}
    (hsLen : srcLen ≤ src.length) (hle : hlen + val ≤ srcLen) (hv : val = srcLen - hlen) :
    (src.take srcLen).drop hlen = sliceRange src hlen (hlen + val) := by
  rw [← sliceRange_take_prefix src srcLen hlen (hlen + val) (by omega)]; unfold sliceRange
  have hl : ((src.take srcLen).drop hlen).length = val := by
    simp [List.length_take_of_le hsLen, hv]
  rw [show hlen + val - hlen = ((src.take srcLen).drop hlen).length by omega, List.take_length]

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
      have hs0 : 0 < src.length := by omega
      cases htk : src.take srcLen.toNat with
      | nil =>
          have htl := congrArg List.length htk
          rw [List.length_take_of_le hsLen] at htl
          simp at htl; omega
      | cons b0 rest =>
          have hrl : rest.length = srcLen.toNat - 1 := by
            have := congrArg List.length htk
            simp only [List.length_take_of_le hsLen, List.length_cons] at this; omega
          have hb0 : src[0]'hs0 = b0 := Option.some.inj (by
            have hg := congrArg (·[0]?) htk
            simpa [List.getElem?_eq_getElem hs0, List.getElem?_take, hspos] using hg)
          have haiEq := bv64_and31_toNat b0
          have hmtBv : BitVec.setWidth 64 b0.toBitVec >>> 5 = BitVec.ofNat 64 (b0.toNat / 32) :=
            BitVec.eq_of_toNat_eq (by have := b0.toNat_lt; simp [u8_bv64_div32 b0,
              Nat.mod_eq_of_lt (by omega : b0.toNat / 32 < 2 ^ 64)])
          sym =>
            fcall hIsBm; fsteps_nogrp
            · tactic =>
                dsimp +zetaDelta only at *; simp only [ofInt_ofBytes_head src hs0, hb0] at *
                have hne : b0.toNat / 32 ≠ expectedMt.toNat := fun h =>
                  (by assumption : _ ≠ expectedMt) (by rw [hmtBv]; exact BitVec.eq_of_toNat_eq (by
                      simp [h]))
                exact failNone (by rw [htk]; exact cborDecodeBytes_bad_mt hne)
            · tactic =>
                dsimp +zetaDelta only at *; simp only [ofInt_ofBytes_head src hs0, hb0] at *
                obtain ⟨_, _, hdec, hsub⟩ :=
                  cborDecBytes_small_ctx htk hspos (by assumption) (by assumption)
                have hne : srcLen.toNat - 1 ≠ b0.toNat % 32 := fun h =>
                  (by assumption : _ ≠ _) (BitVec.eq_of_toNat_eq (by simp [hsub, haiEq, h]))
                exact failNone (by unfold cborDecodeBytes; simp [hdec, hrl, hne, hmtnf])
            · tactic =>
                dsimp +zetaDelta only at *; simp only [ofInt_ofBytes_head src hs0, hb0] at *
                obtain ⟨hmtSame, hai, _, hsub⟩ :=
                  cborDecBytes_small_ctx htk hspos (by assumption) (by assumption)
                have heq : srcLen.toNat - 1 = b0.toNat % 32 := by
                  have h1c := congrArg BitVec.toNat (by assumption : _ = _)
                  rw [show BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 1) = 1#64 from rfl] at h1c
                  simpa [hsub, haiEq] using h1c
                have hnc : ¬ b0.toNat % 32 ≤ dstCap.toNat := by
                  have := (by assumption : dstCap.toNat < _); simp [haiEq] at this; omega
                have hdec
                  : cborDecodeHead (src.take srcLen.toNat) = some (expectedMt.toNat, rest.length,
                      rest) := by
                  rw [htk, hrl, heq]; simp [cborDecodeHead, hai, hmtSame]
                exact hQ 0xffffffffffffffff#64 dst mem rfl (cborDecodeBytes_cap_fail hdec (by
                    omega)) hm
            · tactic =>
                dsimp +zetaDelta only at *; simp only [ofInt_ofBytes_head src hs0, hb0] at *
                obtain ⟨_, _, hdec, hsub⟩ :=
                  cborDecBytes_small_ctx htk hspos (by assumption) (by assumption)
                have heq : srcLen.toNat - 1 = b0.toNat % 32 := by
                  have h1c := congrArg BitVec.toNat (by assumption : _ = _)
                  rw [show BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 1) = 1#64 from rfl] at h1c
                  simpa [hsub, haiEq] using h1c
                have hcapOk : b0.toNat % 32 ≤ dstCap.toNat := by
                  have := (by assumption : ¬ dstCap.toNat < _); simp [haiEq] at this; omega
                have hseg := cborDecBytes_seg_eq hsLen (by omega) heq.symm
                have hai64
                  : BitVec.setWidth 64 b0.toBitVec &&& 31#64 = BitVec.ofNat 64 (b0.toNat % 32) :=
                  BitVec.eq_of_toNat_eq (by
                    simp [haiEq, Nat.mod_eq_of_lt (by omega : b0.toNat % 32 < 2 ^ 64)])
                sym => fcall hBytesCopy; fsteps_nogrp; tactic =>
                  rename_i rc dst' m' hdl hcopy
                  rw [hai64, show (1#64).toNat = 1 from rfl, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega), (bv64_ofNat_toNat expectedMt).symm] at hcopy
                  exact hQ rc dst' m' hdl (cborDecodeBytes_copy_match hmtn hsLen
                    (by rw [show (src.take srcLen.toNat).drop 1 = rest by rw [htk]; rfl]; exact
                      hdec)
                    hseg heq.symm hcapOk hcopy) (by framecalc using hm)
            · tactic =>
                dsimp +zetaDelta only at *; simp only [ofInt_ofBytes_head src hs0, hb0] at *
                have hmtSame : b0.toNat / 32 = expectedMt.toNat := by
                  have hmc := congrArg BitVec.toNat (by assumption : _ = expectedMt)
                  rw [show (OfNat.ofNat 5 : Nat) = 5 from rfl, u8_bv64_div32 b0] at hmc; exact hmc
                have hai : ¬ b0.toNat % 32 < 24 := by
                  have := (by assumption : ¬ (BitVec.setWidth 64 _ &&& 31#64).toNat < _)
                  simpa [haiEq] using this
                have hm7f : (b0.toNat / 32 == 7) = false :=
                  beq_false_of_ne (by rcases hmtn with he | he <;> omega)
                sym =>
                  fcall hExtLen; fsteps_nogrp
                  · tactic =>
                      have h27 := cborExtLen_eq0_gt27 b0 hai (by assumption)
                      exact failNone (by rw [htk]; simp [cborDecodeBytes, cborDecodeHead, hai,
                          h27, hmtnf])
                  · tactic =>
                      rcases cborExtLen_ne0_bounds b0 hai (by assumption) with ⟨hge24, hle27, _,
                          _, _⟩
                      have hc2 := bv64_extLen_lt_elim b0 hge24 hle27 (by assumption)
                      rw [show (OfNat.ofNat 1 : Nat) % 2 ^ 64 = 1 from rfl] at hc2
                      have hrlt : rest.length < cborArgBytes (b0.toNat % 32) := by
                        have := srcLen.isLt; omega
                      exact failNone (by rw [htk]; simp [cborDecodeBytes, cborDecodeHead, hai,
                          hle27, hrlt, hmtnf, hm7f])
                  · tactic =>
                      rcases cborExtLen_ne0_bounds b0 hai (by assumption) with
                        ⟨hge24, hle27, hkpos, hk8, hamin⟩
                      have hc2 := bv64_extLen_not_lt_elim b0 hge24 hle27 (by assumption)
                      rw [show (OfNat.ofNat 1 : Nat) % 2 ^ 64 = 1 from rfl] at hc2
                      have hslt := srcLen.isLt
                      have hgeK : cborArgBytes (b0.toNat % 32) ≤ rest.length := by omega
                      have hrnlt : ¬ rest.length < cborArgBytes (b0.toNat % 32) := by omega
                      have hsl : sliceRange src 1 (1 + cborArgBytes (b0.toNat % 32)) =
                          rest.take (cborArgBytes (b0.toNat % 32)) := by
                        simpa [htk] using sliceRange_1_drop src srcLen.toNat
                          (cborArgBytes (b0.toNat % 32)) hsLen (by omega)
                      let v := decodeBeNat (rest.take (cborArgBytes (b0.toNat % 32)))
                      have hvlt : v < 2 ^ 64 := decodeBeNat_lt_u64 (by simp; omega)
                      have hmtNe7 : b0.toNat / 32 ≠ 7 := by rcases hmtn with he | he <;> omega
                      have hmtnf7 : (expectedMt.toNat == 7) = false := by
                        rcases hmtn with he | he <;> simp [he]
                      have h1m : (OfNat.ofNat 1 : Nat) % 2 ^ 64 = 1 := rfl
                      have hk64m
                        : cborArgBytes (b0.toNat % 32) % 2 ^ 64 = cborArgBytes (b0.toNat % 32) :=
                        Nat.mod_eq_of_lt (by omega)
                      have hvEq
                        : decodeBeNat (sliceRange src 1 (1 + cborArgBytes (b0.toNat % 32))) = v :=
                          by
                        simp [hsl, v]
                      have hsubBv :=
                        bv64_sub_add1_eq (srcLen := srcLen) (k := cborArgBytes (b0.toNat % 32))
                            (by omega)
                      have hkAdd : (1#64 + BitVec.ofNat 64 (cborArgBytes (b0.toNat % 32))).toNat =
                          1 + cborArgBytes (b0.toNat % 32) := by
                        rw [BitVec.toNat_add, show (1#64).toNat = 1 from rfl, BitVec.toNat_ofNat,
                          hk64m, Nat.mod_eq_of_lt (by omega)]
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
                              fun h => hc (BitVec.eq_of_toNat_eq (by simp [h, Nat.mod_eq_of_lt
                                  hvlt]))
                            exact failNone (by unfold cborDecodeBytes; simp [hdec, hremLen, hne,
                                hmtnf])
                        · tactic =>
                            rename_i hcMin hcEq
                            simp only [hkBv, hMinBv, h1m, BitVec.toNat_ofNat, hk64m, hvEq,
                              Nat.mod_eq_of_lt hvlt, Nat.mod_eq_of_lt hamin, hsubBv]
                              at hcMin hcEq hc
                            obtain ⟨hdec, hremLen⟩ :=
                              cborDecBytes_ext_ctx (v := v) hsLen htk hmtSame hmtnf7 hai hle27
                                  hrnlt rfl hcMin
                            have heq := cborDecBytes_ext_eq_val (by omega) hvlt hcEq
                            rw [← heq, ← hremLen] at hdec
                            exact hQ 0xffffffffffffffff#64 dst mem rfl (cborDecodeBytes_cap_fail
                                hdec (by omega)) hm
                        · tactic =>
                            rename_i hcMin hcEq
                            simp only [hkBv, hMinBv, h1m, BitVec.toNat_ofNat, hk64m, hvEq,
                              Nat.mod_eq_of_lt hvlt, Nat.mod_eq_of_lt hamin, hsubBv]
                              at hcMin hcEq hc
                            obtain ⟨hdec, _⟩ :=
                              cborDecBytes_ext_ctx (v := v) hsLen htk hmtSame hmtnf7 hai hle27
                                  hrnlt rfl hcMin
                            have heq := cborDecBytes_ext_eq_val (by omega) hvlt hcEq
                            have hcapOk : v ≤ dstCap.toNat := by omega
                            have hseg := cborDecBytes_seg_eq hsLen (by omega) heq.symm
                            sym => fcall hBytesCopy; fsteps_nogrp; tactic =>
                              rename_i rc dst' m' hdl hcopy
                              simp only [hkBv, hkAdd, BitVec.toNat_ofNat, hk64m, hvEq,
                                  Nat.mod_eq_of_lt hvlt] at hcopy
                              rw [(bv64_ofNat_toNat expectedMt).symm] at hcopy
                              exact hQ rc dst' m' hdl
                                (cborDecodeBytes_copy_match hmtn hsLen hdec hseg heq.symm hcapOk
                                  hcopy)
                                (by framecalc using hm)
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
  have h5n64 : 5 * n < 2 ^ 64 := by omega
  have hnk64 : 5 * n + k < 2 ^ 64 := by omega
  have hmul64 : (5 * n + k) * 8 < 2 ^ 64 := by omega
  have h1 : (BitVec.ofNat 64 (5 * n) + BitVec.ofNat 64 k).toNat = 5 * n + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h5n64,
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt hnk64]
  exact ⟨by rw [BitVec.toNat_mul, h1, show (8#64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt hmul64, Nat.mul_div_cancel _ (by decide)],
    by rw [Nat.mod_eq_of_lt hnk64, show 8 % 2 ^ 64 = 8 from by decide,
      Nat.mod_eq_of_lt hmul64, Nat.mul_div_cancel _ (by decide)]⟩

private theorem list_getElem_congr_idx {α : Type _} {xs : List α} {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) (h : i = j) : xs[i]'hi = xs[j]'hj := by
  subst h; rfl

private theorem list_set_congr_idx {α : Type _} {xs : List α} {i j : Nat} {v : α} (h : i = j) :
    xs.set i v = xs.set j v := by subst h; rfl

private theorem bv64_ofNat_sub1 {n : Nat} (hn1 : 1 < n) (hn64 : n < 2 ^ 64) :
    BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n - 1) := by
  have hn' : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
  have hle : 1#64 ≤ BitVec.ofNat 64 n := by
    rw [BitVec.le_def, hn', show (1#64).toNat = 1 from rfl]; omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le hle, hn', show (1#64).toNat = 1 from rfl, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hn64)]

private theorem cborStack_keep_word {maxDepth srcLen : Nat} {fr : CborFrame}
    {rest : List CborFrame} {ws ws' : List (BitVec 64)}
    (hm : CborStackMem maxDepth srcLen (fr :: rest) ws) (k : Nat) (hk : k < 5)
    (hws' : ws'.length = ws.length)
    (hget : ws'[5 * rest.length + k]'(by
      rw [hws']; have := hm.1; have := hm.2.1; simp at *; omega) =
      ws[5 * rest.length + k]'(by have := hm.1; have := hm.2.1; simp at *; omega)) :
    ws'[5 * rest.length + k]'(by rw [hws']; have := hm.1; have := hm.2.1; simp at *; omega) =
      (cborFrameWords fr)[k]'(by simp [cborFrameWords, hk]) :=
  hget.trans (CborStackMem_head_word hm k hk)

local macro "cbor_keep_slot" hm:term:arg k:term:arg : tactic =>
  `(tactic| exact cborStack_keep_word $hm $k (by decide) (by simp)
    (by simp (discharger := (try simp only [List.length_set]); omega) only [List.getElem_set_ne]))

local macro "cbor_set_slot" : tactic =>
  `(tactic| (simp (discharger := (try simp only [List.length_set]); omega) only
    [List.getElem_set_self, List.getElem_set_ne]; try rfl))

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
    (by cbor_set_slot) (by cbor_keep_slot hm 1) (by cbor_set_slot) (by cbor_set_slot)
    (by cbor_keep_slot hm 4) ⟨by change cborFrmMapVal ≤ 3; decide, hfb.2.1, hcpos, hpos, hpos64,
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
    (list_set_take_lt _ _ _ _ (by omega)) (by cbor_keep_slot hm 0) (by cbor_set_slot)
    (by cbor_keep_slot hm 2) (by cbor_keep_slot hm 3) (by cbor_keep_slot hm 4)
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
    (by cbor_set_slot) (by cbor_set_slot) (by cbor_keep_slot hm 2) (by cbor_keep_slot hm 3)
    (by cbor_set_slot) ⟨by change cborFrmMapKeyNext ≤ 3; decide,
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
    (hm : CborStackMem maxDepth srcLen (fr :: rest) ws) (hm5 : 5 * maxDepth ≤ 2 ^ 61) (hk64 : k <
        2 ^ 64)
    (heq : ws[(5 * rest.length + 0) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(
      cborStack_idx_lt hm hm5 0 (by decide)) = BitVec.ofNat 64 k) : fr.kind = k := by
  have hfb := hm.2.2.1 fr (by simp); have hs := cborStack_slot hm hm5 0 (by decide)
  rw [hs] at heq; simp only [cborFrameWords, List.getElem_cons_zero] at heq
  simpa [Nat.mod_eq_of_lt (by omega : fr.kind < 2 ^ 64), Nat.mod_eq_of_lt hk64] using
    congrArg BitVec.toNat heq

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
              have hsub : (spCur - 1#64).toNat = rest.length := by
                rw [BitVec.toNat_sub, show (1#64).toNat = 1 from rfl]; omega
              have hcfr : fr.curStart ≤ pos.toNat := hcsCur fr (by simp)
              have hrestCs : ∀ f ∈ rest, f.curStart ≤ pos.toNat :=
                fun f hf => hcsCur f (by simp [hf])
              have hidxBv : (spCur - 1#64) * 5#64 = BitVec.ofNat 64 (5 * rest.length) :=
                BitVec.eq_of_toNat_eq (by
                  rw [BitVec.toNat_mul, hsub, show (5#64).toNat = 5 from rfl,
                    BitVec.toNat_ofNat, Nat.mul_comm])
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
                    (BitVec.ofNat 64 fr.curStart)).set (5 * rest.length + 3) (BitVec.ofNat 64
                        pos.toNat))
                  (hpop : cborPopFrames src pos.toNat stk =
                    some (⟨cborFrmMapVal, fr.rem, fr.curStart, pos.toNat, fr.curStart⟩ :: rest))
                  (hm2 : (bytes srcPtr src ⋆ (array64 workPtr w2 ⋆ R)) m2) : Q (spCur, ()) m2 :=
                retTop ⟨cborFrmMapVal, fr.rem, fr.curStart, pos.toNat, fr.curStart⟩ hcfr w2 m2
                  (cborPopFrames_set_mapVal hmCur hw2' hposLe pos.isLt hcfr) hpop (by framecalc
                      using hm2)
              have hremAt := cborStack_rem_at hmCur hm5
              have h1mod : OfNat.ofNat 1 % 2 ^ 64 = 1 := by decide
              sym =>
                fstep; fstep; fstep; fstep; fstep; fstep; fstep; ftactic => rw [hidxBv]
                fsteps_nogrp; fstep; fsteps_nogrp
                · tactic =>
                    have hk0 := cborStack_kind_eq 0 hmCur hm5 (by decide) (by assumption)
                    have hr1 : 1 < fr.rem := by rw [hremAt, h1mod] at hc; exact hc
                    have hpop : cborPopFrames src pos.toNat stk =
                        some ({ fr with rem := fr.rem - 1 } :: rest) := by
                      rw [← hpopEq]; unfold cborPopFrames
                      simp [hk0, cborFrmArr, show ¬ fr.rem ≤ 1 by omega]
                    rename_i _ m0 w0 w0h hw0 hm0
                    have hs1 := cborStack_word_get hmCur hle hm5 1 (by decide)
                      1#64 (BitVec.ofNat 64 fr.rem) rfl
                    have hw0' : w0 = ws.set (5 * rest.length + 1) (BitVec.ofNat 64 (fr.rem - 1)) :=
                      by
                      rw [w0h, hs1, list_set_congr_idx (j_of 1 (by decide)), bv64_ofNat_sub1 hr1
                           hfb.2.1]
                    exact retTop { fr with rem := fr.rem - 1 } hcfr w0 m0
                      (cborPopFrames_set_arr hmCur hw0') hpop (by framecalc using hm0)
                · tactic => rw [hsub, hsp1]; omega
                · tactic =>
                    have hk0 := cborStack_kind_eq 0 hmCur hm5 (by decide) (by assumption)
                    have hr1 : fr.rem ≤ 1 := by rw [hremAt, h1mod] at hc; omega
                    have hpop
                      : cborPopFrames src pos.toNat rest = cborPopFrames src pos.toNat stk := by
                      rw [← hpopEq]; conv => rhs; rw [cborPopFrames]; simp [hk0, cborFrmArr, hr1]
                    exact ⟨rest, rfl, by rw [hsub], CborStackMem_pop_drop hmCur, hrestCs, hpop⟩
                · tactic =>
                    have hk1 := cborStack_kind_eq 1 hmCur hm5 (by decide) (by assumption)
                    have hpop : cborPopFrames src pos.toNat stk =
                        some (⟨cborFrmMapVal, fr.rem, fr.curStart, pos.toNat, fr.curStart⟩ ::
                               rest) := by
                      rw [← hpopEq]; unfold cborPopFrames
                      simp [hk1, cborFrmArr, cborFrmMapKeyFirst]
                    rename_i _ m0 w0 w0h hw0 hm0 m1 w1 w1h hw1 hm1 m2 w2 w2h hw2 hm2
                    have hs4 := cborStack_word_get hmCur hle hm5 4 (by decide)
                      4#64 (BitVec.ofNat 64 fr.curStart) rfl
                    exact retMapVal m2 w2 (by rw [w2h, w1h, w0h, hs4, bv64_ofNat_toNat,
                      list_set_congr_idx (j_of 0 (by decide)), list_set_congr_idx (j_of 2 (by
                          decide)),
                      list_set_congr_idx (j_of 3 (by decide))]) hpop hm2
                · tactic =>
                    have hk2 := cborStack_kind_eq 2 hmCur hm5 (by decide) (by assumption)
                    have hp2 := cborStack_word_get hmCur hle hm5 2 (by decide)
                      2#64 (BitVec.ofNat 64 fr.prevStart) rfl
                    have hp3 := cborStack_word_get hmCur hle hm5 3 (by decide)
                      3#64 (BitVec.ofNat 64 fr.prevEnd) rfl
                    have hp4 := cborStack_word_get hmCur hle hm5 4 (by decide)
                      4#64 (BitVec.ofNat 64 fr.curStart) rfl
                    have hpsEq : (BitVec.ofNat 64 fr.prevStart).toNat = fr.prevStart := by
                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                    have hpeEq : (BitVec.ofNat 64 fr.prevEnd).toNat = fr.prevEnd := by
                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfb.2.2.2.2.1]
                    have hcsEq : (BitVec.ofNat 64 fr.curStart).toNat = fr.curStart := by
                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfb.2.2.2.2.2.2]
                    simp only [hp2, hp3, hp4]
                    have hb1 : (BitVec.ofNat 64 fr.prevStart).toNat ≤
                        (BitVec.ofNat 64 fr.prevEnd).toNat := by rw [hpsEq, hpeEq]; exact hfb.2.2.1
                    have hb2 : (BitVec.ofNat 64 fr.prevEnd).toNat ≤ src.length := by
                      rw [hpeEq]; omega
                    have hb3 : (BitVec.ofNat 64 fr.curStart).toNat ≤ pos.toNat := by
                      rw [hcsEq]; exact hcfr
                    have hb4 : pos.toNat ≤ src.length := by omega
                    by_cases hltB : cborLexLt (sliceRange src fr.prevStart fr.prevEnd)
                        (sliceRange src fr.curStart pos.toNat) = true
                    · sym =>
                        fcall hLexLt; ftactic => simp only [hpsEq, hpeEq, hcsEq, hltB, ↓reduceIte]
                        fstep; fstep; ftactic =>
                          refine FC.Head.head_wp_jnz (vc := false) (by decide)
                            (fun h => absurd h (by decide)) (fun _ => ?_)
                        fsteps_nogrp; tactic =>
                          have hpop : cborPopFrames src pos.toNat stk = some
                              (⟨cborFrmMapVal, fr.rem, fr.curStart, pos.toNat, fr.curStart⟩ ::
                                rest) := by
                            rw [← hpopEq]; unfold cborPopFrames
                            simp [hk2, cborFrmArr, cborFrmMapKeyFirst, cborFrmMapKeyNext, hltB]
                          rename_i _ m0 w0 w0h hw0 hm0 m1 w1 w1h hw1 hm1 m2 w2 w2h hw2 hm2
                          exact retMapVal m2 w2 (by rw [w2h, w1h, w0h, bv64_ofNat_toNat,
                            list_set_congr_idx (j_of 0 (by decide)),
                            list_set_congr_idx (j_of 2 (by decide)),
                            list_set_congr_idx (j_of 3 (by decide))]) hpop hm2
                    · have hltF := Bool.eq_false_iff.mpr hltB
                      sym =>
                        fcall hLexLt; ftactic =>
                          simp only [hpsEq, hpeEq, hcsEq, hltF, Bool.false_eq_true, ↓reduceIte]
                        fstep; fstep; ftactic =>
                          refine FC.Head.head_wp_jnz (vc := true) (by decide)
                            (fun _ => ?_) (fun h => absurd h (by decide))
                        fsteps_nogrp; tactic =>
                          have hpop : cborPopFrames src pos.toNat stk = none := by
                            rw [← hpopEq]; unfold cborPopFrames
                            simp [hk2, cborFrmArr, cborFrmMapKeyFirst, cborFrmMapKeyNext, hltF]
                          exact hQ 0xffffffffffffffff#64 ws _ rfl (by simp [hpop]) hm
                · tactic =>
                    have hne0 := cborStack_kind_ne 0 hmCur hm5 (by assumption)
                    have hne1 := cborStack_kind_ne 1 hmCur hm5 (by assumption)
                    have hne2 := cborStack_kind_ne 2 hmCur hm5 (by assumption)
                    have hr1 : 1 < fr.rem := by rw [hremAt, h1mod] at hc; exact hc
                    have hpop : cborPopFrames src pos.toNat stk = some
                        (⟨cborFrmMapKeyNext, fr.rem - 1, fr.prevStart, fr.prevEnd, pos.toNat⟩ ::
                          rest) := by
                      rw [← hpopEq]; unfold cborPopFrames
                      simp [cborFrmArr, cborFrmMapKeyFirst, cborFrmMapKeyNext,
                        hne0, hne1, hne2, show ¬ fr.rem ≤ 1 by omega]
                    rename_i _ m0 w0 w0h hw0 hm0 m1 w1 w1h hw1 hm1 m2 w2 w2h hw2 hm2
                    have hs1 := cborStack_word_get hmCur hle hm5 1 (by decide)
                      1#64 (BitVec.ofNat 64 fr.rem) rfl
                    have hw2' : w2 = ((ws.set (5 * rest.length + 0) 2#64).set (5 * rest.length + 1)
                        (BitVec.ofNat 64 (fr.rem - 1))).set
                        (5 * rest.length + 4) (BitVec.ofNat 64 pos.toNat) := by
                      rw [w2h, w1h, w0h, hs1, bv64_ofNat_toNat, bv64_ofNat_sub1 hr1 hfb.2.1,
                        list_set_congr_idx (j_of 0 (by decide)),
                        list_set_congr_idx (j_of 1 (by decide)),
                        list_set_congr_idx (j_of 4 (by decide))]
                    exact retTop ⟨cborFrmMapKeyNext, fr.rem - 1, fr.prevStart, fr.prevEnd,
                        pos.toNat⟩
                      (le_refl _) w2 m2 (cborPopFrames_set_mapKeyNext hmCur hw2' hposLe pos.isLt)
                      hpop (by framecalc using hm2)
                · tactic => rw [hsub, hsp1]; omega
                · tactic =>
                    have hne0 := cborStack_kind_ne 0 hmCur hm5 (by assumption)
                    have hne1 := cborStack_kind_ne 1 hmCur hm5 (by assumption)
                    have hne2 := cborStack_kind_ne 2 hmCur hm5 (by assumption)
                    have hr1 : fr.rem ≤ 1 := by rw [hremAt, h1mod] at hc; omega
                    have hpop
                      : cborPopFrames src pos.toNat rest = cborPopFrames src pos.toNat stk := by
                      rw [← hpopEq]; conv => rhs; rw [cborPopFrames]
                      simp [cborFrmArr, cborFrmMapKeyFirst, cborFrmMapKeyNext, hne0, hne1, hne2,
                             hr1]
                    exact ⟨rest, rfl, by rw [hsub], CborStackMem_pop_drop hmCur, hrestCs, hpop⟩

private theorem bv64_ushr1_div2 (x : BitVec 64) : (x >>> 1#64).toNat = x.toNat / 2 := by
  change (x >>> (1#64).toNat).toNat = x.toNat / 2
  rw [BitVec.toNat_ushiftRight, show (1#64).toNat = 1 from rfl,
    Nat.shiftRight_eq_div_pow, Nat.pow_one]

private theorem cborByte_mt_eq (src : List UInt8) (pos : Nat) (hlt : pos < src.length) :
    BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes (List.take 1 (List.drop pos src)))) >>> 5 =
      BitVec.ofNat 64 (src[pos].toNat / 32) := by
  rw [FC.ofInt_ofBytes_take1 src pos hlt]; apply BitVec.eq_of_toNat_eq
  rw [u8_bv64_div32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := src[pos].toNat_lt; omega)]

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
  obtain ⟨bs0, hbs0, h1⟩ := array64_to_byteArr_frame (by framecalc using hm' :
    (array64 workPtr wsCur ⋆
      (byteArr (workPtr + BitVec.ofNat 64 (40 * maxDepth)) (wb.drop (40 * maxDepth)) ⋆
        bytes srcPtr src ⋆ R)) m')
  rw [hws] at hbs0; have hbs0Eq : bs0.length = 40 * maxDepth := by omega
  have h2 : (byteArr workPtr (bs0 ++ wb.drop (40 * maxDepth)) ⋆ (bytes srcPtr src ⋆ R)) m' := by
    rw [← byteArr_join (a := workPtr) (p := workPtr + BitVec.ofNat 64 (40 * maxDepth))
      (xs := bs0) (ys := wb.drop (40 * maxDepth)) (by rw [hbs0Eq])]
    framecalc using h1
  have hlen : (bs0 ++ wb.drop (40 * maxDepth)).length = wb.length := by
    rw [List.length_append, hbs0Eq, List.length_drop]; omega
  have h3 := byteArr_to_bytes_frame (hlen ▸ hwbFit) h2
  exact hQ rc _ m' hlen (by rw [hrc, hb]) (by framecalc using h3)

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
  have ha64 : a < 2 ^ 64 := lt_of_le_of_lt ha hb
  rw [Nat.mod_eq_of_lt ha64, Nat.mod_eq_of_lt hc]; omega

private theorem bv64_sub_ushr1_lt_iff {p1 val : Nat} {srcLen : BitVec 64}
    (hp1 : p1 ≤ srcLen.toNat) (hval : val < 2 ^ 64) :
    ((srcLen - BitVec.ofNat 64 p1) >>> (1 : Nat)).toNat < val % 2 ^ 64 ↔
      ¬ val ≤ (srcLen.toNat - p1) / 2 := by
  have hp164 : p1 < 2 ^ 64 := lt_of_le_of_lt hp1 srcLen.isLt
  have hle : BitVec.ofNat 64 p1 ≤ srcLen := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp164]; exact hp1
  change ((srcLen - BitVec.ofNat 64 p1) >>> (1#64)).toNat < val % 2 ^ 64 ↔ _
  rw [bv64_ushr1_div2, BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hp164, Nat.mod_eq_of_lt hval]; omega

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
    (hLe : pEndNat ≤ srcLen.toNat)
    (hStep : cborStepDet (workCap.toNat / 40) (src.take srcLen.toNat) posCur stkCur =
      match cborPopFrames (src.take srcLen.toNat) pEndNat stkCur with
      | none => none | some stk' => some (pEndNat, stk', stk'.isEmpty))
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
    (rc ≠ 0xffffffffffffffff#64 → rc ≠ 0#64 →
      CborValInv srcPtr srcLen workPtr workCap src wb R (BitVec.ofNat 64 pEndNat) rc m1) := by
  have hpNat : (BitVec.ofNat 64 pEndNat).toNat = pEndNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := srcLen.isLt; omega)]
  have hpopEq := cborPopFrames_take_prefix src srcLen.toNat pEndNat stkCur ctx.hsLen hLe
    (fun f hf => ⟨(hstkCur.2.2.1 f hf).2.2.2.1, (hstkCur.2.2.1 f hf).2.2.2.2.2.1⟩)
  obtain ⟨hNone, hSome⟩ := cborValidateDet_pop_of_rc ctx.hm5 hpopEq (by simpa [hpNat] using hpopRes)
  refine ⟨fun h => cborVal_doFail ctx posCur stkCur hrunEq (by rw [hStep, hNone h])
      (by rw [hws1, hwsCur]) (by framecalc using hm1),
    fun b hneF hrc0 hb => ?_, fun hneF hne0 => ?_⟩
  · obtain ⟨stk', hpn, hrcLen, _, _⟩ := hSome hneF
    have hnil : stk' = [] := List.length_eq_zero_iff.mp (by rw [← hrcLen, hrc0]; rfl)
    subst hnil
    have hstop : cborValidDetDepth (workCap.toNat / 40) (src.take srcLen.toNat) =
        decide (pEndNat = (src.take srcLen.toNat).length) := by
      rw [← hrunEq, show (src.take srcLen.toNat).length - posCur + 1 =
        ((src.take srcLen.toNat).length - posCur) + 1 from rfl, cborRunDet]; simp [hStep, hpn]; rfl
    have hbl : (src.take srcLen.toNat).length = srcLen.toNat := List.length_take_of_le ctx.hsLen
    have hdec : decide (pEndNat = (src.take srcLen.toNat).length) = b := by
      cases b
      · exact decide_eq_false fun h => by
          have := hb.mpr (BitVec.eq_of_toNat_eq (by rwa [hpNat, ← hbl])); cases this
      · have hnat := congrArg BitVec.toNat (hb.mp rfl); rw [hpNat, ← hbl] at hnat; simp [hnat]
    exact cborValidateDet_exit_ret (Nat.le_trans ctx.h40 ctx.hwbLe) ctx.hwbFit
      (by rw [hws1, hwsCur]) (by framecalc using hm1) rfl (hstop.trans hdec) ctx.hQ
  · obtain ⟨stk', hpn, hrcLen, hstk', hcs'⟩ := hSome hneF
    have hfinF : stk'.isEmpty = false := by
      cases hst : stk' with
      | nil => exact absurd (BitVec.eq_of_toNat_eq (by rw [hst] at hrcLen; rw [hrcLen]; rfl)) hne0
      | cons _ _ => rfl
    have hsStep : cborStepDet (workCap.toNat / 40) (src.take srcLen.toNat) posCur stkCur =
        some (pEndNat, stk', false) := by rw [hStep, hpn]; simp [hfinF]
    exact ⟨ws1, stk', by rw [hws1, hwsCur], by rw [hpNat]; exact hLe, hrcLen, hstk',
      by rw [hpNat]; exact hcs', by framecalc using hm1,
      by rw [hpNat]; exact (cborValidateDet_step_fuel hsStep).trans hrunEq⟩

private theorem cborVal_doPush (_ctx : CborValCtx srcPtr srcLen workPtr workCap src wb R Q)
    {posCur p1 : Nat} {spCur : BitVec 64} {stkCur : List CborFrame} (fr : CborFrame)
    (hfrCs : fr.curStart ≤ p1) (hp1LeLen : p1 ≤ srcLen.toNat) (hspCur : spCur.toNat = stkCur.length)
    (hcsCur : ∀ f ∈ stkCur, f.curStart ≤ posCur) (hposP1 : posCur ≤ p1)
    (hrunEq : cborRunDet (workCap.toNat / 40) (src.take srcLen.toNat)
      ((src.take srcLen.toNat).length - posCur + 1) posCur stkCur =
      cborValidDetDepth (workCap.toNat / 40) (src.take srcLen.toNat))
    (hsStep : cborStepDet (workCap.toNat / 40) (src.take srcLen.toNat) posCur stkCur =
      some (p1, fr :: stkCur, false)) {ws1 : List (BitVec 64)} {m1 : Mem 64}
    (hm1 : (bytes srcPtr src ⋆ (array64 workPtr ws1 ⋆
      (byteArr (workPtr + BitVec.ofNat 64 (40 * (workCap.toNat / 40)))
        (wb.drop (40 * (workCap.toNat / 40))) ⋆ R))) m1)
    (hstk1 : CborStackMem (workCap.toNat / 40) srcLen.toNat (fr :: stkCur) ws1) :
    CborValInv srcPtr srcLen workPtr workCap src wb R (BitVec.ofNat 64 p1) (spCur + 1#64) m1 := by
  have hpNat : (BitVec.ofNat 64 p1).toNat = p1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := srcLen.isLt; omega)]
  have hlt64 : stkCur.length + 1 < 2 ^ 64 := by have := hstk1.1; have := _ctx.hm5; simp at *; omega
  have hsp1 : (spCur + 1#64).toNat = (fr :: stkCur).length := by
    rw [BitVec.toNat_add, hspCur, show (1#64).toNat = 1 from rfl, Nat.mod_eq_of_lt hlt64]; simp
  refine ⟨ws1, fr :: stkCur, hstk1.2.1, by rw [hpNat]; exact hp1LeLen, hsp1, hstk1,
    fun f hf => ?_, by framecalc using hm1,
    by rw [hpNat]; exact (cborValidateDet_step_fuel hsStep).trans hrunEq⟩
  rcases List.mem_cons.mp hf with rfl | hr
  · rw [hpNat]; exact hfrCs
  · have := hcsCur f hr; rw [hpNat]; omega

end CborValHelpers

private theorem cborVal_sub_ok {p1 val : Nat} {srcLen : BitVec 64}
    (hp1 : p1 ≤ srcLen.toNat) (hv : val < 2 ^ 64)
    (hleSub : ¬ (2 ^ 64 - p1 % 2 ^ 64 + srcLen.toNat) % 2 ^ 64 < val % 2 ^ 64) :
    val ≤ srcLen.toNat - p1 ∧ p1 + val ≤ srcLen.toNat ∧
    BitVec.ofNat 64 p1 + BitVec.ofNat 64 val = BitVec.ofNat 64 (p1 + val) := by
  have hle : val ≤ srcLen.toNat - p1 := by
    by_cases h : val ≤ srcLen.toNat - p1; exact h
    exact absurd ((bv64_sub_lt_iff hp1 srcLen.isLt hv).mpr h) hleSub
  have := srcLen.isLt
  refine ⟨hle, by omega, BitVec.eq_of_toNat_eq ?_⟩
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : p1 < 2 ^ 64), Nat.mod_eq_of_lt hv,
    Nat.mod_eq_of_lt (by omega : p1 + val < 2 ^ 64)]

private theorem cborVal_depth_lt_iff {maxDepth : Nat} {workCap spCur : BitVec 64}
    {stkCur : List CborFrame} (hmdBv : workCap / 40#64 = BitVec.ofNat 64 maxDepth)
    (hspCur : spCur.toNat = stkCur.length) (hmd : maxDepth = workCap.toNat / 40 := by rfl) :
    stkCur.length < maxDepth ↔ ¬ (workCap / 40#64).toNat ≤ spCur.toNat := by
  have h64 : maxDepth < 2 ^ 64 := by rw [hmd]; have := workCap.isLt; omega
  rw [hmdBv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64, hspCur]; omega

private theorem cborVal_val_ne0 {val : Nat} (hvn : (BitVec.ofNat 64 val).toNat = val)
    (hne : BitVec.ofNat 64 val ≠ 0#64) : (val == 0) = false :=
  beq_false_of_ne (fun h => hne (BitVec.eq_of_toNat_eq (by rw [hvn, h]; rfl)))

private theorem cborVal_bool_eq {b : Bool} :
    (((if b = true then 1#64 else 0#64) = (0#64 : BitVec 64)) → b = false) ∧
    (((if b = true then 1#64 else 0#64) ≠ (0#64 : BitVec 64)) → b = true) := by
  cases b <;> simp

private theorem cborVal_popLe {p posCur srcLen : Nat} {stkCur : List CborFrame}
    (hpNat : (BitVec.ofNat 64 p).toNat = p) (hLe : p ≤ srcLen) (hpos : posCur ≤ p)
    (hcs : ∀ f ∈ stkCur, f.curStart ≤ posCur) :
    (BitVec.ofNat 64 p).toNat ≤ srcLen ∧ ∀ f ∈ stkCur, f.curStart ≤ (BitVec.ofNat 64 p).toNat :=
  ⟨by rw [hpNat]; exact hLe, fun f hf => by rw [hpNat]; exact Nat.le_trans (hcs f hf) hpos⟩

local macro "cbor_pop_tac" hPop:term:arg ctx:term:arg hws:term:arg hstk:term:arg hrun:term:arg
    pEnd:term:arg srcLen:term:arg hpLe:term:arg hpNat:term:arg hstep:term:arg : tactic =>
  `(tactic| (
    sym =>
      fcall $hPop
      fsteps_nogrp
      · tactic =>
          exact (cborVal_doPop $ctx $hws $hstk $hrun $hpLe $hstep
            (by assumption) (by assumption) (by assumption)).1 (by assumption)
      · tactic =>
          exact (cborVal_doPop $ctx $hws $hstk $hrun $hpLe $hstep
            (by assumption) (by assumption) (by assumption)).2.1 true
            (by assumption) (by assumption)
            (by simp [(by assumption : BitVec.ofNat 64 $pEnd = $srcLen)])
      · tactic =>
          exact (cborVal_doPop $ctx $hws $hstk $hrun $hpLe $hstep
            (by assumption) (by assumption) (by assumption)).2.1 false
            (by assumption) (by assumption)
            (by simp [(by assumption : BitVec.ofNat 64 $pEnd ≠ $srcLen)])
      · tactic => have hpn := $hpNat; rw [hpn]; omega
      · tactic =>
          exact (cborVal_doPop $ctx $hws $hstk $hrun $hpLe $hstep
            (by assumption) (by assumption) (by assumption)).2.2
            (by assumption) (by assumption)))

local macro "cbor_push_tac" hPush:term:arg ctx:term:arg fr:term:arg hfrCs:term:arg
    hp1Nat:term:arg hp1Le:term:arg hsp:term:arg hcs:term:arg hp1gt:term:arg
    hrun:term:arg hsStep:term:arg hvalNat:term:arg : tactic =>
  `(tactic| (
    sym =>
      fcall $hPush
      fsteps_nogrp
      · tactic => have hpn := $hp1Nat; rw [hpn]; omega
      · tactic =>
          rename_i ws1 m1 hstk1 hm1; have hpn := $hp1Nat; have hvn := $hvalNat
          try rw [hvn] at hstk1; try rw [hpn] at hstk1
          exact cborVal_doPush $ctx $fr $hfrCs $hp1Le $hsp $hcs
            (Nat.le_of_lt $hp1gt) $hrun $hsStep hm1 hstk1))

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
      fsteps_nogrp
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
      bytes_to_byteArr_frame hwbFit (by framecalc using hm)
    rw [byteArr_split workPtr wb (off := 40 * maxDepth) (by omega)] at hm1
    have hm1' : (byteArr workPtr (wb.take (40 * maxDepth)) ⋆
        (byteArr (workPtr + BitVec.ofNat 64 (40 * maxDepth))
          (wb.drop (40 * maxDepth)) ⋆ bytes srcPtr src ⋆ R)) mem := by framecalc using hm1
    obtain ⟨ws0, hws0, hm2⟩ := byteArr_to_array64_frame (5 * maxDepth)
      (by rw [List.length_take_of_le (by omega : 40 * maxDepth ≤ wb.length)]; omega) (by omega) hm1'
    have hmdBv : workCap / 40#64 = BitVec.ofNat 64 maxDepth := BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_udiv, show (40#64).toNat = 40 from rfl, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : maxDepth < 2 ^ 64)])
    have hneEmpty : (!bs.isEmpty) = true := by
      simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff]
      intro he; have := congrArg List.length he; rw [hbsLen] at this; simp at this; omega
    let ctx : CborValCtx srcPtr srcLen workPtr workCap src wb R Q :=
      ⟨hsLen, h40, hwbLe, hm5, hwbFit, hQ⟩
    sym =>
      fsteps_nogrp
      tactic =>
        refine wp_loop_inv (ts := [i64, i64])
          (fun (posCur, spCur, ()) m =>
            CborValInv srcPtr srcLen workPtr workCap src wb R posCur spCur m)
          (fun (posCur, _, ()) _ => srcLen.toNat - posCur.toNat) (fun _ _ => ?_)
          (fun _ ⟨posCur, spCur, ⟨⟩⟩ m hi _ => ?_)
        · sym =>
            fsteps
            tactic =>
              exact ⟨ws0, [], hws0, Nat.zero_le _, rfl,
                ⟨Nat.zero_le _, hws0, (fun _ h => by cases h), by simp⟩,
                (fun _ h => by cases h), by framecalc using hm2, by simp [cborValidDetDepth,
                    hneEmpty, bs]⟩
        · rcases hi with ⟨wsCur, stkCur, hwsCur, hposLe, hspCur, hstkCur, hcsCur, hmCur, hrunEq⟩
          let doFail (hrun : cborRunDet maxDepth bs (bs.length - posCur.toNat + 1)
              posCur.toNat stkCur = cborValidDetDepth maxDepth bs)
              (hsn : cborStepDet maxDepth bs posCur.toNat stkCur = none) : Q (0#64, ()) m :=
            cborVal_doFail ctx posCur.toNat stkCur (by simpa [bs, maxDepth, hbsLen] using hrun)
              (by simpa [bs, maxDepth] using hsn) hwsCur hmCur
          by_cases hlt : posCur.toNat < srcLen.toNat
          · have hult : BitVec.ult posCur srcLen = true := by simp [BitVec.ult, hlt]
            sym =>
              fsteps_nogrp; fcall hDetHeadValid; fsteps_nogrp
              · tactic =>
                  have hnone : cborDecodeDetHeadAt bs posCur.toNat = none := by
                    simpa [bs] using cborVal_bool_eq.1 hc
                  exact doFail hrunEq (by simp [cborStepDet, hnone])
              · tactic =>
                  have hsome : (cborDecodeDetHeadAt bs posCur.toNat).isSome = true := by
                    simpa [bs] using cborVal_bool_eq.2 hc
                  obtain ⟨⟨mt, val, p1⟩, hdec⟩ := Option.isSome_iff_exists.mp hsome
                  have hdecSrc := cborDecodeDetHeadAt_of_take hsLen hdec
                  have hposSrc : posCur.toNat < src.length := by omega
                  obtain ⟨hmt, -, -, -, hvlt, hp1gt, -⟩ := cborDecodeDetHeadAt_spec hposSrc hdecSrc
                  obtain ⟨-, -, -, -, -, -, hp1leBs⟩ :=
                    cborDecodeDetHeadAt_spec (by rw [hbsLen]; exact hlt) hdec
                  clear hm1 hm1' hm2 ws0 hws0 hm h0 hpos0
                  have hp1LeLen : p1 ≤ srcLen.toNat := by rwa [hbsLen] at hp1leBs
                  have hp1Lt64 : p1 < 2 ^ 64 := by omega
                  have hmt8 : mt < 8 := by
                    rw [← hmt]; have := (src[posCur.toNat]'(by omega)).toNat_lt; omega
                  have hmtToNat : (BitVec.ofNat 64 mt).toNat = mt := by
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                  have hpEndNatEq : ∀ n, n ≤ srcLen.toNat → (BitVec.ofNat 64 n).toNat = n :=
                    fun n hn => by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                  have hvalNat : (BitVec.ofNat 64 val).toNat = val := by
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hvlt]
                  have hdepthIff := cborVal_depth_lt_iff hmdBv hspCur
                  sym =>
                    fcall hDetHeadP1; fsteps_nogrp; fcall hDetHeadVal; fsteps_nogrp; fstep
                    ftactic => rw [cborByte_mt_eq src posCur.toNat hposSrc, hmt]
                    fcall hIsScalar
                    ftactic =>
                      by_cases hsc : mt ≤ 1 ∨ mt = 7
                      · have hscB : (mt == 0 || mt == 1 || mt == 7) = true := by
                          rcases hsc with h | rfl
                          · rcases (by omega : mt = 0 ∨ mt = 1) with rfl | rfl <;> rfl
                          · rfl
                        simp only [hmtToNat, hsc, ↓reduceIte]
                        have hp1Nat := hpEndNatEq p1 hp1LeLen
                        obtain ⟨_, _⟩ := cborVal_popLe hp1Nat hp1LeLen (by omega) hcsCur
                        have hstepEq : cborStepDet maxDepth bs posCur.toNat stkCur =
                            match cborPopFrames bs p1 stkCur with
                            | none => none | some stk' => some (p1, stk', stk'.isEmpty) := by
                          cases h : cborPopFrames bs p1 stkCur <;> simp [cborStepDet, hdec, hscB, h]
                        sym =>
                          fsteps_nogrp
                          tactic =>
                            cbor_pop_tac hPopFrames ctx hwsCur hstkCur hrunEq p1
                              srcLen hp1LeLen hp1Nat hstepEq
                      · simp only [hmtToNat, hsc, ↓reduceIte]
                        rcases (by omega : mt = 2 ∨ mt = 3 ∨ mt = 4 ∨ mt = 5 ∨ mt = 6) with
                          rfl | rfl | rfl | rfl | rfl
                        · sym =>
                            fsteps_nogrp; fstep; fsteps_nogrp
                            · tactic =>
                                have hn : ¬ val ≤ bs.length - p1 := by
                                  rw [hbsLen]
                                  exact (bv64_sub_lt_iff hp1LeLen srcLen.isLt hvlt).mp hc
                                exact doFail hrunEq (by simp [cborStepDet, hdec, hn])
                            · tactic =>
                                obtain ⟨hle, hp2LeLen, hp2Bv⟩ := cborVal_sub_ok hp1LeLen hvlt hc
                                let p2 := p1 + val; have hp2Nat := hpEndNatEq p2 hp2LeLen
                                obtain ⟨_, _⟩ := cborVal_popLe hp2Nat hp2LeLen (by omega) hcsCur
                                have hstepEq : cborStepDet maxDepth bs posCur.toNat stkCur =
                                    match cborPopFrames bs p2 stkCur with
                                    | none => none | some stk' => some (p2, stk', stk'.isEmpty) :=
                                      by
                                  cases h : cborPopFrames bs p2 stkCur <;> simp [cborStepDet, hdec,
                                    show val ≤ bs.length - p1 by rw [hbsLen]; exact hle, p2, h]
                                sym =>
                                  ftactic => rw [hp2Bv]
                                  tactic =>
                                    cbor_pop_tac hPopFrames ctx hwsCur hstkCur hrunEq p2
                                      srcLen hp2LeLen hp2Nat hstepEq
                        · sym =>
                            fsteps_nogrp; fstep; fsteps_nogrp; fstep; fsteps_nogrp
                            · tactic =>
                                have hn : ¬ val ≤ bs.length - p1 := by
                                  rw [hbsLen]
                                  exact (bv64_sub_lt_iff hp1LeLen srcLen.isLt hvlt).mp hc
                                exact doFail hrunEq (by simp [cborStepDet, hdec, hn])
                            · tactic =>
                                obtain ⟨hle, hp2LeLen, hp2Bv⟩ := cborVal_sub_ok hp1LeLen hvlt hc
                                let p2 := p1 + val; have hp1Nat := hpEndNatEq p1 hp1LeLen
                                have hp2Nat := hpEndNatEq p2 hp2LeLen
                                sym =>
                                  fcall hUtf8Range; fsteps_nogrp
                                  · tactic =>
                                      rw [Nat.mod_eq_of_lt hp1Lt64, Nat.mod_eq_of_lt hvlt] at hc
                                      have huf : validUtf8 (sliceRange bs p1 p2) = false := by
                                        rw [sliceRange_take_prefix src srcLen.toNat p1 p2 hp2LeLen]
                                        exact cborVal_bool_eq.1 hc
                                      exact doFail hrunEq (by
                                        simp [cborStepDet, hdec, show val ≤ bs.length - p1 from
                                          (by rw [hbsLen]; exact hle : val ≤ bs.length - p1), p2,
                                          huf])
                                  · tactic =>
                                      rw [Nat.mod_eq_of_lt hp1Lt64, Nat.mod_eq_of_lt hvlt] at hc
                                      have hut : validUtf8 (sliceRange bs p1 p2) = true := by
                                        rw [sliceRange_take_prefix src srcLen.toNat p1 p2 hp2LeLen]
                                        exact cborVal_bool_eq.2 hc
                                      obtain ⟨_, _⟩ :=
                                        cborVal_popLe hp2Nat hp2LeLen (by omega) hcsCur
                                      have hstepEq : cborStepDet maxDepth bs posCur.toNat stkCur =
                                          match cborPopFrames bs p2 stkCur with
                                          | none => none
                                          | some stk' => some (p2, stk', stk'.isEmpty) := by
                                        have hleBs : val ≤ bs.length - p1 := by
                                          rw [hbsLen]; exact hle
                                        cases h : cborPopFrames bs p2 stkCur <;>
                                          simp [cborStepDet, hdec, hleBs, p2, hut, h]
                                      sym =>
                                        ftactic => rw [hp2Bv]
                                        tactic =>
                                          cbor_pop_tac hPopFrames ctx hwsCur hstkCur hrunEq p2
                                            srcLen hp2LeLen hp2Nat hstepEq
                        · sym =>
                            fsteps_nogrp; fstep; fsteps_nogrp; fstep; fsteps_nogrp; fstep
                            fsteps_nogrp; fstep; fsteps_nogrp
                            · tactic =>
                                have hv0 : val = 0 := by
                                  have := congrArg BitVec.toNat hc; rwa [hvalNat] at this
                                have hp1Nat := hpEndNatEq p1 hp1LeLen
                                obtain ⟨_, _⟩ := cborVal_popLe hp1Nat hp1LeLen (by omega) hcsCur
                                have hstepEq : cborStepDet maxDepth bs posCur.toNat stkCur =
                                    match cborPopFrames bs p1 stkCur with
                                    | none => none | some stk' => some (p1, stk', stk'.isEmpty) :=
                                      by
                                  cases h : cborPopFrames bs p1 stkCur <;>
                                    simp [cborStepDet, hdec, hv0, h]
                                cbor_pop_tac hPopFrames ctx hwsCur hstkCur hrunEq p1
                                  srcLen hp1LeLen hp1Nat hstepEq
                            · tactic =>
                                have hvNe0 := cborVal_val_ne0 hvalNat (by assumption)
                                have hn : ¬ val ≤ bs.length - p1 := by
                                  rw [hbsLen]
                                  exact (bv64_sub_lt_iff hp1LeLen srcLen.isLt hvlt).mp hc
                                exact doFail hrunEq (by simp [cborStepDet, hdec, hvNe0, hn])
                            · tactic =>
                                have hvNe0 := cborVal_val_ne0 hvalNat (by assumption)
                                have hnd : ¬ stkCur.length < maxDepth := by
                                  rw [hdepthIff]; exact not_not_intro (by assumption)
                                exact doFail hrunEq (by
                                  by_cases h : val ≤ bs.length - p1 <;>
                                    simp [cborStepDet, hdec, hvNe0, h, hnd])
                            · tactic =>
                                have hvNe0 := cborVal_val_ne0 hvalNat (by assumption)
                                have hle : val ≤ bs.length - p1 := by
                                  rw [hbsLen]
                                  exact (cborVal_sub_ok hp1LeLen hvlt (by assumption)).1
                                have hp1Nat := hpEndNatEq p1 hp1LeLen
                                have hstkLt : stkCur.length < maxDepth := hdepthIff.mpr hc
                                have hc0Le : (0#64).toNat ≤ srcLen.toNat := Nat.zero_le _
                                have hsStep : cborStepDet maxDepth bs posCur.toNat stkCur =
                                    some (p1, ⟨0, val, 0, 0, 0⟩ :: stkCur, false) := by
                                  simp [cborStepDet, hdec, hvNe0, hle, hstkLt, cborFrmArr]
                                cbor_push_tac hPushFrame ctx ⟨0, val, 0, 0, 0⟩ (Nat.zero_le _)
                                  hp1Nat hp1LeLen hspCur hcsCur hp1gt hrunEq hsStep hvalNat
                        · sym =>
                            fsteps_nogrp; fstep; fsteps_nogrp; fstep; fsteps_nogrp; fstep
                            fsteps_nogrp; fstep; fsteps_nogrp; fstep; fsteps_nogrp
                            · tactic =>
                                have hv0 : val = 0 := by
                                  have := congrArg BitVec.toNat hc; rwa [hvalNat] at this
                                have hp1Nat := hpEndNatEq p1 hp1LeLen
                                obtain ⟨_, _⟩ := cborVal_popLe hp1Nat hp1LeLen (by omega) hcsCur
                                have hstepEq : cborStepDet maxDepth bs posCur.toNat stkCur =
                                    match cborPopFrames bs p1 stkCur with
                                    | none => none | some stk' => some (p1, stk', stk'.isEmpty) :=
                                      by
                                  cases h : cborPopFrames bs p1 stkCur <;>
                                    simp [cborStepDet, hdec, hv0, h]
                                cbor_pop_tac hPopFrames ctx hwsCur hstkCur hrunEq p1
                                  srcLen hp1LeLen hp1Nat hstepEq
                            · tactic =>
                                have hvNe0 := cborVal_val_ne0 hvalNat (by assumption)
                                have hn : ¬ val ≤ (bs.length - p1) / 2 := by
                                  rw [hbsLen]; exact (bv64_sub_ushr1_lt_iff hp1LeLen hvlt).mp hc
                                exact doFail hrunEq (by simp [cborStepDet, hdec, hvNe0, hn])
                            · tactic =>
                                have hvNe0 := cborVal_val_ne0 hvalNat (by assumption)
                                have hnd : ¬ stkCur.length < maxDepth := by
                                  rw [hdepthIff]; exact not_not_intro (by assumption)
                                exact doFail hrunEq (by
                                  by_cases h : val ≤ (bs.length - p1) / 2 <;>
                                    simp [cborStepDet, hdec, hvNe0, h, hnd])
                            · tactic =>
                                have hvNe0 := cborVal_val_ne0 hvalNat (by assumption)
                                have hleSub
                                  : ¬ ((srcLen - BitVec.ofNat 64 p1) >>> (1 : Nat)).toNat <
                                    val % 2 ^ 64 := by assumption
                                have hle : val ≤ (bs.length - p1) / 2 := by
                                  rw [hbsLen]; by_cases h : val ≤ (srcLen.toNat - p1) / 2; exact h
                                  exact absurd ((bv64_sub_ushr1_lt_iff hp1LeLen hvlt).mpr h) hleSub
                                have hstkLt : stkCur.length < maxDepth := hdepthIff.mpr hc
                                have hc0Le : (0#64).toNat ≤ srcLen.toNat := Nat.zero_le _
                                have hsStep : cborStepDet maxDepth bs posCur.toNat stkCur =
                                    some (p1, ⟨1, val, 0, 0, p1⟩ :: stkCur, false) := by
                                  simp [cborStepDet, hdec, hvNe0, hle, hstkLt, cborFrmMapKeyFirst]
                                have hp1Nat := hpEndNatEq p1 hp1LeLen
                                have hp1BvLe : (BitVec.ofNat 64 p1).toNat ≤ srcLen.toNat := by
                                  rw [hp1Nat]; exact hp1LeLen
                                cbor_push_tac hPushFrame ctx ⟨1, val, 0, 0, p1⟩ (le_refl _)
                                  hp1Nat hp1LeLen hspCur hcsCur hp1gt hrunEq hsStep hvalNat
                        · sym =>
                            fsteps_nogrp; fstep; fsteps_nogrp; fstep; fsteps_nogrp; fstep
                            fsteps_nogrp; fstep; fsteps_nogrp
                            · tactic =>
                                have hge : ¬ p1 < bs.length := by
                                  rw [Nat.mod_eq_of_lt hp1Lt64] at hc; rw [hbsLen]; omega
                                exact doFail hrunEq (by simp [cborStepDet, hdec, hge])
                            · tactic =>
                                have hnd : ¬ stkCur.length < maxDepth := by
                                  rw [hdepthIff]; exact not_not_intro (by assumption)
                                exact doFail hrunEq (by
                                  by_cases h : p1 < bs.length <;> simp [cborStepDet, hdec, h, hnd])
                            · tactic =>
                                have hp1Nat := hpEndNatEq p1 hp1LeLen
                                have hltSub : p1 < bs.length := by
                                  have hlt' : ¬ srcLen.toNat ≤ p1 % 2 ^ 64 := by assumption
                                  rw [Nat.mod_eq_of_lt hp1Lt64] at hlt'; rw [hbsLen]; omega
                                have hstkLt : stkCur.length < maxDepth := hdepthIff.mpr hc
                                have hc0Le : (0#64).toNat ≤ srcLen.toNat := Nat.zero_le _
                                have hsStep : cborStepDet maxDepth bs posCur.toNat stkCur =
                                    some (p1, ⟨0, 1, 0, 0, 0⟩ :: stkCur, false) := by
                                  simp [cborStepDet, hdec, hltSub, hstkLt, cborFrmArr]
                                cbor_push_tac hPushFrame ctx ⟨0, 1, 0, 0, 0⟩ (Nat.zero_le _)
                                  hp1Nat hp1LeLen hspCur hcsCur hp1gt hrunEq hsStep hvalNat
          · have heq : posCur.toNat = srcLen.toNat := by omega
            have hultF : BitVec.ult posCur srcLen = false := by simp [BitVec.ult, hlt]
            have hf : cborValidDetDepth maxDepth bs = false := by
              rw [← hrunEq, show bs.length - posCur.toNat + 1 = 1 by omega]; unfold cborRunDet
              have hge :=
                cborDecodeDetHeadAt_isSome_ge hsLen (by omega : srcLen.toNat ≤ posCur.toNat)
              have hnone := Option.not_isSome_iff_eq_none.mp (by simpa [bs] using hge)
              simp [cborStepDet, hnone]
            sym =>
              fsteps_nogrp
              tactic => exact cborValidateDet_exit_ret (by omega) hwbFit hwsCur hmCur rfl hf hQ

end

end LeanQbe.T.Examples.Codecs
