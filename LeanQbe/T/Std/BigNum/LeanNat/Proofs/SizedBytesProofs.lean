/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Std.BigNum.LeanNat.Spec
public import LeanQbe.T.Std.BigNum.Proofs.BigIntMath
public import LeanQbe.T.Std.BigNum.Proofs.BigIntBase
public import LeanQbe.T.Native.NatBytes
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.LimbHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.DivModMath
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.LimbGrind

/-!
# WP Soundness Proofs for `LeanNat` `SizedBytes` Codecs (`LeanNat/Proofs/SizedBytesProofs.lean`)

Pure little-endian byte ↔ limb bijection lemmas, `Γ`-parametric FrameCalc WP soundness
(`framecalc.check true`, `<= std3`) for `ln_encode_sized_bytes`, `ln_sized_bytes_len`, and
`ln_decode_sized_bytes`, plus `LeanQbe.T.Native.SizedBytes` round-trip & `ByteArray` bridge
corollaries (`≤ 128 MiB`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Std.BigNum.LeanNat.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Index64
open LeanQbe.T.FC.RegionBytes
open LeanQbe.T.C0Grind
open LeanQbe.T.LimbGrind
open LeanQbe.T.Native
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Std.BigNum.LeanNat
open LeanQbe.T.Std.BigNum.LeanNat.Src
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind LeanQbe.T.LimbGrind

/-! ## 1. Pure Byte ↔ Limb & `NatBytes` Lemmas -/

private theorem lnLimbs_eq_biLimbs (n : Nat) : lnLimbs n = biLimbs (n : Int) := by
  unfold lnLimbs biLimbs; rfl

private theorem lnDenotes_inline_shr1 {st : PoolState} {h : BitVec 64} {n : Nat}
    (hd : LeanNat.Denotes st h n) (hodd : (h &&& 1#64) ≠ 0#64) :
    n < 2 ^ 62 ∧ h >>> (1 : Nat) = BitVec.ofNat 64 n ∧ (h >>> (1 : Nat)).toNat = n := by
  have hi : isInlineInt (n : Int) := (BigInt.Denotes.inline_iff hd).mp hodd
  have hn : n < 2 ^ 62 := by unfold isInlineInt at hi; omega
  rcases hd with ⟨_, rfl⟩ | ⟨hni, _⟩
  · have htn := encodeInline_toNat hi
    simp only [show (0 : Int) ≤ (n : Int) by omega, ↓reduceIte, Int.natAbs_natCast] at htn
    have hshNat : (encodeInline (n : Int) >>> (1 : Nat)).toNat = n := by
      rw [BitVec.toNat_ushiftRight, htn, Nat.shiftRight_eq_div_pow, Nat.pow_one]; omega
    have hshBv : encodeInline (n : Int) >>> (1 : Nat) = BitVec.ofNat 64 n := by
      apply BitVec.eq_of_toNat_eq; rw [hshNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact ⟨hn, hshBv, hshNat⟩
  · exact absurd hi hni

private theorem lnDenotes_eq_one_iff {st : PoolState} {h : BitVec 64} {n : Nat}
    (hd : LeanNat.Denotes st h n) : h = 1#64 ↔ n = 0 := by
  rw [BigInt.Denotes.eq_one_iff hd]; omega

private theorem lnDenotes_limbs_lt_max {st : PoolState} {h : BitVec 64} {n : Nat}
    (hd : LeanNat.Denotes st h n) : lnLimbs n < biMaxLimbs := by
  rw [lnLimbs_eq_biLimbs]; exact BigInt.Denotes.biLimbs_lt_max hd

private theorem lnLimbs_pos_of_ne_zero {n : Nat} (hn : n ≠ 0) : 0 < lnLimbs n := by
  unfold lnLimbs limbLenNat; simp only [hn, ↓reduceIte]; omega

private theorem lnDenotes_promoted {st : PoolState} {h : BitVec 64} {n : Nat}
    (hwf : st.Wf) (hd : LeanNat.Denotes st h n) (hev : (h &&& 1#64) = 0#64) :
    let idx := (h >>> (1 : Nat)).toNat - 1
    let nl := lnLimbs n
    ∃ (hbound : idx < st.limbs.length) (htopBound : idx + nl < st.limbs.length),
      2 ^ 62 ≤ n ∧
      idx = h.toNat / 2 - 1 ∧
      idx + 1 + nl ≤ st.len ∧
      1 ≤ nl ∧ nl < biMaxLimbs ∧
      ((h >>> (1 : Nat)) - 1#64) = BitVec.ofNat 64 idx ∧
      st.limbs[idx]'hbound = BitVec.ofNat 64 (2 * nl) ∧
      (BitVec.ofNat 64 (2 * nl) >>> (1 : Nat)) = BitVec.ofNat 64 nl ∧
      limbsVal ((st.limbs.drop (idx + 1)).take nl) = n ∧
      st.limbs[idx + nl]'htopBound ≠ 0#64 := by
  have hwf1 := hwf.1; have hwf2 := hwf.2.1
  have hni : ¬ isInlineInt (n : Int) := fun hi => by
    have := BigInt.Denotes.and1_eq_one_of_inline hd hi
    rw [hev] at this; exact absurd this (by decide)
  have hge62 : 2 ^ 62 ≤ n := by unfold isInlineInt at hni; omega
  rcases hd with ⟨hi, _⟩ | ⟨_, _, _, hlen, hn1, hnm, hbv, hhdr, hval, htop⟩
  · exact absurd hi hni
  · let idx := (h >>> (1 : Nat)).toNat - 1
    let nl := lnLimbs n
    have hnlEq : nl = biLimbs (n : Int) := lnLimbs_eq_biLimbs n
    have hnotNeg : ¬ ((n : Int) < 0) := by omega
    simp only [hnotNeg, ↓reduceIte, Nat.add_zero, ← hnlEq] at hhdr hlen hn1 hnm hval htop
    have hidxEq : idx = h.toNat / 2 - 1 := by
      simp only [idx, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
    have ⟨hidxBv, _⟩ := bv64_idx_of_handle (idx := idx) (by omega) hbv
    have hbound : idx < st.limbs.length := by omega
    have htopBound : idx + nl < st.limbs.length := by omega
    have hget : st.limbs[idx]'hbound = BitVec.ofNat 64 (2 * nl) := by
      rw [← C0Grind.list_getD_eq_getElem hbound (d := 0#64)]; exact hhdr
    have htopNe : st.limbs[idx + nl]'htopBound ≠ 0#64 := by
      rw [← C0Grind.list_getD_eq_getElem htopBound (d := 0#64)]; exact htop
    have hdecN : (BitVec.ofNat 64 (2 * nl) >>> (1 : Nat)) = BitVec.ofNat 64 nl := by
      simpa using (bv64_hdr_decode (n := nl) (neg := 0) hnm (Or.inl rfl)).2
    have hvalN : limbsVal ((st.limbs.drop (idx + 1)).take nl) = n := by
      simpa only [idx, Int.natAbs_natCast] using hval
    exact ⟨hbound, htopBound, hge62, hidxEq, hlen, hn1, hnm, hidxBv, hget, hdecN, hvalN, htopNe⟩

private theorem lnLimbs_encodeBytes (bs : List UInt8) :
    lnLimbs (encodeBytes bs) = bs.length / 8 + 1 := by
  unfold lnLimbs limbLenNat
  have hne : encodeBytes bs ≠ 0 := Nat.ne_of_gt (encodeBytes_pos bs)
  simp only [hne, ↓reduceIte, log2_encodeBytes]
  omega

private theorem lnLimbs_of_isEncodedBytes {n : Nat} (h : IsEncodedBytes n) :
    lnLimbs n = byteLen n / 8 + 1 := by
  rcases h with ⟨hpos, hmod⟩
  unfold lnLimbs limbLenNat byteLen
  have hne : n ≠ 0 := Nat.ne_of_gt hpos
  simp only [hne, ↓reduceIte]
  omega

private theorem bv64_or_shl8_toNat {acc : BitVec 64} {b : UInt8} {k : Nat}
    (hk : k < 8) (hacc : acc.toNat < 2 ^ (8 * k)) :
    (acc ||| ((b.toBitVec.setWidth 64) <<< (8 * k))).toNat =
      acc.toNat + 2 ^ (8 * k) * b.toNat := by
  have hb : b.toNat < 256 := b.toFin.isLt
  have hbw : (b.toBitVec.setWidth 64).toNat = b.toNat := by
    rw [BitVec.toNat_setWidth, UInt8.toNat_toBitVec, Nat.mod_eq_of_lt (by omega)]
  have hpow : 2 ^ (8 * k) * 256 ≤ 2 ^ 64 := by
    have : 2 ^ (8 * k) * 2 ^ 8 = 2 ^ (8 * k + 8) := (Nat.pow_add 2 (8 * k) 8).symm
    have hle : 2 ^ (8 * k + 8) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hshl : ((b.toBitVec.setWidth 64) <<< (8 * k)).toNat = b.toNat <<< (8 * k) := by
    rw [BitVec.toNat_shiftLeft, hbw, Nat.shiftLeft_eq]
    have hlt : b.toNat * 2 ^ (8 * k) < 2 ^ 64 := by
      have := Nat.mul_le_mul_right (2 ^ (8 * k)) (show b.toNat + 1 ≤ 256 by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      rw [Nat.mul_comm (2 ^ (8 * k)) 256] at hpow
      have hpos : 0 < 2 ^ (8 * k) := Nat.two_pow_pos _
      omega
    rw [Nat.mod_eq_of_lt hlt, ← Nat.shiftLeft_eq]
  rw [BitVec.toNat_or, hshl, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hacc,
    Nat.shiftLeft_eq, Nat.mul_comm, Nat.add_comm]

private theorem bv64_or_sentinel_toNat {acc : BitVec 64} {rem : Nat}
    (hrem : rem < 8) (hacc : acc.toNat < 2 ^ (8 * rem)) :
    (acc ||| (1#64 <<< (8 * rem))).toNat = acc.toNat + 2 ^ (8 * rem) := by
  have h1 := bv64_or_shl8_toNat (acc := acc) (b := (1 : UInt8)) hrem hacc
  have hsw : ((1 : UInt8).toBitVec.setWidth 64) = 1#64 := by decide
  rw [hsw] at h1
  simpa using h1

private theorem pack8_toNat (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    let u0 := b0.toBitVec.setWidth 64
    let u1 := b1.toBitVec.setWidth 64
    let u2 := b2.toBitVec.setWidth 64
    let u3 := b3.toBitVec.setWidth 64
    let u4 := b4.toBitVec.setWidth 64
    let u5 := b5.toBitVec.setWidth 64
    let u6 := b6.toBitVec.setWidth 64
    let u7 := b7.toBitVec.setWidth 64
    (u0 ||| (u1 <<< (8 : Nat)) ||| (u2 <<< (16 : Nat)) ||| (u3 <<< (24 : Nat)) |||
     (u4 <<< (32 : Nat)) ||| (u5 <<< (40 : Nat)) ||| (u6 <<< (48 : Nat)) |||
     (u7 <<< (56 : Nat))).toNat =
      littleEndian [b0, b1, b2, b3, b4, b5, b6, b7] := by
  dsimp only
  have h0 : (b0.toBitVec.setWidth 64).toNat = b0.toNat := by
    rw [BitVec.toNat_setWidth, UInt8.toNat_toBitVec]
    exact Nat.mod_eq_of_lt (Nat.lt_trans b0.toFin.isLt (by decide))
  have hb0 : b0.toNat < 256 := b0.toNat_lt
  have hb1 : b1.toNat < 256 := b1.toNat_lt
  have hb2 : b2.toNat < 256 := b2.toNat_lt
  have hb3 : b3.toNat < 256 := b3.toNat_lt
  have hb4 : b4.toNat < 256 := b4.toNat_lt
  have hb5 : b5.toNat < 256 := b5.toNat_lt
  have hb6 : b6.toNat < 256 := b6.toNat_lt
  have hb7 : b7.toNat < 256 := b7.toNat_lt
  have s1 := bv64_or_shl8_toNat (acc := b0.toBitVec.setWidth 64) (b := b1) (k := 1)
    (by decide) (by rw [h0]; omega)
  have s2 := bv64_or_shl8_toNat (b := b2) (k := 2) (by decide)
    (acc := b0.toBitVec.setWidth 64 ||| b1.toBitVec.setWidth 64 <<< 8) (by rw [s1, h0]; omega)
  have s3 := bv64_or_shl8_toNat (b := b3) (k := 3) (by decide)
    (acc := b0.toBitVec.setWidth 64 ||| b1.toBitVec.setWidth 64 <<< 8 |||
      b2.toBitVec.setWidth 64 <<< 16) (by rw [s2, s1, h0]; omega)
  have s4 := bv64_or_shl8_toNat (b := b4) (k := 4) (by decide)
    (acc := b0.toBitVec.setWidth 64 ||| b1.toBitVec.setWidth 64 <<< 8 |||
      b2.toBitVec.setWidth 64 <<< 16 ||| b3.toBitVec.setWidth 64 <<< 24)
    (by rw [s3, s2, s1, h0]; omega)
  have s5 := bv64_or_shl8_toNat (b := b5) (k := 5) (by decide)
    (acc := b0.toBitVec.setWidth 64 ||| b1.toBitVec.setWidth 64 <<< 8 |||
      b2.toBitVec.setWidth 64 <<< 16 ||| b3.toBitVec.setWidth 64 <<< 24 |||
      b4.toBitVec.setWidth 64 <<< 32)
    (by rw [s4, s3, s2, s1, h0]; omega)
  have s6 := bv64_or_shl8_toNat (b := b6) (k := 6) (by decide)
    (acc := b0.toBitVec.setWidth 64 ||| b1.toBitVec.setWidth 64 <<< 8 |||
      b2.toBitVec.setWidth 64 <<< 16 ||| b3.toBitVec.setWidth 64 <<< 24 |||
      b4.toBitVec.setWidth 64 <<< 32 ||| b5.toBitVec.setWidth 64 <<< 40)
    (by rw [s5, s4, s3, s2, s1, h0]; omega)
  have s7 := bv64_or_shl8_toNat (b := b7) (k := 7) (by decide)
    (acc := b0.toBitVec.setWidth 64 ||| b1.toBitVec.setWidth 64 <<< 8 |||
      b2.toBitVec.setWidth 64 <<< 16 ||| b3.toBitVec.setWidth 64 <<< 24 |||
      b4.toBitVec.setWidth 64 <<< 32 ||| b5.toBitVec.setWidth 64 <<< 40 |||
      b6.toBitVec.setWidth 64 <<< 48)
    (by rw [s6, s5, s4, s3, s2, s1, h0]; omega)
  rw [s7, s6, s5, s4, s3, s2, s1, h0]
  simp only [littleEndian]
  omega

private theorem cell_i8_eq_bytes (a : BitVec 64) (b : UInt8) :
    cell (t := i8) a b.toBitVec = bytes a [b] := by
  rw [← byteArr_eq_bytes a [b] (by simp), byteArr_cons, byteArr_nil, sep_emp]

private theorem bytes_8_cells (p : BitVec 64) (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    bytes p [b0, b1, b2, b3, b4, b5, b6, b7] =
      (cell (t := i8) p b0.toBitVec ⋆
       cell (t := i8) (p + 1#64) b1.toBitVec ⋆
       cell (t := i8) (p + 2#64) b2.toBitVec ⋆
       cell (t := i8) (p + 3#64) b3.toBitVec ⋆
       cell (t := i8) (p + 4#64) b4.toBitVec ⋆
       cell (t := i8) (p + 5#64) b5.toBitVec ⋆
       cell (t := i8) (p + 6#64) b6.toBitVec ⋆
       cell (t := i8) (p + 7#64) b7.toBitVec) := by
  rw [← byteArr_eq_bytes p _ (by simp)]
  simp only [byteArr_cons, byteArr_nil, sep_emp, BitVec.add_assoc, BitVec.reduceAdd]
  ac_rfl

private theorem bytes_take_split (a : BitVec 64) (bs : List UInt8) {k n : Nat}
    (hkn : k + n ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64) :
    bytes a bs =
      (bytes a (bs.take k) ⋆
       bytes (a + BitVec.ofNat 64 k) ((bs.drop k).take n) ⋆
       bytes (a + BitVec.ofNat 64 (k + n)) (bs.drop (k + n))) := by
  have hdrop : (bs.drop k).drop n = bs.drop (k + n) := by rw [List.drop_drop, Nat.add_comm]
  have h1 : bs = bs.take k ++ ((bs.drop k).take n ++ bs.drop (k + n)) := by
    rw [← hdrop, List.take_append_drop, List.take_append_drop]
  have hlen1 : (bs.take k).length = k := List.length_take_of_le (by omega)
  have hlen2 : ((bs.drop k).take n).length = n := by
    rw [List.length_take, List.length_drop]; omega
  conv => lhs; rw [h1]
  rw [bytes_append_split a _ _ k hlen1 (by simp [hlen1, hlen2]; omega),
    bytes_append_split (a + BitVec.ofNat 64 k) _ _ n hlen2 (by simp [hlen2]; omega),
    BitVec.add_assoc, ← BitVec.ofNat_add, sep_assoc]

private theorem region_pop_chunk (a : BitVec 64) {k step total : Nat}
    (hk : k + step ≤ total) (htot : total ≤ 2 ^ 64) :
    region (a + BitVec.ofNat 64 k) (total - k) =
      (region (a + BitVec.ofNat 64 k) step ⋆
       region (a + BitVec.ofNat 64 (k + step)) (total - (k + step))) := by
  have hadd : a + BitVec.ofNat 64 k + BitVec.ofNat 64 step = a + BitVec.ofNat 64 (k + step) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [← hadd]
  exact (region_merge_eq (by omega) (by omega)).symm

private theorem region_to_8cells {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 8 ⋆ R) m) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 : UInt8,
      (cell (t := i8) p b0.toBitVec ⋆
       cell (t := i8) (p + 1#64) b1.toBitVec ⋆
       cell (t := i8) (p + 2#64) b2.toBitVec ⋆
       cell (t := i8) (p + 3#64) b3.toBitVec ⋆
       cell (t := i8) (p + 4#64) b4.toBitVec ⋆
       cell (t := i8) (p + 5#64) b5.toBitVec ⋆
       cell (t := i8) (p + 6#64) b6.toBitVec ⋆
       cell (t := i8) (p + 7#64) b7.toBitVec ⋆ R) m := by
  obtain ⟨bs, hlen, hm1⟩ := region_to_byteArr_frame (by decide : 8 ≤ 2 ^ 64) hm
  rcases bs with
    _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hlen
  rw [byteArr_eq_bytes p _ (by simp), bytes_8_cells] at hm1
  exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, by framecalc using hm1⟩

private theorem decode_byte_from_word (w : BitVec 64) {r : Nat} (_hr : r < 8) :
    ((w >>> (8 * r)) &&& 255#64).setWidth 8 =
      (UInt8.ofNat ((w.toNat / 2 ^ (8 * r)) % 256)).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight,
    show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
    Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod, show 2 ^ 8 = 256 by decide,
    Nat.mod_mod, UInt8.toNat_toBitVec]
  change (w.toNat / 2 ^ (8 * r)) % 256 = ((w.toNat / 2 ^ (8 * r)) % 256) % 256
  rw [Nat.mod_mod]

private theorem limb_byte_eq_decodeBytes {n : Nat} {limbs : List (BitVec 64)} {q r : Nat}
    (hval : limbsVal limbs = n) (hq : q < limbs.length) (hr : r < 8)
    (hk : 8 * q + r < byteLen n) :
    UInt8.ofNat ((limbs[q].toNat / 2 ^ (8 * r)) % 256) =
      (decodeBytes n)[8 * q + r]'(by rw [decodeBytes_length]; exact hk) := by
  rw [getByte_decodeBytes n (8 * q + r) hk, getByte_eq_getByteRaw hk]
  unfold getByteRaw
  rw [Nat.shiftRight_eq_div_pow]
  congr 1
  have hsplit : limbs = limbs.take q ++ limbs[q] :: limbs.drop (q + 1) := by
    rw [← List.drop_eq_getElem_cons hq, List.take_append_drop]
  have htkL : (limbs.take q).length = q := List.length_take_of_le (Nat.le_of_lt hq)
  have hltLo : limbsVal (limbs.take q) < 2 ^ (64 * q) := limbsVal_take_lt_pow limbs q
  have hnEq : n = limbsVal (limbs.take q) +
      2 ^ (64 * q) * (limbs[q].toNat + 2 ^ 64 * limbsVal (limbs.drop (q + 1))) := by
    rw [← hval]
    conv => lhs; rw [hsplit]
    rw [limbsVal_append, limbsVal_cons, htkL]
  have hdiv1 : n / 2 ^ (64 * q) = limbs[q].toNat + 2 ^ 64 * limbsVal (limbs.drop (q + 1)) := by
    rw [hnEq, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hltLo, Nat.zero_add]
  have hexp : 8 * (8 * q + r) = 64 * q + 8 * r := by omega
  have h64 : 2 ^ 64 = 2 ^ (8 * r) * 2 ^ (64 - 8 * r) := by
    rw [← Nat.pow_add, show 8 * r + (64 - 8 * r) = 64 by omega]
  have hdiv2 : n / 2 ^ (8 * (8 * q + r)) =
      limbs[q].toNat / 2 ^ (8 * r) + 2 ^ (64 - 8 * r) * limbsVal (limbs.drop (q + 1)) := by
    rw [hexp, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdiv1, h64, Nat.mul_assoc,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]
  have hdvd256 : 256 ∣ 2 ^ (64 - 8 * r) := by
    have : 8 ≤ 64 - 8 * r := by omega
    exact Nat.pow_dvd_pow 2 this
  rcases hdvd256 with ⟨c, hc⟩
  rw [hdiv2, hc, Nat.mul_assoc, Nat.add_mul_mod_self_left]

private theorem list_take_succ_chunk {α : Type} (xs : List α) {k step : Nat} :
    xs.take (k + step) = xs.take k ++ (xs.drop k).take step := by
  rw [← List.take_append_drop k (xs.take (k + step)), List.take_take,
    Nat.min_eq_left (Nat.le_add_right k step), List.drop_take, Nat.add_sub_cancel_left]

private theorem decode_word_8_bytes_eq {dst : BitVec 64} {n i : Nat} {slice : List (BitVec 64)}
    (hval : limbsVal slice = n) (hiLt : i < slice.length) (h8 : 8 * i + 8 ≤ byteLen n)
    (hcap : 8 * i + 8 ≤ 2 ^ 64) :
    let dec := decodeBytes n
    let wi := slice[i]'hiLt
    bytes dst (dec.take (8 * (i + 1))) =
      bytes dst (dec.take (8 * i)) ⋆
      (cell (t := i8) (dst + BitVec.ofNat 64 (8 * i)) ((wi &&& 255#64).setWidth 8) ⋆
       cell (t := i8) (dst + BitVec.ofNat 64 (8 * i) + 1#64)
         (((wi >>> (8 : Nat)) &&& 255#64).setWidth 8) ⋆
       cell (t := i8) (dst + BitVec.ofNat 64 (8 * i) + 2#64)
         (((wi >>> (16 : Nat)) &&& 255#64).setWidth 8) ⋆
       cell (t := i8) (dst + BitVec.ofNat 64 (8 * i) + 3#64)
         (((wi >>> (24 : Nat)) &&& 255#64).setWidth 8) ⋆
       cell (t := i8) (dst + BitVec.ofNat 64 (8 * i) + 4#64)
         (((wi >>> (32 : Nat)) &&& 255#64).setWidth 8) ⋆
       cell (t := i8) (dst + BitVec.ofNat 64 (8 * i) + 5#64)
         (((wi >>> (40 : Nat)) &&& 255#64).setWidth 8) ⋆
       cell (t := i8) (dst + BitVec.ofNat 64 (8 * i) + 6#64)
         (((wi >>> (48 : Nat)) &&& 255#64).setWidth 8) ⋆
       cell (t := i8) (dst + BitVec.ofNat 64 (8 * i) + 7#64)
         (((wi >>> (56 : Nat)) &&& 255#64).setWidth 8)) := by
  intro dec wi
  have hdecL : dec.length = byteLen n := decodeBytes_length n
  have hb0 := limb_byte_eq_decodeBytes hval hiLt (r := 0) (by omega) (by omega)
  have hb1 := limb_byte_eq_decodeBytes hval hiLt (r := 1) (by omega) (by omega)
  have hb2 := limb_byte_eq_decodeBytes hval hiLt (r := 2) (by omega) (by omega)
  have hb3 := limb_byte_eq_decodeBytes hval hiLt (r := 3) (by omega) (by omega)
  have hb4 := limb_byte_eq_decodeBytes hval hiLt (r := 4) (by omega) (by omega)
  have hb5 := limb_byte_eq_decodeBytes hval hiLt (r := 5) (by omega) (by omega)
  have hb6 := limb_byte_eq_decodeBytes hval hiLt (r := 6) (by omega) (by omega)
  have hb7 := limb_byte_eq_decodeBytes hval hiLt (r := 7) (by omega) (by omega)
  have hchEq : (dec.drop (8 * i)).take 8 =
      [dec[8 * i + 0]'(by omega), dec[8 * i + 1]'(by omega),
       dec[8 * i + 2]'(by omega), dec[8 * i + 3]'(by omega),
       dec[8 * i + 4]'(by omega), dec[8 * i + 5]'(by omega),
       dec[8 * i + 6]'(by omega), dec[8 * i + 7]'(by omega)] := by
    rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons, List.take_zero]
    rfl
  rw [show 8 * (i + 1) = 8 * i + 8 by omega, list_take_succ_chunk, hchEq,
    bytes_append_split dst _ _ (8 * i) (List.length_take_of_le (by omega)) (by simp; omega),
    bytes_8_cells]
  have hd0 : ((wi &&& 255#64).setWidth 8) =
      (UInt8.ofNat ((wi.toNat / 2 ^ (8 * 0)) % 256)).toBitVec := by
    simpa only [Nat.mul_zero, BitVec.ushiftRight_zero] using
      decode_byte_from_word wi (r := 0) (by omega)
  rw [← hb0, ← hb1, ← hb2, ← hb3, ← hb4, ← hb5, ← hb6, ← hb7,
    ← hd0,
    ← decode_byte_from_word wi (r := 1) (by omega),
    ← decode_byte_from_word wi (r := 2) (by omega),
    ← decode_byte_from_word wi (r := 3) (by omega),
    ← decode_byte_from_word wi (r := 4) (by omega),
    ← decode_byte_from_word wi (r := 5) (by omega),
    ← decode_byte_from_word wi (r := 6) (by omega),
    ← decode_byte_from_word wi (r := 7) (by omega)]

/-! ## 2. `ln_encode_sized_bytes_wp` -/

private theorem sep_swap12_sb (A B : Mem 64 → Prop) {C : Mem 64 → Prop} :
    (A ⋆ (B ⋆ C)) = (B ⋆ (A ⋆ C)) := by
  rw [← sep_assoc, sep_comm A B, sep_assoc]

private theorem sb_swap12_iff {A B Rest : Mem 64 → Prop} {m : Mem 64} :
    (A ⋆ (B ⋆ Rest)) m ↔ (B ⋆ (A ⋆ Rest)) m := by
  rw [sep_swap12_sb A B]

private theorem sb_swap23_iff {A B C Rest : Mem 64 → Prop} {m : Mem 64} :
    (A ⋆ (B ⋆ (C ⋆ Rest))) m ↔ (A ⋆ (C ⋆ (B ⋆ Rest))) m := by
  rw [sep_swap12_sb B C]

private theorem sb_pull3_of3_iff {A B C Rest : Mem 64 → Prop} {m : Mem 64} :
    (A ⋆ (B ⋆ (C ⋆ Rest))) m ↔ (C ⋆ (A ⋆ (B ⋆ Rest))) m := by
  rw [sep_swap12_sb B C, sep_swap12_sb A C]

private theorem sb_push1_to2_iff {X A B Rest : Mem 64 → Prop} {m : Mem 64} :
    (X ⋆ (A ⋆ (B ⋆ Rest))) m ↔ (A ⋆ (B ⋆ (X ⋆ Rest))) m := by
  rw [sep_swap12_sb X A, sep_swap12_sb X B]

private theorem sb_enc_tail1_iff {L Scr B0 Cell1 B2 R : Mem 64 → Prop} {m : Mem 64} :
    (L ⋆ (Scr ⋆ (B0 ⋆ (Cell1 ⋆ (B2 ⋆ R))))) m ↔
    (Cell1 ⋆ (L ⋆ (Scr ⋆ (B0 ⋆ (B2 ⋆ R))))) m := by
  rw [sep_swap12_sb B0 Cell1, sep_swap12_sb Scr Cell1, sep_swap12_sb L Cell1]

private theorem sb_box34_iff {C0 C1 C2 C3 C4 Limbs Rest : Mem 64 → Prop} {m : Mem 64} :
    (C0 ⋆ (C1 ⋆ (C2 ⋆ (C3 ⋆ (C4 ⋆ (Limbs ⋆ Rest)))))) m ↔
    (C3 ⋆ (C4 ⋆ (C0 ⋆ (C1 ⋆ (C2 ⋆ (Limbs ⋆ Rest)))))) m := by
  rw [sep_swap12_sb C2 C3, sep_swap12_sb C1 C3, sep_swap12_sb C0 C3,
    sep_swap12_sb C2 C4, sep_swap12_sb C1 C4, sep_swap12_sb C0 C4]

private theorem sb_box0L_iff {C0 C1 C2 C3 C4 Limbs Rest : Mem 64 → Prop} {m : Mem 64} :
    (C0 ⋆ (C1 ⋆ (C2 ⋆ (C3 ⋆ (C4 ⋆ (Limbs ⋆ Rest)))))) m ↔
    (C0 ⋆ (Limbs ⋆ (C1 ⋆ (C2 ⋆ (C3 ⋆ (C4 ⋆ Rest)))))) m := by
  rw [sep_swap12_sb C4 Limbs, sep_swap12_sb C3 Limbs, sep_swap12_sb C2 Limbs,
    sep_swap12_sb C1 Limbs]

private theorem sb_dec_repack8 {Arr C0 C1 C2 C3 C4 C5 C6 C7 B0 Reg Rop : Mem 64 → Prop}
    {m : Mem 64}
    (h : (Arr ⋆ (C0 ⋆ (C1 ⋆ (C2 ⋆ (C3 ⋆ (C4 ⋆ (C5 ⋆ (C6 ⋆ (C7 ⋆ (B0 ⋆ Reg ⋆ Rop)))))))))) m) :
    ((Arr ⋆ (B0 ⋆ (C0 ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ C5 ⋆ C6 ⋆ C7)) ⋆ Reg) ⋆ Rop) m := by
  have h0 : (Arr ⋆ (C0 ⋆ (C1 ⋆ (C2 ⋆ (C3 ⋆ (C4 ⋆ (C5 ⋆ (C6 ⋆ (C7 ⋆ (B0 ⋆ (Reg ⋆ Rop))))))))))) m :=
    by simpa only [sep_assoc] using h
  rw [sep_swap12_sb C7 B0, sep_swap12_sb C6 B0, sep_swap12_sb C5 B0, sep_swap12_sb C4 B0,
    sep_swap12_sb C3 B0, sep_swap12_sb C2 B0, sep_swap12_sb C1 B0, sep_swap12_sb C0 B0] at h0
  simpa only [sep_assoc] using h0

private theorem sb_enc_loop1_iff {L Scr B0 Cells B2 R : Mem 64 → Prop} {m : Mem 64} :
    (L ⋆ Scr ⋆ (B0 ⋆ Cells ⋆ B2) ⋆ R) m ↔
    (Cells ⋆ Scr ⋆ (L ⋆ B0 ⋆ B2 ⋆ R)) m := by
  simp only [sep_assoc]
  rw [sep_swap12_sb B0 Cells, sep_swap12_sb Scr Cells, sep_swap12_sb L Cells,
    sep_swap12_sb L Scr]

private theorem sb_dec_loop1_iff {Arr B0 Reg C8 Rop : Mem 64 → Prop} {m : Mem 64} :
    (C8 ⋆ (Arr ⋆ B0 ⋆ Reg ⋆ Rop)) m ↔
    (Arr ⋆ C8 ⋆ (B0 ⋆ Reg ⋆ Rop)) m := by
  simp only [sep_assoc]; rw [sep_swap12_sb C8 Arr]

private c0_subexpr! ln_encode_tail_sub from ln_encode_sized_bytes_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_group, body 0, to_jnz, jnzF]

private theorem ln_encode_tail_wp {Γ : Env}
    (hPack : Γ.Has "bi_pack_limbs" biPackLimbsSpec)
    {pool src len : BitVec 64} {st : PoolState} {bs : List UInt8}
    {curScr : List (BitVec 64)} {nw rem nlimbs : Nat}
    {R : Mem 64 → Prop} {ml : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf) (hlenFit : bs.length ≤ 2 ^ 64)
    (hlenToNat : len.toNat = bs.length)
    (hlenMax : bs.length ≤ lnSizedBytesMaxLen)
    (hfree : bs.length / 8 + 2 ≤ st.freeLimbs)
    (hscr : bs.length / 8 + 1 ≤ st.scratch.length)
    (hnwDef : nw = bs.length / 8) (hremDef : rem = bs.length % 8)
    (hnlimbsDef : nlimbs = nw + 1)
    (hremBv : len &&& 7#64 = BitVec.ofNat 64 rem)
    (hnlimbsBv : (len >>> (3 : Nat)) + 1#64 = BitVec.ofNat 64 nlimbs)
    (hbaseBv : (len >>> (3 : Nat)) <<< (3 : Nat) = BitVec.ofNat 64 (8 * nw))
    (hscrL : curScr.length = st.scratch.length)
    (hVal : limbsVal (curScr.take nw) = littleEndian (bs.take (8 * nw)))
    (hml : (BiPool.LimbsAt pool st ⋆ array64 st.scratchPtr curScr ⋆ bytes src bs ⋆ R) ml)
    (hQ : ∀ res st' m',
      st'.Wf → st.Extends st' → st'.len ≤ st.len + bs.length / 8 + 2 →
      res ≠ 0#64 → LeanNat.Denotes st' res (encodeBytes bs) →
      (BiPool.At pool st' ⋆ bytes src bs ⋆ R) m' → Q (res, ()) m') :
    wp Γ Q X (ln_encode_tail_sub pool src (len >>> (3 : Nat)) (len &&& 7#64)
      ((len >>> (3 : Nat)) + 1#64) st.scratchPtr) ml := by
  have hwf3 := hwf.2.2
  have hremLt8 : rem < 8 := by rw [hremDef]; omega
  have hnwIdx : (len >>> (3 : Nat)).toNat = nw := by
    rw [BitVec.toNat_ushiftRight, hlenToNat, Nat.shiftRight_eq_div_pow,
      show 2 ^ 3 = 8 by decide, hnwDef]
  dsimp only [ln_encode_tail_sub]
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_record_mem (ts := [i64, i64]) (α := BitVec 64 × Nat)
        (fun ts => (ts.1, BitVec.ofNat 64 ts.2, ()))
        (fun ts => rem - ts.2)
        (fun ts m2 =>
          m2 = ml ∧ ts.2 ≤ rem ∧
          ts.1.toNat = littleEndian ((bs.drop (8 * nw)).take ts.2))
        (fun L2 hL2 => by
          dsimp only [wp, vals, Arg.val]
          exact hL2 (0#64, 0) ml ⟨rfl, Nat.zero_le _, by simp [littleEndian]⟩)
        (fun L2 ⟨topCur, j⟩ m2 ⟨hm2, hjLe, htopVal⟩ ih2 => by
          subst hm2
          dsimp only [Blocks.get] at hjLe htopVal ⊢
          have hjToNat : (BitVec.ofNat 64 j).toNat = j := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          by_cases hjlt : j < rem
          · have hult2 : (BitVec.ofNat 64 j).ult (len &&& 7#64) = true := by
              rw [hremBv, BitVec.ult, hjToNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega)]
              exact decide_eq_true hjlt
            have hsh3 : BitVec.ofNat 64 j <<< (3 : Nat) = BitVec.ofNat 64 (8 * j) := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_shiftLeft, hjToNat, BitVec.toNat_ofNat,
                Nat.shiftLeft_eq, show 2 ^ 3 = 8 by decide, Nat.mul_comm,
                Nat.mod_eq_of_lt (by omega)]
            obtain ⟨bCur, hbCurDef⟩ :
                ∃ b, b = bs[8 * nw + j]'(by omega) := ⟨_, rfl⟩
            have hsrc1 := bytes_take_split src bs (k := 8 * nw + j) (n := 1)
              (by omega) hlenFit
            have htk1 : (bs.drop (8 * nw + j)).take 1 = [bCur] := by
              rw [hbCurDef, List.drop_eq_getElem_cons (by omega)]; rfl
            rw [htk1, ← cell_i8_eq_bytes] at hsrc1
            have hml1 : (cell (t := i8) (src + BitVec.ofNat 64 (8 * nw + j))
                  bCur.toBitVec ⋆
                (BiPool.LimbsAt pool st ⋆ array64 st.scratchPtr curScr ⋆
                 bytes src (bs.take (8 * nw + j)) ⋆
                 bytes (src + BitVec.ofNat 64 (8 * nw + j + 1))
                   (bs.drop (8 * nw + j + 1)) ⋆ R)) m2 := by
              have h0 := hml; rw [hsrc1] at h0
              simpa only [sep_assoc] using sb_enc_tail1_iff.mp (by simpa only [sep_assoc] using h0)
            have hptrB : src + ((len >>> OfNat.ofNat 3) <<< OfNat.ofNat 3 +
                BitVec.ofNat 64 j) = src + BitVec.ofNat 64 (8 * nw + j) := by
              rw [show (len >>> OfNat.ofNat 3) <<< OfNat.ofNat 3 =
                BitVec.ofNat 64 (8 * nw) from hbaseBv, ← BitVec.ofNat_add]
            rw [← hptrB] at hml1
            sym =>
              fsteps_nogrp
              ftactic =>
                refine ⟨bCur.toBitVec, loadVal_cell (by decide) hml1, ?_⟩
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    have haccLt : topCur.toNat < 2 ^ (8 * j) := by
                      rw [htopVal]
                      have h1 := littleEndian_lt ((bs.drop (8 * nw)).take j)
                      rw [List.length_take_of_le (by simp; omega)] at h1
                      exact h1
                    have htopNext :
                        (topCur ||| (bCur.toBitVec.setWidth 64 <<< (8 * j))).toNat =
                          littleEndian ((bs.drop (8 * nw)).take (j + 1)) := by
                      rw [bv64_or_shl8_toNat (by omega) haccLt, htopVal]
                      have hsp : (bs.drop (8 * nw)).take (j + 1) =
                          (bs.drop (8 * nw)).take j ++ [bCur] := by
                        rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega), hbCurDef]
                        simp
                      rw [hsp, littleEndian_append, List.length_take_of_le (by simp; omega)]
                      simp [littleEndian]
                    have hj1Bv : BitVec.ofNat 64 j + 1 = BitVec.ofNat 64 (j + 1) := by
                      apply BitVec.eq_of_toNat_eq; c0_grind
                    have hmod64 : (BitVec.ofNat 64 (8 * j)).toNat % 64 = 8 * j := by
                      rw [BitVec.toNat_ofNat]; omega
                    rw [hsh3, hmod64, hj1Bv]
                    exact ih2 (topCur ||| (bCur.toBitVec.setWidth 64 <<< (8 * j)), j + 1)
                      m2 (by dsimp only; omega) ⟨rfl, by dsimp only; omega, htopNext⟩
          · have hjeq : j = rem := by omega
            rw [hjeq] at htopVal ⊢
            have hult2 : (BitVec.ofNat 64 rem).ult (len &&& 7#64) = false := by
              rw [hremBv, BitVec.ult]; simp
            have hshRem : (len &&& 7#64) <<< (3 : Nat) = BitVec.ofNat 64 (8 * rem) := by
              rw [hremBv]; apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq,
                show 2 ^ 3 = 8 by decide, Nat.mul_comm,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            have hdropEq : (bs.drop (8 * nw)).take rem = bs.drop (8 * nw) :=
              List.take_of_length_le (by simp; omega)
            rw [hdropEq] at htopVal
            have haccLt : topCur.toNat < 2 ^ (8 * rem) := by
              rw [htopVal]
              have h1 := littleEndian_lt (bs.drop (8 * nw))
              rw [List.length_drop, show bs.length - 8 * nw = rem by omega] at h1
              exact h1
            have hnwLtScr : nw < curScr.length := by omega
            have hmlS : (array64 st.scratchPtr curScr ⋆
                (BiPool.LimbsAt pool st ⋆ bytes src bs ⋆ R)) m2 := by
              simpa only [sep_assoc] using sb_swap12_iff.mp (by simpa only [sep_assoc] using hml)
            clear hml
            generalize hRst : (BiPool.LimbsAt pool st ⋆ bytes src bs ⋆ R) = Rst at hmlS
            sym =>
              fsteps_nogrp
              ftactic =>
                rename_i m3 pk3 hpk3Eq hpk3Len hm3
                rw [← hRst] at hm3
                obtain ⟨topFin, htopFinDef⟩ :
                    ∃ w, w = topCur ||| (1#64 <<< (8 * rem)) := ⟨_, rfl⟩
                have htopFinN : topFin.toNat =
                    littleEndian (bs.drop (8 * nw)) + 2 ^ (8 * rem) := by
                  rw [htopFinDef, bv64_or_sentinel_toNat hremLt8 haccLt, htopVal]
                have hvalFin : limbsVal (pk3.take nlimbs) = encodeBytes bs := by
                  rw [hnlimbsDef,
                    LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.limbsVal_take_succ (by omega)]
                  have htk : pk3.take nw = curScr.take nw := by
                    rw [hpk3Eq]; apply List.ext_getElem?
                    intro k; by_cases hk : k < nw
                    · rw [List.getElem?_take_of_lt hk, List.getElem?_take_of_lt hk,
                        List.getElem?_set_ne (by omega)]
                    · simp [List.getElem?_take, hk]
                  have hidxNw : len.toNat / 8 = nw := by omega
                  have hshMod : ((len &&& 7#64) <<< (3 : Nat)).toNat % 64 = 8 * rem := by
                    rw [hshRem, BitVec.toNat_ofNat]; omega
                  have hpkNw : pk3[nw]'(by omega) = topFin := by
                    rw [htopFinDef]; simp only [hpk3Eq, hidxNw, hshMod, List.getElem_set_self]
                  rw [htk, hVal, hpkNw, htopFinN, Nat.mul_add]
                  have h1 : littleEndian bs = littleEndian (bs.take (8 * nw)) +
                      2 ^ (64 * nw) * littleEndian (bs.drop (8 * nw)) := by
                    conv => lhs; rw [← List.take_append_drop (8 * nw) bs]
                    rw [littleEndian_append, List.length_take_of_le (by omega),
                      show 8 * (8 * nw) = 64 * nw by omega]
                  have h2 : 2 ^ (64 * nw) * 2 ^ (8 * rem) = 2 ^ (8 * bs.length) := by
                    rw [← Nat.pow_add, show 64 * nw + 8 * rem = 8 * bs.length by omega]
                  unfold encodeBytes; rw [h1, h2]; omega
                have hnlimbsToNat : (BitVec.ofNat 64 nlimbs).toNat = nlimbs := by
                  rw [BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by unfold lnSizedBytesMaxLen at hlenMax; omega)]
                refine wp_call_spec hPack ?_; dsimp only [vals, Arg.val]
                rw [show (len >>> 3) + 1#64 = BitVec.ofNat 64 nlimbs from hnlimbsBv]
                refine ⟨st, pk3, bytes src bs ⋆ R, hwf, Or.inl rfl,
                  by rw [hnlimbsToNat]; omega,
                  by simp only [show (0 : BitVec 64) = 0#64 from rfl, ↓reduceIte,
                       hnlimbsToNat, hvalFin, ← lnLimbs_eq_biLimbs, lnLimbs_encodeBytes]
                     unfold lnSizedBytesMaxLen at hlenMax; unfold biMaxLimbs; omega,
                  by simp only [show (0 : BitVec 64) = 0#64 from rfl, ↓reduceIte,
                       hnlimbsToNat, hvalFin, ← lnLimbs_eq_biLimbs, lnLimbs_encodeBytes]
                     exact hfree,
                  by simpa only [sep_assoc] using
                       sb_swap12_iff.mp (by simpa only [sep_assoc] using hm3), ?_⟩
                intro res st' m' hwf' hExt hlen' _ hne' hden' hm'
                dsimp only [wp]
                simp only [show (0 : BitVec 64) = 0#64 from rfl, ↓reduceIte,
                  hnlimbsToNat, hvalFin, ← lnLimbs_eq_biLimbs,
                  lnLimbs_encodeBytes] at hlen' hden'
                have hwfOut : PoolState.Wf { st' with scratch := pk3 } :=
                  ⟨hwf'.1, hwf'.2.1, by dsimp only; rw [hpk3Len, hscrL]; exact hwf3⟩
                have hExtOut : st.Extends { st' with scratch := pk3 } :=
                  ⟨hExt.1, hExt.2.1, hExt.2.2.1, by dsimp only; rw [hpk3Len, hscrL],
                   hExt.2.2.2.2.1, hExt.2.2.2.2.2⟩
                refine hQ res { st' with scratch := pk3 } m' hwfOut hExtOut
                  (by dsimp only; omega) hne' hden' ?_
                have hL : BiPool.LimbsAt pool { st' with scratch := pk3 } =
                    BiPool.LimbsAt pool st' := by
                  unfold BiPool.LimbsAt; dsimp only; rw [hpk3Len, hscrL, ← hExt.2.2.2.1]
                unfold BiPool.At; dsimp only; rw [hL, hExt.2.1]
                simpa only [sep_assoc] using hm')

public section

theorem ln_encode_sized_bytes_wp (Γ : Env) (hPack : Γ.Has "bi_pack_limbs" biPackLimbsSpec) :
    ∀ xs m Q X, lnEncodeSizedBytesSpec xs m Q X →
      Func.wp Γ ln_encode_sized_bytes.body xs m Q X := by
  rintro ⟨pool, src, len, ⟨⟩⟩ m Q X ⟨st, bs, R, hwf, hlenEq, hlenMax, hfree, hscr, hm, hQ⟩
  obtain ⟨nw, hnwDef⟩ : ∃ k, k = bs.length / 8 := ⟨_, rfl⟩
  obtain ⟨rem, hremDef⟩ : ∃ k, k = bs.length % 8 := ⟨_, rfl⟩
  obtain ⟨nlimbs, hnlimbsDef⟩ : ∃ k, k = nw + 1 := ⟨_, rfl⟩
  have hlenFit : bs.length ≤ 2 ^ 64 := by unfold lnSizedBytesMaxLen at hlenMax; omega
  have hlenToNat : len.toNat = bs.length := hlenEq.symm
  have hnwBv : len >>> (3 : Nat) = BitVec.ofNat 64 nw := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, hlenToNat, Nat.shiftRight_eq_div_pow, show 2 ^ 3 = 8 by decide,
      ← hnwDef, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold lnSizedBytesMaxLen at hlenMax; omega)]
  have hremBv : len &&& 7#64 = BitVec.ofNat 64 rem := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, hlenToNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (7 : Nat) % 2 ^ 64 = 2 ^ 3 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, show 2 ^ 3 = 8 by decide, ← hremDef,
      Nat.mod_eq_of_lt (by omega)]
  have hnlimbsBv : (len >>> (3 : Nat)) + 1#64 = BitVec.ofNat 64 nlimbs := by
    rw [hnwBv]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hnlimbsDef, hnwDef]
    unfold lnSizedBytesMaxLen at hlenMax; omega
  have hbaseBv : (len >>> (3 : Nat)) <<< (3 : Nat) = BitVec.ofNat 64 (8 * nw) := by
    rw [hnwBv]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold lnSizedBytesMaxLen at hlenMax; omega),
      Nat.shiftLeft_eq, show 2 ^ 3 = 8 by decide, Nat.mul_comm,
      Nat.mod_eq_of_lt (by unfold lnSizedBytesMaxLen at hlenMax; omega),
      Nat.mod_eq_of_lt (by unfold lnSizedBytesMaxLen at hlenMax; omega)]
  have hwf3 := hwf.2.2
  have hmBox : (cell64 (pool + 24#64) st.scratchPtr ⋆
      cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
      (cell64 pool st.limbsPtr ⋆ cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
       cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
       array64 st.limbsPtr st.limbs ⋆ array64 st.scratchPtr st.scratch ⋆
       bytes src bs ⋆ R)) m := by
    unfold BiPool.At BiPool.LimbsAt at hm
    simpa only [sep_assoc] using sb_box34_iff.mp (by simpa only [sep_assoc] using hm)
  generalize hRenc0 : (cell64 pool st.limbsPtr ⋆ cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
    cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
    array64 st.limbsPtr st.limbs ⋆ array64 st.scratchPtr st.scratch ⋆
    bytes src bs ⋆ R) = Renc0 at hmBox
  clear hRenc0
  dsimp only [Func.wp, ln_encode_sized_bytes, ln_encode_sized_bytes_body]
  sym =>
    fsteps_nogrp
    · ftactic => exfalso; unfold lnSizedBytesMaxLen at hlenMax; c0_grind
    · ftactic =>
        exfalso
        have h1 : st.scratch.length < nlimbs := by
          have : st.scratch.length % 2 ^ 64 < ((len >>> 3) + 1#64).toNat := by c0_grind
          rw [Nat.mod_eq_of_lt (by omega), hnlimbsBv, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by unfold lnSizedBytesMaxLen at hlenMax; omega)] at this
          exact this
        omega
    · ftactic =>
        clear hmBox Renc0
        refine wp_while_record_mem (ts := [i64]) (α := Nat × List (BitVec 64))
          (fun p => (BitVec.ofNat 64 p.1, ()))
          (fun p => nw - p.1)
          (fun p ml =>
            p.1 ≤ nw ∧ p.2.length = st.scratch.length ∧
            limbsVal (p.2.take p.1) = littleEndian (bs.take (8 * p.1)) ∧
            (BiPool.LimbsAt pool st ⋆ array64 st.scratchPtr p.2 ⋆ bytes src bs ⋆ R) ml)
          (fun L hL => by
            dsimp only [wp, vals, Arg.val]
            refine hL (0, st.scratch) m ⟨Nat.zero_le _, rfl, by simp [littleEndian], ?_⟩
            unfold BiPool.At at hm; simpa only [sep_assoc] using hm)
          (fun L ⟨i, curScr⟩ ml ⟨hiLe, hscrL, hVal, hml⟩ ih => by
            dsimp only [Blocks.get] at hiLe hscrL hVal hml ⊢
            have hiToNat : (BitVec.ofNat 64 i).toNat = i := by
              rw [BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by unfold lnSizedBytesMaxLen at hlenMax; omega)]
            by_cases hilt : i < nw
            · have hult : (BitVec.ofNat 64 i).ult (len >>> (3 : Nat)) = true := by
                rw [hnwBv, BitVec.ult, hiToNat, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by unfold lnSizedBytesMaxLen at hlenMax; omega)]
                exact decide_eq_true hilt
              have hoffBv : BitVec.ofNat 64 i <<< (3 : Nat) = BitVec.ofNat 64 (8 * i) := by
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_shiftLeft, hiToNat, BitVec.toNat_ofNat,
                  Nat.shiftLeft_eq, show 2 ^ 3 = 8 by decide, Nat.mul_comm,
                  Nat.mod_eq_of_lt (by unfold lnSizedBytesMaxLen at hlenMax; omega)]
              have hchunkL : ((bs.drop (8 * i)).take 8).length = 8 := by
                rw [List.length_take, List.length_drop]; omega
              rcases hch : (bs.drop (8 * i)).take 8 with
                _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3,
                  _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
                simp [hch] at hchunkL
              have hsrcSp := bytes_take_split src bs (k := 8 * i) (n := 8) (by omega) hlenFit
              rw [hch, bytes_8_cells] at hsrcSp
              have hmlBox : ((cell (t := i8) (src + BitVec.ofNat 64 (8 * i)) b0.toBitVec ⋆
                  cell (t := i8) (src + BitVec.ofNat 64 (8 * i) + 1#64) b1.toBitVec ⋆
                  cell (t := i8) (src + BitVec.ofNat 64 (8 * i) + 2#64) b2.toBitVec ⋆
                  cell (t := i8) (src + BitVec.ofNat 64 (8 * i) + 3#64) b3.toBitVec ⋆
                  cell (t := i8) (src + BitVec.ofNat 64 (8 * i) + 4#64) b4.toBitVec ⋆
                  cell (t := i8) (src + BitVec.ofNat 64 (8 * i) + 5#64) b5.toBitVec ⋆
                  cell (t := i8) (src + BitVec.ofNat 64 (8 * i) + 6#64) b6.toBitVec ⋆
                  cell (t := i8) (src + BitVec.ofNat 64 (8 * i) + 7#64) b7.toBitVec) ⋆
                  array64 st.scratchPtr curScr ⋆
                  (BiPool.LimbsAt pool st ⋆ bytes src (bs.take (8 * i)) ⋆
                   bytes (src + BitVec.ofNat 64 (8 * i + 8)) (bs.drop (8 * i + 8)) ⋆ R)) ml := by
                rw [hsrcSp] at hml
                exact sb_enc_loop1_iff.mp hml
              clear hml
              generalize hRL1 : (BiPool.LimbsAt pool st ⋆ bytes src (bs.take (8 * i)) ⋆
                bytes (src + BitVec.ofNat 64 (8 * i + 8)) (bs.drop (8 * i + 8)) ⋆ R) =
                RL1 at hmlBox
              have hiLtScr : i < curScr.length := by omega
              sym =>
                fsteps_nogrp
                ftactic =>
                  rename_i m1 pk hpkEq hpkLen hm1
                  clear hmlBox
                  obtain ⟨w8, hw8Def⟩ : ∃ w, w = (b0.toBitVec.setWidth 64) |||
                    (b1.toBitVec.setWidth 64 <<< (8 : Nat)) |||
                    (b2.toBitVec.setWidth 64 <<< (16 : Nat)) |||
                    (b3.toBitVec.setWidth 64 <<< (24 : Nat)) |||
                    (b4.toBitVec.setWidth 64 <<< (32 : Nat)) |||
                    (b5.toBitVec.setWidth 64 <<< (40 : Nat)) |||
                    (b6.toBitVec.setWidth 64 <<< (48 : Nat)) |||
                    (b7.toBitVec.setWidth 64 <<< (56 : Nat)) := ⟨_, rfl⟩
                  have hpkTake :
                      limbsVal (pk.take (i + 1)) = littleEndian (bs.take (8 * (i + 1))) := by
                    rw [LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.limbsVal_take_succ (by omega)]
                    have htk : pk.take i = curScr.take i := by
                      rw [hpkEq]; apply List.ext_getElem?
                      intro k; by_cases hk : k < i
                      · rw [List.getElem?_take_of_lt hk, List.getElem?_take_of_lt hk,
                          List.getElem?_set_ne (by omega)]
                      · simp [List.getElem?_take, hk]
                    have hpkI : pk[i]'(by omega) = w8 := by
                      rw [hw8Def]; simp only [hpkEq, List.getElem_set_self]
                    rw [htk, hVal, hpkI, hw8Def, pack8_toNat, ← hch,
                      show 8 * (i + 1) = 8 * i + 8 by omega, list_take_succ_chunk,
                      littleEndian_append, List.length_take_of_le (by omega),
                      show 8 * (8 * i) = 64 * i by omega]
                  have hi1Bv : BitVec.ofNat 64 i + 1 = BitVec.ofNat 64 (i + 1) := by
                    apply BitVec.eq_of_toNat_eq; unfold lnSizedBytesMaxLen at hlenMax; c0_grind
                  rw [hi1Bv]
                  refine ih (i + 1, pk) m1 (by dsimp only; omega)
                    ⟨by dsimp only; omega, by dsimp only; rw [hpkLen, hscrL], hpkTake, ?_⟩
                  rw [← hRL1] at hm1
                  rw [hsrcSp]
                  exact sb_enc_loop1_iff.mpr (by simpa only [sep_assoc] using hm1)
            · have hieq : i = nw := by omega
              rw [hieq] at hVal ⊢
              have hult : (BitVec.ofNat 64 nw).ult (len >>> (3 : Nat)) = false := by
                rw [hnwBv, BitVec.ult]; simp
              sym =>
                fsteps_nogrp
                ftactic =>
                  exact ln_encode_tail_wp hPack hwf hlenFit hlenToNat hlenMax hfree hscr
                    hnwDef hremDef hnlimbsDef hremBv hnlimbsBv hbaseBv hscrL hVal hml hQ)

/-! ## 3. `ln_sized_bytes_len_wp` -/

theorem ln_sized_bytes_len_wp (Γ : Env) :
    ∀ xs m Q X, lnSizedBytesLenSpec xs m Q X →
      Func.wp Γ ln_sized_bytes_len.body xs m Q X := by
  rintro ⟨pool, a, ⟨⟩⟩ m Q X ⟨st, n, R, hwf, hden, hm, hValid, hInvalid⟩
  dsimp only [Func.wp, ln_sized_bytes_len, ln_sized_bytes_len_body]
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hn0 : n = 0 := (lnDenotes_eq_one_iff hden).mp (by assumption)
        exact hInvalid (fun ⟨⟨hpos, _⟩, _⟩ => by omega)
    · ftactic =>
        have hnNe0 : n ≠ 0 := fun h0 => by
          have := (lnDenotes_eq_one_iff hden).mpr h0; contradiction
        have hnPos : 0 < n := Nat.pos_of_ne_zero hnNe0
        refine wp_join_group (ts := [i64, i64])
          (fun r m0 => m0 = m ∧
            r.1 = BitVec.ofNat 64 (lnLimbs n) ∧
            r.2.1 ≠ 0#64 ∧
            n.log2 = 64 * (lnLimbs n - 1) + (63 - r.2.1.clz.toNat)) ?_ ?_
        · rintro _ ⟨nlBv, topBv, ⟨⟩⟩ m0 ⟨hm0, hnlEq, htopNe, hlogEq⟩
          dsimp only at hnlEq htopNe hlogEq
          subst hm0; subst hnlEq
          have hnlPos : 1 ≤ lnLimbs n := lnLimbs_pos_of_ne_zero hnNe0
          have hnlMax : lnLimbs n < biMaxLimbs := lnDenotes_limbs_lt_max hden
          have hclzLt : topBv.clz.toNat < 64 := clz64_lt_of_ne_zero htopNe
          have hbitEq : 63#64 - topBv.clz = BitVec.ofNat 64 (63 - topBv.clz.toNat) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
              rw [show (63#64 : BitVec 64).toNat = 63 from rfl]; omega)),
              show (63#64 : BitVec 64).toNat = 63 from rfl,
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hbitN : (63#64 - topBv.clz).toNat = 63 - topBv.clz.toNat := by
            rw [hbitEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hblenBv : ((BitVec.ofNat 64 (lnLimbs n) - 1#64) <<< (3 : Nat)) +
              ((63#64 - topBv.clz) >>> (3 : Nat)) = BitVec.ofNat 64 (byteLen n) := by
            unfold byteLen
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
              hbitN, bv64_ofNat_sub_one hnlPos (by unfold biMaxLimbs at hnlMax; omega),
              BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by unfold biMaxLimbs at hnlMax; omega),
              Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, show 2 ^ 3 = 8 by decide, hlogEq]
            unfold biMaxLimbs at hnlMax
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega)]
            omega
          have hblenBv' : ((BitVec.ofNat 64 (lnLimbs n) - 1) <<< OfNat.ofNat 3) +
              ((63 - topBv.clz) >>> OfNat.ofNat 3) = BitVec.ofNat 64 (byteLen n) := hblenBv
          sym =>
            fsteps
            · ftactic =>
                have handNe : ((63#64 - topBv.clz) &&& 7#64) ≠ 0#64 := by c0_grind
                have hmodNe : n.log2 % 8 ≠ 0 := by
                  have h1 : ((63#64 - topBv.clz) &&& 7#64).toNat = (63 - topBv.clz.toNat) % 8 := by
                    rw [BitVec.toNat_and, hbitN, show (7#64 : BitVec 64).toNat = 2 ^ 3 - 1 from rfl,
                      Nat.and_two_pow_sub_one_eq_mod, show 2 ^ 3 = 8 by decide]
                  have h2 : ((63#64 - topBv.clz) &&& 7#64).toNat ≠ 0 := fun h0 =>
                    handNe (BitVec.eq_of_toNat_eq h0)
                  rw [hlogEq]; omega
                exact hInvalid (fun ⟨⟨_, hm8⟩, _⟩ => hmodNe hm8)
            · ftactic =>
                have hlt : byteLen n < 2 ^ 64 := by
                  unfold byteLen; unfold biMaxLimbs at hnlMax; omega
                have hblenGt : lnSizedBytesMaxLen < byteLen n := by
                  have h1 : lnSizedBytesMaxLen <
                      (((BitVec.ofNat 64 (lnLimbs n) - 1) <<< OfNat.ofNat 3) +
                        ((63 - topBv.clz) >>> OfNat.ofNat 3)).toNat := by
                    unfold lnSizedBytesMaxLen; c0_grind
                  rw [hblenBv', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h1
                  exact h1
                exact hInvalid (fun ⟨_, hle⟩ => by omega)
            · ftactic =>
                have handEq : ((63#64 - topBv.clz) &&& 7#64) = 0#64 := by c0_grind
                have hmod0 : n.log2 % 8 = 0 := by
                  have h1 : ((63#64 - topBv.clz) &&& 7#64).toNat = (63 - topBv.clz.toNat) % 8 := by
                    rw [BitVec.toNat_and, hbitN, show (7#64 : BitVec 64).toNat = 2 ^ 3 - 1 from rfl,
                      Nat.and_two_pow_sub_one_eq_mod, show 2 ^ 3 = 8 by decide]
                  rw [handEq] at h1; simp at h1; rw [hlogEq]; omega
                have hlt : byteLen n < 2 ^ 64 := by
                  unfold byteLen; unfold biMaxLimbs at hnlMax; omega
                have hblenLe : byteLen n ≤ lnSizedBytesMaxLen := by
                  have h1 : (((BitVec.ofNat 64 (lnLimbs n) - 1) <<< OfNat.ofNat 3) +
                      ((63 - topBv.clz) >>> OfNat.ofNat 3)).toNat ≤ lnSizedBytesMaxLen := by
                    unfold lnSizedBytesMaxLen; c0_grind
                  rw [hblenBv', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h1
                  exact h1
                rw [hblenBv']
                exact hValid ⟨⟨hnPos, hmod0⟩, hblenLe⟩
        · intro J hJ
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hodd : (a &&& 1#64) ≠ 0#64 := by c0_grind
                obtain ⟨hn62, hshr, hshrN⟩ := lnDenotes_inline_shr1 hden hodd
                have hnl1 : lnLimbs n = 1 := limbLenNat_eq_one_of_pos_lt hnPos (by omega)
                have htopNe : a >>> (1 : Nat) ≠ 0#64 := fun h0 => hnNe0 (by
                  have := congrArg BitVec.toNat h0; rw [hshrN] at this; exact this)
                have hclz : (a >>> (1 : Nat)).clz.toNat = 64 - (n.log2 + 1) := by
                  rw [BitVec.toNat_clz]
                  have hne' : a >>> (1 : Nat) ≠ 0 := htopNe
                  simp only [hne', ↓reduceIte, hshrN]
                have hlogLt : n.log2 < 64 := (Nat.log2_lt hnNe0).mpr (by omega)
                exact ⟨rfl, by rw [hnl1]; rfl, htopNe, by rw [hnl1, hclz]; omega⟩
            · ftactic =>
                have hev : (a &&& 1#64) = 0#64 := by c0_grind
                obtain ⟨hbound, htopBound, hge62, hidxEq, hlen, hn1, hnm, hidxBv, hget, hdecN,
                  hval, htopNe⟩ := lnDenotes_promoted hwf hden hev
                have hwf2 := hwf.2.1
                have hbound' : a.toNat / 2 - 1 < st.limbs.length := hidxEq ▸ hbound
                have hget' : st.limbs[a.toNat / 2 - 1]'hbound' = BitVec.ofNat 64 (2 * lnLimbs n) :=
                  by simpa only [hidxEq] using hget
                have hidxPos : 0 < a.toNat / 2 := by
                  have hne0 : a ≠ 0#64 := BigInt.Denotes.ne_zero hden
                  have ha2 : 0 < a.toNat := bv64_toNat_pos_of_ne hne0
                  have haEven : a.toNat % 2 = 0 := by
                    have := congrArg BitVec.toNat hev
                    rw [BitVec.toNat_and, show (1#64).toNat = 1 from rfl,
                      Nat.and_one_is_mod] at this
                    exact this
                  omega
                have hm0 : (cell64 pool st.limbsPtr ⋆ array64 st.limbsPtr st.limbs ⋆
                    (cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
                     cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
                     cell64 (pool + 24#64) st.scratchPtr ⋆
                     cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
                     array64 st.scratchPtr st.scratch ⋆ R)) m := by
                  unfold BiPool.At BiPool.LimbsAt at hm
                  simpa only [sep_assoc] using sb_box0L_iff.mp (by simpa only [sep_assoc] using hm)
                clear hm
                generalize hRlen0 : (cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
                  cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
                  cell64 (pool + 24#64) st.scratchPtr ⋆
                  cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
                  array64 st.scratchPtr st.scratch ⋆ R) = Rlen0 at hm0
                clear hRlen0
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      exfalso
                      have h0 : st.limbs[a.toNat / 2 - 1]'hbound' >>> (1 : Nat) = 0#64 := by
                        c0_grind
                      rw [hget', hdecN] at h0
                      have := congrArg BitVec.toNat h0
                      rw [BitVec.toNat_ofNat, show (0#64).toNat = 0 from rfl,
                        Nat.mod_eq_of_lt (by unfold biMaxLimbs at hnm; omega)] at this
                      omega
                  · ftactic =>
                      let idx := (a >>> (1 : Nat)).toNat - 1
                      let nl := lnLimbs n
                      have hnlBv : st.limbs[a.toNat / 2 - 1]'hbound' >>> (1 : Nat) =
                          BitVec.ofNat 64 nl := by
                        rw [hget', hdecN]
                      let slice := (st.limbs.drop (idx + 1)).take nl
                      have hsliceL : slice.length = nl := by
                        simp only [slice, List.length_take, List.length_drop]; omega
                      have hsliceNe : slice ≠ [] := List.ne_nil_of_length_pos (by omega)
                      have hlastEq : slice.getLast hsliceNe = st.limbs[idx + nl]'htopBound := by
                        rw [List.getLast_eq_getElem]
                        simp only [slice, List.getElem_take, List.getElem_drop, hsliceL]
                        congr 1; omega
                      have hlastNe : slice.getLast hsliceNe ≠ 0#64 := by
                        rw [hlastEq]; exact htopNe
                      have hlog := limbsVal_log2 hsliceNe hlastNe
                      rw [hval, hsliceL, hlastEq] at hlog
                      have hclzLt := clz64_lt_of_ne_zero htopNe
                      have htopIdx : a.toNat / 2 +
                          (st.limbs[a.toNat / 2 - 1]'hbound').toNat / 2 - 1 = idx + nl := by
                        rw [hget', BitVec.toNat_ofNat,
                          Nat.mod_eq_of_lt (by unfold biMaxLimbs at hnm; omega)]
                        omega
                      have htopB' : a.toNat / 2 +
                          (st.limbs[a.toNat / 2 - 1]'hbound').toNat / 2 - 1 <
                          st.limbs.length := htopIdx ▸ htopBound
                      have htopEq : st.limbs[a.toNat / 2 +
                          (st.limbs[a.toNat / 2 - 1]'hbound').toNat / 2 - 1]'htopB' =
                          st.limbs[idx + nl]'htopBound := by
                        simp only [htopIdx]
                      exact ⟨rfl, hnlBv, by rw [htopEq]; exact htopNe,
                        by rw [htopEq, hlog]; dsimp only [idx, nl] at *; omega⟩

/-! ## 4. `ln_decode_sized_bytes_wp` -/

private c0_subexpr! ln_decode_inline_sub from ln_decode_sized_bytes_body at
  [callSkip, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzT]

private c0_subexpr! ln_decode_promoted_sub from ln_decode_sized_bytes_body at
  [callSkip, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF]

private c0_subexpr! ln_decode_rem_sub from ln_decode_sized_bytes_body at
  [callSkip, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, body 0, to_jnz, jnzF, to_jnz, jnzF]

private theorem sb_dec_split_iff {C0 C1 C2 C3 C4 L0 L1 L2 Scr Reg R : Mem 64 → Prop} {m : Mem 64} :
    ((C0 ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ (L0 ⋆ L1 ⋆ L2)) ⋆ Scr ⋆ Reg ⋆ R) m ↔
    (L1 ⋆ Reg ⋆ (C0 ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ L0 ⋆ L2 ⋆ Scr ⋆ R)) m := by
  simp only [sep_assoc]
  rw [sep_swap12_sb L0 L1, sep_swap12_sb C4 L1, sep_swap12_sb C3 L1, sep_swap12_sb C2 L1,
    sep_swap12_sb C1 L1, sep_swap12_sb C0 L1,
    sep_swap12_sb Scr Reg, sep_swap12_sb L2 Reg, sep_swap12_sb L0 Reg,
    sep_swap12_sb C4 Reg, sep_swap12_sb C3 Reg, sep_swap12_sb C2 Reg,
    sep_swap12_sb C1 Reg, sep_swap12_sb C0 Reg]

private theorem ln_decode_inline_wp (Γ : Env)
    {pool a dst dstCap : BitVec 64} {st : PoolState} {n L : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hden : LeanNat.Denotes st a n)
    (hm : (BiPool.At pool st ⋆ region dst dstCap.toNat ⋆ R) m)
    (hValid : ∀ m',
      (BiPool.At pool st ⋆ bytes dst (decodeBytes n) ⋆
       region (dst + BitVec.ofNat 64 L) (dstCap.toNat - L) ⋆ R) m' →
      Q (BitVec.ofNat 64 L, ()) m')
    (hEnc : IsEncodedBytes n) (hLDef : L = byteLen n)
    (hleCap : L ≤ dstCap.toNat) (hLToNat : (BitVec.ofNat 64 L).toNat = L)
    (hodd : (a &&& 1#64) ≠ 0#64) :
    wp Γ Q X (ln_decode_inline_sub a dst (BitVec.ofNat 64 L)) m := by
  have hcapFit : dstCap.toNat ≤ 2 ^ 64 := Nat.le_of_lt dstCap.isLt
  obtain ⟨hn62, _, hshrN⟩ := lnDenotes_inline_shr1 hden hodd
  have hLLt8 : L < 8 := by
    have hlogLt : n.log2 < 62 := (Nat.log2_lt (Nat.ne_of_gt hEnc.1)).mpr hn62
    rw [hLDef]; unfold byteLen; omega
  obtain ⟨dec, hdecDef⟩ : ∃ d, d = decodeBytes n := ⟨_, rfl⟩
  rw [← hdecDef] at hValid
  have hdecL : dec.length = L := by rw [hdecDef, hLDef, decodeBytes_length]
  dsimp only [ln_decode_inline_sub]
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_record (ts := [i64]) (α := Nat)
        (fun j => (BitVec.ofNat 64 j, ())) (fun j => L - j) (fun j => j ≤ L)
        (fun j => BiPool.At pool st ⋆ bytes dst (dec.take j) ⋆
          region (dst + BitVec.ofNat 64 j) (dstCap.toNat - j)) R
        (fun L1 hL1 => by
          dsimp only [wp, vals, Arg.val]
          refine hL1 0 m (Nat.zero_le _) ?_
          rw [List.take_zero, bytes_nil, sep_emp, Nat.sub_zero,
            show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
          simpa only [sep_assoc] using hm)
        (fun L1 j ml hjLe hml ih => by
          dsimp only [Blocks.get] at hml ⊢
          have hjToNat : (BitVec.ofNat 64 j).toNat = j := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          by_cases hjlt : j < L
          · have hult : (BitVec.ofNat 64 j).ult (BitVec.ofNat 64 L) = true := by
              rw [BitVec.ult, hjToNat, hLToNat]; exact decide_eq_true hjlt
            have hsh3 : BitVec.ofNat 64 j <<< (3 : Nat) = BitVec.ofNat 64 (8 * j) := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_shiftLeft, hjToNat, BitVec.toNat_ofNat,
                Nat.shiftLeft_eq, show 2 ^ 3 = 8 by decide, Nat.mul_comm,
                Nat.mod_eq_of_lt (by omega)]
            rw [region_pop_chunk dst (k := j) (step := 1) (total := dstCap.toNat)
              (by omega) hcapFit] at hml
            have hreg1 : (region (dst + BitVec.ofNat 64 j) 1 ⋆
                (BiPool.At pool st ⋆ bytes dst (dec.take j) ⋆
                 region (dst + BitVec.ofNat 64 (j + 1)) (dstCap.toNat - (j + 1)) ⋆ R)) ml := by
              have h0 : (BiPool.At pool st ⋆ (bytes dst (dec.take j) ⋆
                  (region (dst + BitVec.ofNat 64 j) 1 ⋆
                   (region (dst + BitVec.ofNat 64 (j + 1)) (dstCap.toNat - (j + 1)) ⋆ R)))) ml :=
                by simpa only [sep_assoc] using hml
              rw [sep_swap12_sb (bytes dst (dec.take j)) (region _ 1),
                sep_swap12_sb (BiPool.At pool st) (region _ 1)] at h0
              simpa only [sep_assoc] using h0
            have hcell1 := sep_mono (fun _ hx => region_to_cell_bits (b := 1) hx) hreg1
            rw [sep_ex_l] at hcell1
            obtain ⟨v0, hm_c⟩ := hcell1
            clear hml hreg1
            have hj1Eq : (BitVec.ofNat 64 j).toNat + (1 : BitVec 64).toNat = j + 1 := by
              rw [hjToNat]; rfl
            sym =>
              fsteps_nogrp
              · tactic => rw [hj1Eq]; omega
              · tactic => rw [hj1Eq]; omega
              · tactic =>
                  rename_i m1 hm1
                  have hbyteEq : ((a >>> (1 : Nat) >>> (8 * j)) &&& 255#64).setWidth 8 =
                      (dec[j]'(by omega)).toBitVec := by
                    rw [decode_byte_from_word (a >>> (1 : Nat)) (by omega), hshrN]
                    simp only [hdecDef]
                    congr 1
                    have hg := getByte_decodeBytes n j (hLDef ▸ hjlt)
                    rw [getByte_eq_getByteRaw (hLDef ▸ hjlt)] at hg
                    unfold getByteRaw at hg; rw [Nat.shiftRight_eq_div_pow] at hg
                    exact hg.symm
                  have htkSucc : dec.take (j + 1) = dec.take j ++ [dec[j]'(by omega)] := by
                    rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; rfl
                  have hmod64 : (BitVec.ofNat 64 (8 * j)).toNat % 64 = 8 * j := by
                    rw [BitVec.toNat_ofNat]; omega
                  rw [hsh3, hmod64, hbyteEq, cell_i8_eq_bytes] at hm1
                  rw [hj1Eq, htkSucc, bytes_append_split dst _ _ j
                    (List.length_take_of_le (by omega)) (by simp; omega)]
                  have h0 : (bytes (dst + BitVec.ofNat 64 j) [dec[j]'(by omega)] ⋆
                      (BiPool.At pool st ⋆ (bytes dst (dec.take j) ⋆
                       (region (dst + BitVec.ofNat 64 (j + 1)) (dstCap.toNat - (j + 1)) ⋆
                        R)))) m1 := by simpa only [sep_assoc] using hm1
                  rw [sep_swap12_sb (bytes _ [_]) (BiPool.At pool st),
                    sep_swap12_sb (bytes _ [_]) (bytes dst (dec.take j))] at h0
                  simpa only [sep_assoc] using h0
          · have hjeq : j = L := by omega
            rw [hjeq] at hml ⊢
            have hult : (BitVec.ofNat 64 L).ult (BitVec.ofNat 64 L) = false := by
              rw [BitVec.ult]; simp
            sym =>
              fsteps_nogrp
              ftactic =>
                rw [List.take_of_length_le (by omega)] at hml
                simpa only [sep_assoc] using hml)

private theorem ln_decode_rem_wp {Γ : Env}
    {dst dstCap limbsBase : BitVec 64} {n L nw rem : Nat}
    {slice : List (BitVec 64)} {dec : List UInt8}
    {Rop : Mem 64 → Prop} {ml : Mem 64} {Q : Post [i64]} {X : XPost}
    (hcapFit : dstCap.toNat ≤ 2 ^ 64)
    (hMaxLen : L ≤ lnSizedBytesMaxLen) (hleCap : L ≤ dstCap.toNat)
    (hLDef : L = byteLen n) (hnwDef : nw = L / 8) (hremDef : rem = L % 8)
    (hdecDef : dec = decodeBytes n) (hdecL : dec.length = L)
    (hsliceL : slice.length = nw + 1) (hvalSlice : limbsVal slice = n)
    (hnwBv : BitVec.ofNat 64 L >>> (3 : Nat) = BitVec.ofNat 64 nw)
    (hremBv : BitVec.ofNat 64 L &&& 7#64 = BitVec.ofNat 64 rem)
    (hml : (array64 limbsBase slice ⋆ bytes dst (dec.take (8 * nw)) ⋆
      region (dst + BitVec.ofNat 64 (8 * nw)) (dstCap.toNat - 8 * nw) ⋆ Rop) ml)
    (hDone : ∀ m', (array64 limbsBase slice ⋆ bytes dst dec ⋆
      region (dst + BitVec.ofNat 64 L) (dstCap.toNat - L) ⋆ Rop) m' →
      Q (BitVec.ofNat 64 L, ()) m') :
    wp Γ Q X (ln_decode_rem_sub dst (BitVec.ofNat 64 L) limbsBase
      (BitVec.ofNat 64 L >>> (3 : Nat)) (BitVec.ofNat 64 L &&& 7#64)) ml := by
  have hbaseBv : (BitVec.ofNat 64 L >>> (3 : Nat)) <<< (3 : Nat) = BitVec.ofNat 64 (8 * nw) := by
    rw [hnwBv]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold lnSizedBytesMaxLen at hMaxLen; omega),
      Nat.shiftLeft_eq, show 2 ^ 3 = 8 by decide, Nat.mul_comm,
      Nat.mod_eq_of_lt (by unfold lnSizedBytesMaxLen at hMaxLen; omega),
      Nat.mod_eq_of_lt (by unfold lnSizedBytesMaxLen at hMaxLen; omega)]
  have hnwLtSlice : nw < slice.length := by omega
  have hnwIdx : (BitVec.ofNat 64 L >>> (3 : Nat)).toNat = nw := by
    rw [hnwBv, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold lnSizedBytesMaxLen at hMaxLen; omega)]
  have hremLt8 : rem < 8 := by rw [hremDef]; omega
  dsimp only [ln_decode_rem_sub]
  sym =>
    fsteps_nogrp
    ftactic =>
      obtain ⟨wTop, hwTopDef⟩ : ∃ w, w = slice[nw]'hnwLtSlice := ⟨_, rfl⟩
      have hBTop : L / 8 < slice.length := hnwDef ▸ hnwLtSlice
      have hwTopEq : slice[L / 8]'hBTop = wTop := by
        rw [hwTopDef]; simp only [← hnwDef]
      rw [hwTopEq]
      refine wp_while_record (ts := [i64]) (α := Nat)
        (fun j => (BitVec.ofNat 64 j, ())) (fun j => rem - j) (fun j => j ≤ rem)
        (fun j => array64 limbsBase slice ⋆ bytes dst (dec.take (8 * nw + j)) ⋆
          region (dst + BitVec.ofNat 64 (8 * nw + j)) (dstCap.toNat - (8 * nw + j))) Rop
        (fun L2 hL2 => by
          dsimp only [wp, vals, Arg.val]
          refine hL2 0 ml (Nat.zero_le _) ?_
          simpa only [Nat.add_zero, sep_assoc] using hml)
        (fun L2 j m2 hjLe hm2 ih2 => by
          dsimp only [Blocks.get] at hm2 ⊢
          have hjToNat : (BitVec.ofNat 64 j).toNat = j := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          by_cases hjlt : j < rem
          · have hult2 : (BitVec.ofNat 64 j).ult (BitVec.ofNat 64 L &&& 7#64) = true := by
              rw [hremBv, BitVec.ult, hjToNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              exact decide_eq_true hjlt
            have hsh3 : BitVec.ofNat 64 j <<< (3 : Nat) = BitVec.ofNat 64 (8 * j) := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_shiftLeft, hjToNat, BitVec.toNat_ofNat,
                Nat.shiftLeft_eq, show 2 ^ 3 = 8 by decide, Nat.mul_comm,
                Nat.mod_eq_of_lt (by omega)]
            rw [region_pop_chunk dst (k := 8 * nw + j) (step := 1)
              (total := dstCap.toNat) (by omega) hcapFit] at hm2
            have hreg1 : (region (dst + BitVec.ofNat 64 (8 * nw + j)) 1 ⋆
                (array64 limbsBase slice ⋆ bytes dst (dec.take (8 * nw + j)) ⋆
                 region (dst + BitVec.ofNat 64 (8 * nw + j + 1))
                   (dstCap.toNat - (8 * nw + j + 1)) ⋆ Rop)) m2 := by
              simpa only [sep_assoc] using sb_pull3_of3_iff.mp (by simpa only [sep_assoc] using hm2)
            have hcell1 := sep_mono (fun _ hx => region_to_cell_bits (b := 1) hx) hreg1
            rw [sep_ex_l] at hcell1
            obtain ⟨v0, hm2_c⟩ := hcell1
            clear hm2 hreg1
            have hj1Eq : (BitVec.ofNat 64 j).toNat + (1 : BitVec 64).toNat = j + 1 := by
              rw [hjToNat]; rfl
            sym =>
              fsteps_nogrp
              · tactic => rw [hj1Eq]; omega
              · tactic => rw [hj1Eq]; omega
              · tactic =>
                  rename_i m3 hm3
                  have hbyteEq : ((wTop >>> (8 * j)) &&& 255#64).setWidth 8 =
                      (dec[8 * nw + j]'(by omega)).toBitVec := by
                    rw [decode_byte_from_word wTop (by omega), hwTopDef]
                    simp only [hdecDef]
                    congr 1
                    exact limb_byte_eq_decodeBytes hvalSlice hnwLtSlice (by omega) (by omega)
                  have htkSucc : dec.take (8 * nw + j + 1) =
                      dec.take (8 * nw + j) ++ [dec[8 * nw + j]'(by omega)] := by
                    rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; rfl
                  have hmod64 : (BitVec.ofNat 64 (8 * j)).toNat % 64 = 8 * j := by
                    rw [BitVec.toNat_ofNat]; omega
                  rw [hsh3, hmod64, hbyteEq, cell_i8_eq_bytes] at hm3
                  rw [hj1Eq, show 8 * nw + (j + 1) = 8 * nw + j + 1 by omega, htkSucc,
                    bytes_append_split dst _ _ (8 * nw + j)
                      (List.length_take_of_le (by omega)) (by simp; omega)]
                  simpa only [sep_assoc] using
                    sb_push1_to2_iff.mp (by simpa only [sep_assoc] using hm3)
          · have hjeq : j = rem := by omega
            rw [hjeq] at hm2 ⊢
            have hult2 : (BitVec.ofNat 64 rem).ult (BitVec.ofNat 64 L &&& 7#64) = false := by
              rw [hremBv, BitVec.ult]; simp
            sym =>
              fsteps_nogrp
              ftactic =>
                have hLsum : 8 * nw + rem = L := by omega
                rw [hLsum, List.take_of_length_le (by omega)] at hm2
                simpa only [sep_assoc] using hm2)

private theorem ln_decode_promoted_wp (Γ : Env)
    {pool a dst dstCap : BitVec 64} {st : PoolState} {n L : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf) (hden : LeanNat.Denotes st a n)
    (hm : (BiPool.At pool st ⋆ region dst dstCap.toNat ⋆ R) m)
    (hValid : ∀ m',
      (BiPool.At pool st ⋆ bytes dst (decodeBytes n) ⋆
       region (dst + BitVec.ofNat 64 L) (dstCap.toNat - L) ⋆ R) m' →
      Q (BitVec.ofNat 64 L, ()) m')
    (hEnc : IsEncodedBytes n) (hLDef : L = byteLen n)
    (hMaxLen : L ≤ lnSizedBytesMaxLen) (hleCap : L ≤ dstCap.toNat)
    (hLToNat : (BitVec.ofNat 64 L).toNat = L)
    (hev : (a &&& 1#64) = 0#64) :
    wp Γ Q X (ln_decode_promoted_sub pool a dst (BitVec.ofNat 64 L)) m := by
  have hwf1 := hwf.1; have hwf2 := hwf.2.1
  have hcapFit : dstCap.toNat ≤ 2 ^ 64 := Nat.le_of_lt dstCap.isLt
  obtain ⟨hbound, htopBound, _, hidxEq, hlen, _, _, hidxBv, hget, _, hval, htopNe⟩ :=
    lnDenotes_promoted hwf hden hev
  obtain ⟨idx, hidxDef⟩ : ∃ k, k = (a >>> (1 : Nat)).toNat - 1 := ⟨_, rfl⟩
  obtain ⟨nw, hnwDef⟩ : ∃ k, k = L / 8 := ⟨_, rfl⟩
  obtain ⟨rem, hremDef⟩ : ∃ k, k = L % 8 := ⟨_, rfl⟩
  have hnlEq : lnLimbs n = nw + 1 := by
    rw [hnwDef, hLDef]; exact lnLimbs_of_isEncodedBytes hEnc
  obtain ⟨dec, hdecDef⟩ : ∃ d, d = decodeBytes n := ⟨_, rfl⟩
  rw [← hdecDef] at hValid
  have hdecL : dec.length = L := by rw [hdecDef, hLDef, decodeBytes_length]
  obtain ⟨slice, hsliceDef⟩ : ∃ s, s = (st.limbs.drop (idx + 1)).take (nw + 1) := ⟨_, rfl⟩
  have hsliceL : slice.length = nw + 1 := by
    rw [hsliceDef]; simp only [List.length_take, List.length_drop]; omega
  have hvalSlice : limbsVal slice = n := by
    rw [hsliceDef, hidxDef, ← hnlEq]; exact hval
  have hnwBv : BitVec.ofNat 64 L >>> (3 : Nat) = BitVec.ofNat 64 nw := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, hLToNat, Nat.shiftRight_eq_div_pow,
      show 2 ^ 3 = 8 by decide, ← hnwDef, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold lnSizedBytesMaxLen at hMaxLen; omega)]
  have hremBv : BitVec.ofNat 64 L &&& 7#64 = BitVec.ofNat 64 rem := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, hLToNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (7 : Nat) % 2 ^ 64 = 2 ^ 3 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, show 2 ^ 3 = 8 by decide, ← hremDef,
      Nat.mod_eq_of_lt (by omega)]
  obtain ⟨limbsBase, hlbDef⟩ : ∃ p, p = st.limbsPtr + BitVec.ofNat 64 (8 * (idx + 1)) := ⟨_, rfl⟩
  have hlimbsPtr : st.limbsPtr + ((a >>> (1 : Nat)) - 1#64) * 8#64 + 1#64 * 8#64 = limbsBase := by
    rw [hidxBv, ← hidxDef, hlbDef]; exact bv64_ptr_add_mul8_one st.limbsPtr (by omega)
  have hspLimb := array64_split3 st.limbsPtr st.limbs (idx + 1) (nw + 1) (by omega)
  rw [← hsliceDef, ← hlbDef] at hspLimb
  let RPool : Mem 64 → Prop :=
    cell64 pool st.limbsPtr ⋆
    cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
    cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
    cell64 (pool + 24#64) st.scratchPtr ⋆
    cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
    array64 st.limbsPtr (st.limbs.take (idx + 1)) ⋆
    array64 (st.limbsPtr + BitVec.ofNat 64 (8 * (idx + 1 + (nw + 1))))
      (st.limbs.drop (idx + 1 + (nw + 1))) ⋆
    array64 st.scratchPtr st.scratch ⋆ R
  have hmSplit : (array64 limbsBase slice ⋆ region dst dstCap.toNat ⋆ RPool) m := by
    unfold BiPool.At BiPool.LimbsAt at hm
    rw [hspLimb] at hm; exact sb_dec_split_iff.mp hm
  have hDone : ∀ m', (array64 limbsBase slice ⋆ bytes dst dec ⋆
      region (dst + BitVec.ofNat 64 L) (dstCap.toNat - L) ⋆ RPool) m' →
      Q (BitVec.ofNat 64 L, ()) m' := by
    intro m' hm'
    apply hValid m'
    unfold BiPool.At BiPool.LimbsAt; rw [hspLimb]
    dsimp only [RPool] at hm'
    have hmPair : (array64 limbsBase slice ⋆
        (bytes dst dec ⋆ region (dst + BitVec.ofNat 64 L) (dstCap.toNat - L)) ⋆
        (cell64 pool st.limbsPtr ⋆ cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
         cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
         cell64 (pool + 24#64) st.scratchPtr ⋆
         cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
         array64 st.limbsPtr (st.limbs.take (idx + 1)) ⋆
         array64 (st.limbsPtr + BitVec.ofNat 64 (8 * (idx + 1 + (nw + 1))))
           (st.limbs.drop (idx + 1 + (nw + 1))) ⋆
         array64 st.scratchPtr st.scratch ⋆ R)) m' := by simpa only [sep_assoc] using hm'
    simpa only [sep_assoc] using sb_dec_split_iff.mpr hmPair
  have hmLoad : (cell64 pool st.limbsPtr ⋆ (array64 limbsBase slice ⋆
      region dst dstCap.toNat ⋆
      (cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
       cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
       cell64 (pool + 24#64) st.scratchPtr ⋆
       cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
       array64 st.limbsPtr (st.limbs.take (idx + 1)) ⋆
       array64 (st.limbsPtr + BitVec.ofNat 64 (8 * (idx + 1 + (nw + 1))))
         (st.limbs.drop (idx + 1 + (nw + 1))) ⋆
       array64 st.scratchPtr st.scratch ⋆ R))) m := by
    dsimp only [RPool] at hmSplit
    simpa only [sep_assoc] using sb_pull3_of3_iff.mp (by simpa only [sep_assoc] using hmSplit)
  clear hm
  generalize hRld0 : (array64 limbsBase slice ⋆ region dst dstCap.toNat ⋆
    (cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
     cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
     cell64 (pool + 24#64) st.scratchPtr ⋆
     cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
     array64 st.limbsPtr (st.limbs.take (idx + 1)) ⋆
     array64 (st.limbsPtr + BitVec.ofNat 64 (8 * (idx + 1 + (nw + 1))))
       (st.limbs.drop (idx + 1 + (nw + 1))) ⋆
     array64 st.scratchPtr st.scratch ⋆ R)) = Rld0 at hmLoad
  clear hRld0
  dsimp only [ln_decode_promoted_sub]
  sym =>
    fsteps_nogrp
    ftactic =>
      clear hmLoad Rld0 hValid hwf hden hget htopNe hbound htopBound hidxEq hlen
        hval hspLimb hwf1 hwf2 hidxBv hev hidxDef
      generalize RPool = Rop at hmSplit hDone
      clear RPool
      rw [show st.limbsPtr + (a >>> OfNat.ofNat 1 - 1) * 8 + 1 * 8 = limbsBase from hlimbsPtr]
      clear hlimbsPtr hlbDef
      refine wp_while_record (ts := [i64]) (α := Nat)
        (fun i => (BitVec.ofNat 64 i, ())) (fun i => nw - i) (fun i => i ≤ nw)
        (fun i => array64 limbsBase slice ⋆ bytes dst (dec.take (8 * i)) ⋆
          region (dst + BitVec.ofNat 64 (8 * i)) (dstCap.toNat - 8 * i)) Rop
        (fun L1 hL1 => by
          dsimp only [wp, vals, Arg.val]
          refine hL1 0 m (Nat.zero_le _) ?_
          rw [Nat.mul_zero, List.take_zero, bytes_nil, sep_emp, Nat.sub_zero,
            show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
          simpa only [sep_assoc] using hmSplit)
        (fun L1 i ml hiLe hml ih => by
          dsimp only [Blocks.get] at hml ⊢
          have hiToNat : (BitVec.ofNat 64 i).toNat = i := by
            rw [BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by unfold lnSizedBytesMaxLen at hMaxLen; omega)]
          by_cases hilt : i < nw
          · have hult : (BitVec.ofNat 64 i).ult (BitVec.ofNat 64 L >>> (3 : Nat)) = true := by
              rw [hnwBv, BitVec.ult, hiToNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by unfold lnSizedBytesMaxLen at hMaxLen; omega)]
              exact decide_eq_true hilt
            have hoffBv : BitVec.ofNat 64 i <<< (3 : Nat) = BitVec.ofNat 64 (8 * i) := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_shiftLeft, hiToNat, BitVec.toNat_ofNat,
                Nat.shiftLeft_eq, show 2 ^ 3 = 8 by decide, Nat.mul_comm,
                Nat.mod_eq_of_lt (by unfold lnSizedBytesMaxLen at hMaxLen; omega)]
            rw [region_pop_chunk dst (k := 8 * i) (step := 8) (total := dstCap.toNat)
              (by omega) hcapFit] at hml
            have hmlR : (region (dst + BitVec.ofNat 64 (8 * i)) 8 ⋆
                (array64 limbsBase slice ⋆ bytes dst (dec.take (8 * i)) ⋆
                 region (dst + BitVec.ofNat 64 (8 * i + 8)) (dstCap.toNat - (8 * i + 8)) ⋆
                 Rop)) ml := by
              simpa only [sep_assoc] using sb_pull3_of3_iff.mp (by simpa only [sep_assoc] using hml)
            obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, hml8⟩ := region_to_8cells hmlR
            clear hml hmlR
            have hml8Box : (array64 limbsBase slice ⋆
                (cell (t := i8) (dst + BitVec.ofNat 64 (8 * i)) v0.toBitVec ⋆
                 cell (t := i8) (dst + BitVec.ofNat 64 (8 * i) + 1#64) v1.toBitVec ⋆
                 cell (t := i8) (dst + BitVec.ofNat 64 (8 * i) + 2#64) v2.toBitVec ⋆
                 cell (t := i8) (dst + BitVec.ofNat 64 (8 * i) + 3#64) v3.toBitVec ⋆
                 cell (t := i8) (dst + BitVec.ofNat 64 (8 * i) + 4#64) v4.toBitVec ⋆
                 cell (t := i8) (dst + BitVec.ofNat 64 (8 * i) + 5#64) v5.toBitVec ⋆
                 cell (t := i8) (dst + BitVec.ofNat 64 (8 * i) + 6#64) v6.toBitVec ⋆
                 cell (t := i8) (dst + BitVec.ofNat 64 (8 * i) + 7#64) v7.toBitVec) ⋆
                (bytes dst (dec.take (8 * i)) ⋆
                 region (dst + BitVec.ofNat 64 (8 * i + 8)) (dstCap.toNat - (8 * i + 8)) ⋆
                 Rop)) ml :=
              sb_dec_loop1_iff.mp (by simpa only [sep_assoc] using hml8)
            clear hml8
            generalize hRL1 : (bytes dst (dec.take (8 * i)) ⋆
              region (dst + BitVec.ofNat 64 (8 * i + 8)) (dstCap.toNat - (8 * i + 8)) ⋆
              Rop) = RL1 at hml8Box
            have hiLtSlice : i < slice.length := by omega
            have hi1Eq : (BitVec.ofNat 64 i).toNat + (1 : BitVec 64).toNat = i + 1 := by
              rw [hiToNat]; rfl
            sym =>
              fsteps_nogrp
              · tactic => rw [hi1Eq]; omega
              · tactic => rw [hi1Eq]; omega
              · tactic =>
                  rename_i m1 hm1
                  clear hml8Box
                  rw [← hRL1] at hm1
                  rw [hi1Eq, show 8 * (i + 1) = 8 * i + 8 by omega,
                    hdecDef, show 8 * i + 8 = 8 * (i + 1) by omega,
                    decode_word_8_bytes_eq hvalSlice hiLtSlice (by omega) (by omega),
                    ← hdecDef, show 8 * (i + 1) = 8 * i + 8 by omega]
                  exact sb_dec_repack8 hm1
          · have hieq : i = nw := by omega
            rw [hieq] at hml ⊢
            have hult : (BitVec.ofNat 64 nw).ult (BitVec.ofNat 64 L >>> (3 : Nat)) = false := by
              rw [hnwBv, BitVec.ult]; simp
            sym =>
              fstep; fstep; fstep; fstep
              · fstep
                ftactic =>
                  have hrem0 : rem = 0 := by
                    have h0 : BitVec.ofNat 64 L &&& 7#64 = 0#64 := by assumption
                    rw [hremBv] at h0
                    have h1 := congrArg BitVec.toNat h0
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
                    exact h1
                  have h8nw : 8 * nw = L := by omega
                  rw [h8nw, List.take_of_length_le (by omega)] at hml
                  exact hDone ml (by simpa only [sep_assoc] using hml)
              · ftactic =>
                  exact ln_decode_rem_wp hcapFit hMaxLen hleCap hLDef hnwDef hremDef
                    hdecDef hdecL hsliceL hvalSlice hnwBv hremBv
                    (by simpa only [sep_assoc] using hml) hDone)

theorem ln_decode_sized_bytes_wp (Γ : Env)
    (hLen : Γ.Has "ln_sized_bytes_len" lnSizedBytesLenSpec) :
    ∀ xs m Q X, lnDecodeSizedBytesSpec xs m Q X →
      Func.wp Γ ln_decode_sized_bytes.body xs m Q X := by
  rintro ⟨pool, a, dst, dstCap, ⟨⟩⟩ m Q X ⟨st, n, R, hwf, hden, hm, hValid, hInvalid⟩
  dsimp only [Func.wp, ln_decode_sized_bytes, ln_decode_sized_bytes_body]
  refine wp_call_spec hLen ?_; dsimp only [vals, Arg.val]
  refine ⟨st, n, region dst dstCap.toNat ⋆ R, hwf, hden, by simpa only [sep_assoc] using hm, ?_, ?_⟩
  · intro ⟨hEnc, hMaxLen⟩
    obtain ⟨L, hLDef⟩ : ∃ k, k = byteLen n := ⟨_, rfl⟩
    rw [← hLDef] at hMaxLen ⊢
    have hLToNat : (BitVec.ofNat 64 L).toNat = L := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lnSizedBytesMaxLen at hMaxLen; omega)]
    have hLNeInv : BitVec.ofNat 64 L ≠ lnSizedBytesInvalid := fun heq => by
      have h1 := congrArg BitVec.toNat heq
      rw [hLToNat, show lnSizedBytesInvalid.toNat = 2 ^ 64 - 1 from rfl] at h1
      unfold lnSizedBytesMaxLen at hMaxLen; omega
    sym =>
      fsteps_nogrp
      · ftactic =>
          exact absurd (by assumption : BitVec.ofNat 64 L = 0xFFFFFFFFFFFFFFFF#64) hLNeInv
      · ftactic =>
          have hgt : dstCap.toNat < L := by
            have : dstCap.toNat < (BitVec.ofNat 64 L).toNat := by c0_grind
            rwa [hLToNat] at this
          exact hInvalid (fun ⟨_, _, hle⟩ => by omega)
      · ftactic =>
          have hleCap : L ≤ dstCap.toNat := by
            have : ¬ dstCap.toNat < (BitVec.ofNat 64 L).toNat := by c0_grind
            omega
          have hL0 : L = 0 := by
            have h0 : BitVec.ofNat 64 L = 0#64 := by assumption
            have h1 := congrArg BitVec.toNat h0
            rwa [hLToNat] at h1
          have hdecNil : decodeBytes n = [] := List.eq_nil_of_length_eq_zero (by
            rw [decodeBytes_length, ← hLDef]; exact hL0)
          have hOk : IsEncodedBytes n ∧ byteLen n ≤ lnSizedBytesMaxLen ∧
              byteLen n ≤ dstCap.toNat := ⟨hEnc, hLDef ▸ hMaxLen, hLDef ▸ hleCap⟩
          have hm' : (BiPool.At pool st ⋆ bytes dst (decodeBytes n) ⋆
              region (dst + BitVec.ofNat 64 (byteLen n)) (dstCap.toNat - byteLen n) ⋆ R) m := by
            rw [hdecNil, ← hLDef, hL0, bytes_nil, sep_emp, Nat.sub_zero,
              show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
            exact hm
          simpa [← hLDef, hL0] using hValid hOk m hm'
      · ftactic =>
          have hleCap : L ≤ dstCap.toNat := by
            have : ¬ dstCap.toNat < (BitVec.ofNat 64 L).toNat := by c0_grind
            omega
          have hOk : IsEncodedBytes n ∧ byteLen n ≤ lnSizedBytesMaxLen ∧
              byteLen n ≤ dstCap.toNat := ⟨hEnc, hLDef ▸ hMaxLen, hLDef ▸ hleCap⟩
          have hodd : (a &&& 1#64) ≠ 0#64 := by c0_grind
          exact ln_decode_inline_wp (Q := Q) Γ hden hm
            (fun m' hm' => by rw [hLDef]; exact hValid hOk m' (by rwa [← hLDef]))
            hEnc hLDef hleCap hLToNat hodd
      · ftactic =>
          have hleCap : L ≤ dstCap.toNat := by
            have : ¬ dstCap.toNat < (BitVec.ofNat 64 L).toNat := by c0_grind
            omega
          have hOk : IsEncodedBytes n ∧ byteLen n ≤ lnSizedBytesMaxLen ∧
              byteLen n ≤ dstCap.toNat := ⟨hEnc, hLDef ▸ hMaxLen, hLDef ▸ hleCap⟩
          have hev : (a &&& 1#64) = 0#64 := by c0_grind
          exact ln_decode_promoted_wp (Q := Q) Γ hwf hden hm
            (fun m' hm' => by rw [hLDef]; exact hValid hOk m' (by rwa [← hLDef]))
            hEnc hLDef hMaxLen hleCap hLToNat hev
  · intro hNot
    sym =>
      fsteps
      ftactic =>
        exact hInvalid (fun ⟨h1, h2, _⟩ => hNot ⟨h1, h2⟩)

/-! ## 5. `LeanQbe.T.Native.SizedBytes` & `ByteArray` Round-Trip Bridges (`≤ 128 MiB`) -/

/-- Direct `SizedBytes.ofList` bridge for `ln_encode_sized_bytes`. -/
theorem ln_encode_sized_bytes_ofList_wp (Γ : Env)
    (hPack : Γ.Has "bi_pack_limbs" biPackLimbsSpec)
    {pool src : BitVec 64} {st : PoolState} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf) (hlenMax : bs.length ≤ lnSizedBytesMaxLen)
    (hfree : bs.length / 8 + 2 ≤ st.freeLimbs) (hscr : bs.length / 8 + 1 ≤ st.scratch.length)
    (hm : (BiPool.At pool st ⋆ bytes src bs ⋆ R) m)
    (hQ : ∀ res st' m',
      st'.Wf → st.Extends st' → st'.len ≤ st.len + bs.length / 8 + 2 →
      res ≠ 0#64 → (SizedBytes.ofList bs).Valid →
      LeanNat.Denotes st' res (SizedBytes.ofList bs).n →
      (BiPool.At pool st' ⋆ bytes src bs ⋆ R) m' → Q (res, ()) m') :
    Func.wp Γ ln_encode_sized_bytes.body
      (pool, src, BitVec.ofNat 64 bs.length, ()) m Q X := by
  have hlenEq : bs.length = (BitVec.ofNat 64 bs.length).toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lnSizedBytesMaxLen at hlenMax; omega)]
  refine ln_encode_sized_bytes_wp Γ hPack _ m Q X
    ⟨st, bs, R, hwf, hlenEq, hlenMax, hfree, hscr, hm, ?_⟩
  intro res st' m' hwf' hExt hlen' hne' hden' hm'
  exact hQ res st' m' hwf' hExt hlen' hne' (SizedBytes.ofList_valid bs) hden' hm'

/-- Direct `SizedBytes.toList` bridge for `ln_decode_sized_bytes` on any valid `SizedBytes`
(`≤ 128 MiB`). -/
theorem ln_decode_sized_bytes_toList_wp (Γ : Env)
    (hLen : Γ.Has "ln_sized_bytes_len" lnSizedBytesLenSpec)
    {pool a dst dstCap : BitVec 64} {st : PoolState} {sb : SizedBytes}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf) (hvalid : sb.Valid)
    (hlenMax : sb.len ≤ lnSizedBytesMaxLen) (hlenCap : sb.len ≤ dstCap.toNat)
    (hden : LeanNat.Denotes st a sb.n)
    (hm : (BiPool.At pool st ⋆ region dst dstCap.toNat ⋆ R) m)
    (hQ : ∀ m',
      (BiPool.At pool st ⋆ bytes dst sb.toList ⋆
       region (dst + BitVec.ofNat 64 sb.len) (dstCap.toNat - sb.len) ⋆ R) m' →
      Q (BitVec.ofNat 64 sb.len, ()) m') :
    Func.wp Γ ln_decode_sized_bytes.body (pool, a, dst, dstCap, ()) m Q X := by
  have hEnc : IsEncodedBytes sb.n := isEncodedBytes_of_shiftRight_eq_one hvalid
  have hLenEq : byteLen sb.n = sb.len := byteLen_of_shiftRight_eq_one hvalid
  have hListEq : decodeBytes sb.n = sb.toList := (SizedBytes.toList_eq_decodeBytes hvalid).symm
  refine ln_decode_sized_bytes_wp Γ hLen _ m Q X ⟨st, sb.n, R, hwf, hden, hm, ?_, ?_⟩
  · intro _ m' hm'
    rw [hLenEq, hListEq] at hm'
    rw [hLenEq]
    exact hQ m' hm'
  · intro hNot
    exact absurd ⟨hEnc, hLenEq ▸ hlenMax, hLenEq ▸ hlenCap⟩ hNot

/-- Verified end-to-end `List UInt8` round-trip: `ln_encode_sized_bytes` followed by
`ln_decode_sized_bytes` preserves `bs` byte-for-byte for every `bs.length ≤ 128 MiB`. -/
theorem ln_sized_bytes_roundtrip_wp (Γ : Env)
    (hPack : Γ.Has "bi_pack_limbs" biPackLimbsSpec)
    (hLen : Γ.Has "ln_sized_bytes_len" lnSizedBytesLenSpec)
    {pool src dst dstCap : BitVec 64} {st : PoolState} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf) (hlenMax : bs.length ≤ lnSizedBytesMaxLen) (hlenCap : bs.length ≤ dstCap.toNat)
    (hfree : bs.length / 8 + 2 ≤ st.freeLimbs) (hscr : bs.length / 8 + 1 ≤ st.scratch.length)
    (hm : (BiPool.At pool st ⋆ bytes src bs ⋆ region dst dstCap.toNat ⋆ R) m)
    (hQ : ∀ st' m',
      st'.Wf → st.Extends st' → st'.len ≤ st.len + bs.length / 8 + 2 →
      (BiPool.At pool st' ⋆ bytes src bs ⋆ bytes dst bs ⋆
       region (dst + BitVec.ofNat 64 bs.length) (dstCap.toNat - bs.length) ⋆ R) m' →
      Q (BitVec.ofNat 64 bs.length, ()) m') :
    Func.wp Γ ln_encode_sized_bytes.body (pool, src, BitVec.ofNat 64 bs.length, ()) m
      (fun r m1 => Func.wp Γ ln_decode_sized_bytes.body (pool, r.1, dst, dstCap, ()) m1 Q X) X := by
  refine ln_encode_sized_bytes_ofList_wp Γ hPack hwf hlenMax hfree hscr
    (R := region dst dstCap.toNat ⋆ R) (by simpa only [sep_assoc] using hm) ?_
  intro res st' m1 hwf' hExt hlen' _ hvalid hden hm1
  refine ln_decode_sized_bytes_toList_wp Γ hLen hwf' hvalid
    (by simpa [SizedBytes.ofList] using hlenMax)
    (by simpa [SizedBytes.ofList] using hlenCap) hden
    (R := bytes src bs ⋆ R)
    (by
      have h0 : (BiPool.At pool st' ⋆
          (bytes src bs ⋆ (region dst dstCap.toNat ⋆ R))) m1 := by
        simpa only [sep_assoc] using hm1
      rw [sep_swap12_sb (bytes src bs) (region dst dstCap.toNat)] at h0
      simpa only [sep_assoc] using h0) ?_
  intro m2 hm2
  rw [SizedBytes.toList_ofList] at hm2
  dsimp only [SizedBytes.ofList] at hm2
  refine hQ st' m2 hwf' hExt hlen' ?_
  have h0 : (BiPool.At pool st' ⋆
      (bytes dst bs ⋆ (region (dst + BitVec.ofNat 64 bs.length) (dstCap.toNat - bs.length) ⋆
       (bytes src bs ⋆ R)))) m2 := by simpa only [sep_assoc] using hm2
  rw [sep_swap12_sb (region _ _) (bytes src bs),
    sep_swap12_sb (bytes dst bs) (bytes src bs)] at h0
  simpa only [sep_assoc] using h0

/-- Verified `ByteArray` round-trip bridge (`SizedBytes.ofByteArray` / `SizedBytes.toByteArray`)
for any `ba : ByteArray` with `ba.size ≤ 128 MiB`. -/
theorem ln_sized_bytes_roundtrip_byteArray_wp (Γ : Env)
    (hPack : Γ.Has "bi_pack_limbs" biPackLimbsSpec)
    (hLen : Γ.Has "ln_sized_bytes_len" lnSizedBytesLenSpec)
    {pool src dst dstCap : BitVec 64} {st : PoolState} {ba : ByteArray}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf) (hlenMax : ba.size ≤ lnSizedBytesMaxLen) (hlenCap : ba.size ≤ dstCap.toNat)
    (hfree : ba.size / 8 + 2 ≤ st.freeLimbs) (hscr : ba.size / 8 + 1 ≤ st.scratch.length)
    (hm : (BiPool.At pool st ⋆ bytes src ba.data.toList ⋆ region dst dstCap.toNat ⋆ R) m)
    (hQ : ∀ st' m',
      st'.Wf → st.Extends st' → st'.len ≤ st.len + ba.size / 8 + 2 →
      (BiPool.At pool st' ⋆ bytes src ba.data.toList ⋆
       bytes dst (SizedBytes.ofByteArray ba).toByteArray.data.toList ⋆
       region (dst + BitVec.ofNat 64 ba.size) (dstCap.toNat - ba.size) ⋆ R) m' →
      Q (BitVec.ofNat 64 ba.size, ()) m') :
    Func.wp Γ ln_encode_sized_bytes.body (pool, src, BitVec.ofNat 64 ba.size, ()) m
      (fun r m1 => Func.wp Γ ln_decode_sized_bytes.body (pool, r.1, dst, dstCap, ()) m1 Q X) X := by
  have hsz : ba.data.toList.length = ba.size := rfl
  refine ln_sized_bytes_roundtrip_wp Γ hPack hLen hwf (hsz ▸ hlenMax) (hsz ▸ hlenCap)
    (hsz ▸ hfree) (hsz ▸ hscr) hm ?_
  intro st' m' hwf' hExt hlen' hm'
  have hba : (SizedBytes.ofByteArray ba).toByteArray.data.toList = ba.data.toList := by
    rw [SizedBytes.toByteArray_ofByteArray]
  exact hQ st' m' hwf' hExt hlen' (by rw [hba]; exact hm')

end

end LeanQbe.T.Std.BigNum.LeanNat.Proofs
