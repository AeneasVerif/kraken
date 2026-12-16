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
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.LimbGrind
import LeanQbe.T.Std.BigNum.LeanNat.Proofs.ArithProofs
meta import LeanQbe.T.Logic.FrameCalc
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr

/-!
# WP Soundness Proofs for `LeanNat` `SizedBytes` Codecs (`LeanNat/Proofs/SizedBytesProofs.lean`)

Pure little-endian byte ↔ limb bijection lemmas, `Γ`-parametric FrameCalc WP soundness
(`framecalc.check true`, `<= std3`) for `ln_encode_sized_bytes`, `ln_sized_bytes_len`, and
`ln_decode_sized_bytes`, plus `LeanQbe.T.Native.SizedBytes` round-trip & `ByteArray` bridge
corollaries (`≤ 128 MiB`).
-/

set_option autoImplicit false
set_option framecalc.canonAddr true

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
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind LeanQbe.T.LimbGrind

/-! ## 1. Pure Byte ↔ Limb & `NatBytes` Lemmas -/

private theorem n_lt_of_add8 {a r b : Nat} (hr : r < 8) (h : a + 8 ≤ b) : a + r < b :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr a) h

private theorem n_sub_succ_lt {a b : Nat} (h : b < a) : a - (b + 1) < a - b :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self b)

private theorem n_mul8_add_lt {n nw rem j : Nat} (hnw : nw = n / 8) (hrem : rem = n % 8)
    (hj : j < rem) : 8 * nw + j < n := by
  have h1 : 8 * nw + rem = n := by rw [hnw, hrem]; exact Nat.div_add_mod n 8
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) (h1 ▸ Nat.le_refl _)

private theorem n_mul8_add8_le {n nw i : Nat} (hnw : nw = n / 8) (hi : i < nw) :
    8 * i + 8 ≤ n := by
  rw [← Nat.mul_succ]
  exact Nat.le_trans (Nat.mul_le_mul_left 8 (hnw ▸ hi)) (Nat.mul_div_le n 8)

private theorem n_mul8_lt64_of_max {i n : Nat} (hi : i ≤ n / 8) (hn : n ≤ lnSizedBytesMaxLen) :
    8 * i < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_left 8 hi)
    (Nat.le_trans (Nat.mul_div_le n 8) hn)) (by decide)

private theorem n_lt64_of_max {n : Nat} (hn : n ≤ lnSizedBytesMaxLen) : n < 2 ^ 64 :=
  Nat.lt_of_le_of_lt hn (by decide)

private theorem n_mod64_mul8_lt8 {j : Nat} (hj : j < 8) : 8 * j % 64 = 8 * j :=
  Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_left hj (by decide))

private theorem n_div_add_rem {n nw rem : Nat} (hnw : nw = n / 8) (hrem : rem = n % 8) :
    8 * nw + rem = n := by
  rw [hnw, hrem]; exact Nat.div_add_mod n 8

private theorem n_sub_mul8_eq_rem {n nw rem : Nat} (hnw : nw = n / 8) (hrem : rem = n % 8) :
    n - 8 * nw = rem := by
  have h := n_div_add_rem hnw hrem
  rw [← h, Nat.add_sub_cancel_left]

private theorem n_mul8_lt_of_lt8 {j : Nat} (hj : j < 8) : 8 * j < 2 ^ 64 :=
  Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hj (by decide)) (by decide)

private theorem lnDenotes_inline_shr1 {st : PoolState} {h : BitVec 64} {n : Nat}
    (hd : LeanNat.Denotes st h n) (hodd : (h &&& 1#64) ≠ 0#64) :
    n < 2 ^ 62 ∧ h >>> (1 : Nat) = BitVec.ofNat 64 n ∧ (h >>> (1 : Nat)).toNat = n := by
  have hi : isInlineInt (n : Int) := (BigInt.Denotes.inline_iff hd).mp hodd
  have hn : n < 2 ^ 62 := Int.ofNat_lt.mp hi.2
  rcases hd with ⟨_, rfl⟩ | ⟨hni, _⟩
  · have htn := encodeInline_toNat hi
    simp only [Int.natCast_nonneg n, ↓reduceIte, Int.natAbs_natCast] at htn
    have hshNat : (encodeInline (n : Int) >>> (1 : Nat)).toNat = n := by
      rw [BitVec.toNat_ushiftRight, htn, Nat.shiftRight_eq_div_pow, Nat.pow_one,
        Nat.add_comm (2 * n) 1, Nat.add_mul_div_left 1 n (by decide),
        show 1 / 2 = 0 by decide, Nat.zero_add]
    have hshBv : encodeInline (n : Int) >>> (1 : Nat) = BitVec.ofNat 64 n :=
      BitVec.eq_of_toNat_eq (by
        rw [hshNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hn (by decide))])
    exact ⟨hn, hshBv, hshNat⟩
  · exact absurd hi hni

private theorem lnDenotes_eq_one_iff {st : PoolState} {h : BitVec 64} {n : Nat}
    (hd : LeanNat.Denotes st h n) : h = 1#64 ↔ n = 0 := by
  rw [BigInt.Denotes.eq_one_iff hd]
  exact ⟨fun h => Int.ofNat.inj h, fun h => congrArg Nat.cast h⟩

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
  have hge62 : 2 ^ 62 ≤ n := Nat.not_lt.mp fun hlt =>
    hni ⟨Int.le_trans (by decide) (Int.natCast_nonneg n), Int.ofNat_lt.mpr hlt⟩
  rcases hd with ⟨hi, _⟩ | ⟨_, _, _, hlen, hn1, hnm, hbv, hhdr, hval, htop⟩
  · exact absurd hi hni
  · let idx := (h >>> (1 : Nat)).toNat - 1
    let nl := lnLimbs n
    have hnlEq : nl = biLimbs (n : Int) := lnLimbs_eq_biLimbs n
    have hnotNeg : ¬ ((n : Int) < 0) := Int.not_lt.mpr (Int.natCast_nonneg n)
    simp only [hnotNeg, ↓reduceIte, Nat.add_zero, ← hnlEq] at hhdr hlen hn1 hnm hval htop
    have hidxEq : idx = h.toNat / 2 - 1 := by
      simp only [idx, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
    have hidxLen : idx + 1 + nl ≤ st.limbs.length := Nat.le_trans hlen hwf1
    have hidxLimbs : idx + 1 ≤ st.limbs.length := Nat.le_trans (Nat.le_add_right _ _) hidxLen
    have ⟨hidxBv, _⟩ := bv64_idx_of_handle (idx := idx)
      (Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.lt_succ_self idx) hidxLimbs) hwf2) hbv
    have hbound : idx < st.limbs.length := hidxLimbs
    have htopBound : idx + nl < st.limbs.length := by
      rwa [Nat.add_right_comm idx 1 nl] at hidxLen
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
  rw [show 64 = 8 * 8 from rfl, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left _ (by decide)]

private theorem lnLimbs_of_isEncodedBytes {n : Nat} (h : IsEncodedBytes n) :
    lnLimbs n = byteLen n / 8 + 1 := by
  rcases h with ⟨hpos, _⟩
  unfold lnLimbs limbLenNat byteLen
  have hne : n ≠ 0 := Nat.ne_of_gt hpos
  simp only [hne, ↓reduceIte]
  rw [Nat.div_div_eq_div_mul]

private theorem bv64_or_shl_u8_toNat {acc : BitVec 64} {b : UInt8} {sh : Nat}
    (hsh : sh + 8 ≤ 64) (hacc : acc.toNat < 2 ^ sh) :
    (acc ||| ((b.toBitVec.setWidth 64) <<< sh)).toNat = acc.toNat + 2 ^ sh * b.toNat := by
  have hb : b.toNat < 256 := b.toFin.isLt
  have hbw : (b.toBitVec.setWidth 64).toNat = b.toNat := by
    rw [BitVec.toNat_setWidth, UInt8.toNat_toBitVec,
      Nat.mod_eq_of_lt (Nat.lt_trans hb (by decide))]
  have hpow : 2 ^ sh * 256 ≤ 2 ^ 64 := by
    rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) hsh
  have hshl : ((b.toBitVec.setWidth 64) <<< sh).toNat = b.toNat <<< sh := by
    rw [BitVec.toNat_shiftLeft, hbw, Nat.shiftLeft_eq]
    have hlt : b.toNat * 2 ^ sh < 2 ^ 64 :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos sh))
        (Nat.mul_comm (2 ^ sh) 256 ▸ hpow)
    rw [Nat.mod_eq_of_lt hlt, ← Nat.shiftLeft_eq]
  rw [BitVec.toNat_or, hshl, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hacc,
    Nat.shiftLeft_eq, Nat.mul_comm, Nat.add_comm]

private theorem bv64_or_shl8_toNat {acc : BitVec 64} {b : UInt8} {k : Nat}
    (hk : k < 8) (hacc : acc.toNat < 2 ^ (8 * k)) :
    (acc ||| ((b.toBitVec.setWidth 64) <<< (8 * k))).toNat =
      acc.toNat + 2 ^ (8 * k) * b.toNat :=
  bv64_or_shl_u8_toNat (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 8 hk) hacc

private theorem bv64_or_sentinel_toNat {acc : BitVec 64} {rem : Nat}
    (hrem : rem < 8) (hacc : acc.toNat < 2 ^ (8 * rem)) :
    (acc ||| (1#64 <<< (8 * rem))).toNat = acc.toNat + 2 ^ (8 * rem) := by
  have h1 := bv64_or_shl8_toNat (acc := acc) (b := (1 : UInt8)) hrem hacc
  rw [show ((1 : UInt8).toBitVec.setWidth 64) = 1#64 by decide] at h1
  simpa using h1

private theorem u8_or_shl_lt {acc : BitVec 64} {b : UInt8} {sh : Nat}
    (hsh : sh + 8 ≤ 64) (hacc : acc.toNat < 2 ^ sh) :
    (acc ||| ((b.toBitVec.setWidth 64) <<< sh)).toNat < 2 ^ (sh + 8) := by
  rw [bv64_or_shl_u8_toNat hsh hacc, Nat.pow_add]
  have hmul : 2 ^ sh * (b.toNat + 1) ≤ 2 ^ sh * 2 ^ 8 :=
    Nat.mul_le_mul_left (2 ^ sh) b.toNat_lt
  rw [Nat.mul_add, Nat.mul_one, Nat.add_comm] at hmul
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right hacc _) hmul

private theorem pack8_toNat (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    let u0 := b0.toBitVec.setWidth 64; let u1 := b1.toBitVec.setWidth 64
    let u2 := b2.toBitVec.setWidth 64; let u3 := b3.toBitVec.setWidth 64
    let u4 := b4.toBitVec.setWidth 64; let u5 := b5.toBitVec.setWidth 64
    let u6 := b6.toBitVec.setWidth 64; let u7 := b7.toBitVec.setWidth 64
    (u0 ||| (u1 <<< (8 : Nat)) ||| (u2 <<< (16 : Nat)) ||| (u3 <<< (24 : Nat)) |||
     (u4 <<< (32 : Nat)) ||| (u5 <<< (40 : Nat)) ||| (u6 <<< (48 : Nat)) |||
     (u7 <<< (56 : Nat))).toNat =
      littleEndian [b0, b1, b2, b3, b4, b5, b6, b7] := by
  dsimp only
  have h0 : (b0.toBitVec.setWidth 64).toNat = b0.toNat := by
    rw [BitVec.toNat_setWidth, UInt8.toNat_toBitVec]
    exact Nat.mod_eq_of_lt (Nat.lt_trans b0.toFin.isLt (by decide))
  have l1 : (b0.toBitVec.setWidth 64 : BitVec 64).toNat < 2 ^ 8 := h0 ▸ b0.toNat_lt
  have l2 := u8_or_shl_lt (b := b1) (by decide) l1
  have l3 := u8_or_shl_lt (b := b2) (by decide) l2
  have l4 := u8_or_shl_lt (b := b3) (by decide) l3
  have l5 := u8_or_shl_lt (b := b4) (by decide) l4
  have l6 := u8_or_shl_lt (b := b5) (by decide) l5
  have l7 := u8_or_shl_lt (b := b6) (by decide) l6
  rw [bv64_or_shl_u8_toNat (by decide) l7, bv64_or_shl_u8_toNat (by decide) l6,
    bv64_or_shl_u8_toNat (by decide) l5, bv64_or_shl_u8_toNat (by decide) l4,
    bv64_or_shl_u8_toNat (by decide) l3, bv64_or_shl_u8_toNat (by decide) l2,
    bv64_or_shl_u8_toNat (by decide) l1, h0]
  simp only [littleEndian, Nat.mul_zero, Nat.add_zero, Nat.mul_add, ← Nat.mul_assoc,
    Nat.add_assoc]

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
  sep_perm

private theorem bv64_shl3_nat {k : Nat} (hk : 8 * k < 2 ^ 64) :
    BitVec.ofNat 64 k <<< (3 : Nat) = BitVec.ofNat 64 (8 * k) := by
  wnf_omega

private theorem bv64_div_mod8 {x : BitVec 64} {n : Nat} (hx : x.toNat = n) :
    x >>> (3 : Nat) = BitVec.ofNat 64 (n / 8) ∧
    (x &&& 7#64) = BitVec.ofNat 64 (n % 8) ∧
    (x >>> (3 : Nat)) <<< (3 : Nat) = BitVec.ofNat 64 (8 * (n / 8)) := by
  subst hx; wnf_bv

private theorem region1_to_cell_i8 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 1 ⋆ R) m) :
    ∃ v0 : BitVec 8, (cell (t := i8) p v0 ⋆ R) m := by
  obtain ⟨bs, hlen, hm1⟩ := region_to_byteArr_frame (by decide : 1 ≤ 2 ^ 64) hm
  rcases bs with _ | ⟨b0, _ | _⟩ <;> simp at hlen
  rw [byteArr_cons, byteArr_nil, sep_emp] at hm1
  exact ⟨b0.toBitVec, hm1⟩

private theorem bytes_take_split (a : BitVec 64) (bs : List UInt8) {k n : Nat}
    (hkn : k + n ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64) :
    bytes a bs =
      (bytes a (bs.take k) ⋆
       bytes (a + BitVec.ofNat 64 k) ((bs.drop k).take n) ⋆
       bytes (a + BitVec.ofNat 64 (k + n)) (bs.drop (k + n))) := by
  have hdrop : (bs.drop k).drop n = bs.drop (k + n) := by rw [List.drop_drop, Nat.add_comm]
  have h1 : bs = bs.take k ++ ((bs.drop k).take n ++ bs.drop (k + n)) := by
    rw [← hdrop, List.take_append_drop, List.take_append_drop]
  have hlen1 : (bs.take k).length = k :=
    List.length_take_of_le (Nat.le_trans (Nat.le_add_right k n) hkn)
  have hlen2 : ((bs.drop k).take n).length = n := by
    rw [List.length_take, List.length_drop, Nat.min_eq_left (Nat.le_sub_of_add_le' hkn)]
  have hlen23 : (((bs.drop k).take n) ++ bs.drop (k + n)).length = bs.length - k := by
    rw [List.length_append, hlen2, List.length_drop, ← Nat.sub_sub, Nat.add_sub_of_le
      (Nat.le_sub_of_add_le' hkn)]
  have hlenAll : (bs.take k ++ (((bs.drop k).take n) ++ bs.drop (k + n))).length ≤ 2 ^ 64 := by
    rw [List.length_append, hlen1, hlen23,
      Nat.add_sub_of_le (Nat.le_trans (Nat.le_add_right k n) hkn)]
    exact hfit
  have hlenTail : (((bs.drop k).take n) ++ bs.drop (k + n)).length ≤ 2 ^ 64 := by
    rw [hlen23]; exact Nat.le_trans (Nat.sub_le _ _) hfit
  conv => lhs; rw [h1]
  rw [bytes_append_split a _ _ k hlen1 hlenAll,
    bytes_append_split (a + BitVec.ofNat 64 k) _ _ n hlen2 hlenTail,
    BitVec.add_assoc, ← BitVec.ofNat_add, sep_assoc]

private theorem region_pop_chunk (a : BitVec 64) {k step total : Nat}
    (hk : k + step ≤ total) (htot : total ≤ 2 ^ 64) :
    region (a + BitVec.ofNat 64 k) (total - k) =
      (region (a + BitVec.ofNat 64 k) step ⋆
       region (a + BitVec.ofNat 64 (k + step)) (total - (k + step))) := by
  have hadd : a + BitVec.ofNat 64 k + BitVec.ofNat 64 step = a + BitVec.ofNat 64 (k + step) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hsub : step + (total - (k + step)) = total - k := by
    rw [← Nat.sub_sub, Nat.add_sub_of_le (Nat.le_sub_of_add_le' hk)]
  rw [← hadd]
  exact (region_merge_eq hsub (Nat.le_trans (Nat.sub_le total k) htot)).symm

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
  exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, fperm% hm1⟩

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
  have hexp : 8 * (8 * q + r) = 64 * q + 8 * r := by rw [Nat.mul_add, ← Nat.mul_assoc]
  have h8r : 8 * r ≤ 64 := Nat.le_of_lt (Nat.mul_lt_mul_of_pos_left hr (by decide))
  have h64 : 2 ^ 64 = 2 ^ (8 * r) * 2 ^ (64 - 8 * r) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le h8r]
  have hdiv2 : n / 2 ^ (8 * (8 * q + r)) =
      limbs[q].toNat / 2 ^ (8 * r) + 2 ^ (64 - 8 * r) * limbsVal (limbs.drop (q + 1)) := by
    rw [hexp, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdiv1, h64, Nat.mul_assoc,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]
  have hdvd256 : 256 ∣ 2 ^ (64 - 8 * r) := by
    have h8le : 8 ≤ 64 - 8 * r :=
      Nat.le_sub_of_add_le (by rw [Nat.add_comm, ← Nat.mul_succ]; exact Nat.mul_le_mul_left 8 hr)
    exact Nat.pow_dvd_pow 2 h8le
  rcases hdvd256 with ⟨c, hc⟩
  rw [hdiv2, hc, Nat.mul_assoc, Nat.add_mul_mod_self_left]

private theorem list_take_succ_chunk {α : Type} (xs : List α) {k step : Nat} :
    xs.take (k + step) = xs.take k ++ (xs.drop k).take step := by
  rw [← List.take_append_drop k (xs.take (k + step)), List.take_take,
    Nat.min_eq_left (Nat.le_add_right k step), List.drop_take, Nat.add_sub_cancel_left]

private theorem decode_word_byte {n i r : Nat} {sl : List (BitVec 64)}
    (hval : limbsVal sl = n) (hi : i < sl.length) (hr : r < 8) (hk : 8 * i + r < byteLen n) :
    ((sl[i] >>> (8 * r)) &&& 255#64).setWidth 8 =
      ((decodeBytes n)[8 * i + r]'(by rw [decodeBytes_length]; exact hk)).toBitVec := by
  rw [decode_byte_from_word _ hr, limb_byte_eq_decodeBytes hval hi hr hk]

private theorem decode_word_8_bytes_eq {dst : BitVec 64} {n i : Nat} {sl : List (BitVec 64)}
    (hval : limbsVal sl = n) (hiLt : i < sl.length) (h8 : 8 * i + 8 ≤ byteLen n)
    (hcap : 8 * i + 8 ≤ 2 ^ 64) :
    let dec := decodeBytes n
    let wi := sl[i]'hiLt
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
  have h8d : 8 * i + 8 ≤ dec.length := hdecL ▸ h8
  have hb (r : Nat) (hr : r < 8) : 8 * i + r < byteLen n := n_lt_of_add8 hr h8
  have hbd (r : Nat) (hr : r < 8) : 8 * i + r < dec.length := n_lt_of_add8 hr h8d
  have hstep : ∀ {k m : Nat} (hk : k < dec.length),
      (dec.drop k).take (m + 1) = dec[k]'hk :: (dec.drop (k + 1)).take m := fun hk => by
    rw [List.drop_eq_getElem_cons hk, List.take_succ_cons]
  have hchEq : (dec.drop (8 * i)).take 8 =
      [dec[8 * i + 0]'(hbd 0 (by decide)), dec[8 * i + 1]'(hbd 1 (by decide)),
       dec[8 * i + 2]'(hbd 2 (by decide)), dec[8 * i + 3]'(hbd 3 (by decide)),
       dec[8 * i + 4]'(hbd 4 (by decide)), dec[8 * i + 5]'(hbd 5 (by decide)),
       dec[8 * i + 6]'(hbd 6 (by decide)), dec[8 * i + 7]'(hbd 7 (by decide))] := by
    rw [hstep (by simpa only [Nat.add_zero] using hbd 0 (by decide)),
      hstep (hbd 1 (by decide)), hstep (hbd 2 (by decide)), hstep (hbd 3 (by decide)),
      hstep (hbd 4 (by decide)), hstep (hbd 5 (by decide)), hstep (hbd 6 (by decide)),
      hstep (hbd 7 (by decide)), List.take_zero]
    rfl
  have htkL : (dec.take (8 * i)).length = 8 * i :=
    List.length_take_of_le (Nat.le_trans (Nat.le_add_right _ 8) h8d)
  rw [Nat.mul_succ, list_take_succ_chunk, hchEq,
    bytes_append_split dst _ _ (8 * i) htkL
      (by rw [List.length_append, htkL]; exact hcap),
    bytes_8_cells,
    ← show ((wi &&& 255#64).setWidth 8) = (dec[8 * i + 0]'(hbd 0 (by decide))).toBitVec from by
      simpa only [Nat.mul_zero, BitVec.ushiftRight_zero] using
        decode_word_byte hval hiLt (r := 0) (by decide) (hb 0 (by decide)),
    ← decode_word_byte hval hiLt (r := 1) (by decide) (hb 1 (by decide)),
    ← decode_word_byte hval hiLt (r := 2) (by decide) (hb 2 (by decide)),
    ← decode_word_byte hval hiLt (r := 3) (by decide) (hb 3 (by decide)),
    ← decode_word_byte hval hiLt (r := 4) (by decide) (hb 4 (by decide)),
    ← decode_word_byte hval hiLt (r := 5) (by decide) (hb 5 (by decide)),
    ← decode_word_byte hval hiLt (r := 6) (by decide) (hb 6 (by decide)),
    ← decode_word_byte hval hiLt (r := 7) (by decide) (hb 7 (by decide))]

/-! ## 2. `ln_encode_sized_bytes_wp` -/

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
  have hremLt8 : rem < 8 := hremDef ▸ Nat.mod_lt bs.length (by decide)
  have hnwIdx : (len >>> (3 : Nat)).toNat = nw := by wnf_bv [hlenToNat, hnwDef]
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
          by_cases hjlt : j < rem
          · have hj8 : j < 8 := Nat.lt_trans hjlt hremLt8
            have hult2 : (BitVec.ofNat 64 j).ult (len &&& 7#64) = true := by
              rw [hremBv]; wnf_omega at hjlt hremLt8 ⊢
            have hsh3 : BitVec.ofNat 64 j <<< (3 : Nat) = BitVec.ofNat 64 (8 * j) :=
              bv64_shl3_nat (n_mul8_lt_of_lt8 hj8)
            have hidxLt : 8 * nw + j < bs.length := n_mul8_add_lt hnwDef hremDef hjlt
            obtain ⟨bCur, hbCurDef⟩ :
                ∃ b, b = bs[8 * nw + j]'hidxLt := ⟨_, rfl⟩
            have hsrc1 := bytes_take_split src bs (k := 8 * nw + j) (n := 1) hidxLt hlenFit
            have htk1 : (bs.drop (8 * nw + j)).take 1 = [bCur] := by
              rw [hbCurDef, List.drop_eq_getElem_cons hidxLt]; rfl
            rw [htk1, ← cell_i8_eq_bytes] at hsrc1
            have hml1 : (cell (t := i8) (src + BitVec.ofNat 64 (8 * nw + j))
                  bCur.toBitVec ⋆
                (BiPool.LimbsAt pool st ⋆ array64 st.scratchPtr curScr ⋆
                 bytes src (bs.take (8 * nw + j)) ⋆
                 bytes (src + BitVec.ofNat 64 (8 * nw + j + 1))
                   (bs.drop (8 * nw + j + 1)) ⋆ R)) m2 := by
              have h0 := hml; rw [hsrc1] at h0
              fperm h0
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
                    have hdropL : (bs.drop (8 * nw)).length = rem := by
                      rw [List.length_drop]; exact n_sub_mul8_eq_rem hnwDef hremDef
                    have hjDrop : j < (bs.drop (8 * nw)).length := hdropL ▸ hjlt
                    have haccLt : topCur.toNat < 2 ^ (8 * j) := by
                      rw [htopVal]
                      have h1 := littleEndian_lt ((bs.drop (8 * nw)).take j)
                      rw [List.length_take_of_le (Nat.le_of_lt hjDrop)] at h1
                      exact h1
                    have htopNext :
                        (topCur ||| (bCur.toBitVec.setWidth 64 <<< (8 * j))).toNat =
                          littleEndian ((bs.drop (8 * nw)).take (j + 1)) := by
                      rw [bv64_or_shl8_toNat hj8 haccLt, htopVal]
                      have hsp : (bs.drop (8 * nw)).take (j + 1) =
                          (bs.drop (8 * nw)).take j ++ [bCur] := by
                        rw [List.take_add_one, List.getElem?_eq_getElem hjDrop, hbCurDef]
                        simp
                      rw [hsp, littleEndian_append, List.length_take_of_le (Nat.le_of_lt hjDrop)]
                      simp [littleEndian]
                    have hj1Bv : BitVec.ofNat 64 j + 1 = BitVec.ofNat 64 (j + 1) :=
                      (BitVec.ofNat_add j 1).symm
                    have hmod64 : (BitVec.ofNat 64 (8 * j)).toNat % 64 = 8 * j := by
                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (n_mul8_lt_of_lt8 hj8)]
                      exact n_mod64_mul8_lt8 hj8
                    rw [hsh3, hmod64, hj1Bv]
                    exact ih2 (topCur ||| (bCur.toBitVec.setWidth 64 <<< (8 * j)), j + 1)
                      m2 (n_sub_succ_lt hjlt) ⟨rfl, hjlt, htopNext⟩
          · have hjeq : j = rem := Nat.le_antisymm hjLe (Nat.not_lt.mp hjlt)
            rw [hjeq] at htopVal ⊢
            have hult2 : (BitVec.ofNat 64 rem).ult (len &&& 7#64) = false := by
              rw [hremBv, BitVec.ult]; simp
            have hshRem : (len &&& 7#64) <<< (3 : Nat) = BitVec.ofNat 64 (8 * rem) := by
              rw [hremBv]; exact bv64_shl3_nat (n_mul8_lt_of_lt8 hremLt8)
            have hsubRem : bs.length - 8 * nw = rem := n_sub_mul8_eq_rem hnwDef hremDef
            have hdropEq : (bs.drop (8 * nw)).take rem = bs.drop (8 * nw) :=
              List.take_of_length_le (by rw [List.length_drop, hsubRem]; exact Nat.le_refl _)
            rw [hdropEq] at htopVal
            have haccLt : topCur.toNat < 2 ^ (8 * rem) := by
              rw [htopVal]
              have h1 := littleEndian_lt (bs.drop (8 * nw))
              rw [List.length_drop, hsubRem] at h1
              exact h1
            have hnwLtScr : nw < curScr.length := hscrL ▸ hnwDef ▸ hscr
            have hmlS : (array64 st.scratchPtr curScr ⋆
                (BiPool.LimbsAt pool st ⋆ bytes src bs ⋆ R)) m2 := by
              fperm hml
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
                  have hidxNw : len.toNat / 8 = nw := hlenToNat ▸ hnwDef.symm
                  have hshMod : ((len &&& 7#64) <<< (3 : Nat)).toNat % 64 = 8 * rem := by
                    rw [hshRem, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (n_mul8_lt_of_lt8 hremLt8)]
                    exact n_mod64_mul8_lt8 hremLt8
                  rw [hnlimbsDef, hpk3Eq, hidxNw, hshMod,
                    limbsVal_take_succ_set hnwLtScr, hVal,
                    ← htopFinDef, htopFinN, Nat.mul_add]
                  have h8le : 8 * nw ≤ bs.length := hnwDef ▸ Nat.mul_div_le bs.length 8
                  have h1 : littleEndian bs = littleEndian (bs.take (8 * nw)) +
                      2 ^ (64 * nw) * littleEndian (bs.drop (8 * nw)) := by
                    conv => lhs; rw [← List.take_append_drop (8 * nw) bs]
                    rw [littleEndian_append, List.length_take_of_le h8le, ← Nat.mul_assoc]
                  have h2 : 2 ^ (64 * nw) * 2 ^ (8 * rem) = 2 ^ (8 * bs.length) := by
                    rw [← Nat.pow_add, show 64 * nw + 8 * rem = 8 * bs.length by
                      rw [show 64 * nw = 8 * (8 * nw) from Nat.mul_assoc 8 8 nw,
                        ← Nat.mul_add, n_div_add_rem hnwDef hremDef]]
                  unfold encodeBytes; rw [h1, h2, Nat.add_assoc]
                have hnlimbsLtMax : nlimbs < biMaxLimbs := by
                  rw [hnlimbsDef, hnwDef]
                  exact Nat.lt_of_le_of_lt
                    (Nat.succ_le_succ (Nat.div_le_div_right hlenMax)) (by decide)
                have hnlimbsToNat : (BitVec.ofNat 64 nlimbs).toNat = nlimbs := by
                  rw [BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (Nat.lt_trans hnlimbsLtMax (by decide))]
                refine wp_call_spec hPack ?_; dsimp only [vals, Arg.val]
                rw [show (len >>> 3) + 1#64 = BitVec.ofNat 64 nlimbs from hnlimbsBv]
                refine ⟨st, pk3, bytes src bs ⋆ R, hwf, Or.inl rfl,
                  by rw [hnlimbsToNat, hpk3Len, hscrL, hnlimbsDef, hnwDef]; exact hscr,
                  by simp only [show (0 : BitVec 64) = 0#64 from rfl, ↓reduceIte,
                       hnlimbsToNat, hvalFin, ← lnLimbs_eq_biLimbs, lnLimbs_encodeBytes]
                     rw [← hnwDef, ← hnlimbsDef]; exact hnlimbsLtMax,
                  by simp only [show (0 : BitVec 64) = 0#64 from rfl, ↓reduceIte,
                       hnlimbsToNat, hvalFin, ← lnLimbs_eq_biLimbs, lnLimbs_encodeBytes]
                     exact hfree,
                  by fperm hm3, ?_⟩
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
                  (by dsimp only; rwa [Nat.add_assoc, ← Nat.add_assoc (bs.length / 8) 1 1] at hlen')
                  hne' hden' ?_
                have hL : BiPool.LimbsAt pool { st' with scratch := pk3 } =
                    BiPool.LimbsAt pool st' := by
                  unfold BiPool.LimbsAt; dsimp only; rw [hpk3Len, hscrL, ← hExt.2.2.2.1]
                unfold BiPool.At; dsimp only; rw [hL, hExt.2.1]
                fperm hm')

public section

theorem ln_encode_sized_bytes_wp (Γ : Env) (hPack : Γ.Has "bi_pack_limbs" biPackLimbsSpec) :
    ∀ xs m Q X, lnEncodeSizedBytesSpec xs m Q X →
      Func.wp Γ ln_encode_sized_bytes.body xs m Q X := by
  rintro ⟨pool, src, len, ⟨⟩⟩ m Q X ⟨st, bs, R, hwf, hlenEq, hlenMax, hfree, hscr, hm, hQ⟩
  obtain ⟨nw, hnwDef⟩ : ∃ k, k = bs.length / 8 := ⟨_, rfl⟩
  obtain ⟨rem, hremDef⟩ : ∃ k, k = bs.length % 8 := ⟨_, rfl⟩
  obtain ⟨nlimbs, hnlimbsDef⟩ : ∃ k, k = nw + 1 := ⟨_, rfl⟩
  have hlenFit : bs.length ≤ 2 ^ 64 := Nat.le_of_lt (n_lt64_of_max hlenMax)
  have hlenToNat : len.toNat = bs.length := hlenEq.symm
  obtain ⟨hnwBv, hremBv, hbaseBv⟩ := bv64_div_mod8 hlenToNat
  rw [← hnwDef] at hnwBv hbaseBv; rw [← hremDef] at hremBv
  have hnlimbsBv : (len >>> (3 : Nat)) + 1#64 = BitVec.ofNat 64 nlimbs := by
    rw [hnwBv, hnlimbsDef]; exact (BitVec.ofNat_add nw 1).symm
  have hwf3 := hwf.2.2
  have hmBox : (cell64 (pool + 24#64) st.scratchPtr ⋆
      cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
      (cell64 pool st.limbsPtr ⋆ cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
       cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
       array64 st.limbsPtr st.limbs ⋆ array64 st.scratchPtr st.scratch ⋆
       bytes src bs ⋆ R)) m := by fperm [BiPool.At, BiPool.LimbsAt] hm
  generalize hRenc0 : (cell64 pool st.limbsPtr ⋆ cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
    cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
    array64 st.limbsPtr st.limbs ⋆ array64 st.scratchPtr st.scratch ⋆
    bytes src bs ⋆ R) = Renc0 at hmBox
  clear hRenc0
  dsimp only [Func.wp, ln_encode_sized_bytes, ln_encode_sized_bytes_body]
  sym =>
    fsteps_nogrp
    · ftactic => exfalso; wnf_bv [lnSizedBytesMaxLen]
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
            fperm [BiPool.At] hm)
          (fun L ⟨i, curScr⟩ ml ⟨hiLe, hscrL, hVal, hml⟩ ih => by
            dsimp only [Blocks.get] at hiLe hscrL hVal hml ⊢
            by_cases hilt : i < nw
            · have hult : (BitVec.ofNat 64 i).ult (len >>> (3 : Nat)) = true := by
                rw [hnwBv]; unfold lnSizedBytesMaxLen at hlenMax
                wnf_omega at hilt hnwDef hlenMax ⊢
              have hoffBv : BitVec.ofNat 64 i <<< (3 : Nat) = BitVec.ofNat 64 (8 * i) :=
                bv64_shl3_nat (n_mul8_lt64_of_max (hnwDef ▸ hiLe) hlenMax)
              have h8i8 : 8 * i + 8 ≤ bs.length := n_mul8_add8_le hnwDef hilt
              have hchunkL : ((bs.drop (8 * i)).take 8).length = 8 := by
                rw [List.length_take, List.length_drop,
                  Nat.min_eq_left (Nat.le_sub_of_add_le' h8i8)]
              rcases hch : (bs.drop (8 * i)).take 8 with
                _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3,
                  _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
                simp [hch] at hchunkL
              have hsrcSp := bytes_take_split src bs (k := 8 * i) (n := 8) h8i8 hlenFit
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
                fperm hml
              clear hml
              generalize hRL1 : (BiPool.LimbsAt pool st ⋆ bytes src (bs.take (8 * i)) ⋆
                bytes (src + BitVec.ofNat 64 (8 * i + 8)) (bs.drop (8 * i + 8)) ⋆ R) =
                RL1 at hmlBox
              have hiLtScr : i < curScr.length :=
                Nat.lt_trans hilt (hscrL ▸ hnwDef ▸ hscr)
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
                    rw [hpkEq, limbsVal_take_succ_set hiLtScr, hVal,
                      ← hw8Def, hw8Def, pack8_toNat, ← hch,
                      Nat.mul_succ, list_take_succ_chunk,
                      littleEndian_append,
                      List.length_take_of_le (Nat.le_trans (Nat.le_add_right _ 8) h8i8),
                      ← Nat.mul_assoc]
                  have hi1Bv : BitVec.ofNat 64 i + 1 = BitVec.ofNat 64 (i + 1) :=
                    (BitVec.ofNat_add i 1).symm
                  rw [hi1Bv]
                  refine ih (i + 1, pk) m1 (n_sub_succ_lt hilt)
                    ⟨hilt, by dsimp only; rw [hpkLen, hscrL], hpkTake, ?_⟩
                  rw [← hRL1] at hm1
                  rw [hsrcSp]
                  fperm hm1
            · have hieq : i = nw := Nat.le_antisymm hiLe (Nat.not_lt.mp hilt)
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
        exact hInvalid (fun ⟨⟨hpos, _⟩, _⟩ => Nat.ne_of_gt hpos hn0)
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
          have hclzLt : topBv.clz.toNat < 64 := (bv_clz_bits_bounds htopNe).2.1
          have hbitN : (63#64 - topBv.clz).toNat = 63 - topBv.clz.toNat := by
            wnf_omega at hclzLt ⊢
          have hblenBv : ((BitVec.ofNat 64 (lnLimbs n) - 1#64) <<< (3 : Nat)) +
              ((63#64 - topBv.clz) >>> (3 : Nat)) = BitVec.ofNat 64 (byteLen n) := by
            unfold byteLen; rw [hlogEq]; unfold biMaxLimbs at hnlMax
            wnf_omega at hnlPos hnlMax hclzLt ⊢
          have hblenBv' : ((BitVec.ofNat 64 (lnLimbs n) - 1) <<< OfNat.ofNat 3) +
              ((63 - topBv.clz) >>> OfNat.ofNat 3) = BitVec.ofNat 64 (byteLen n) := hblenBv
          sym =>
            fsteps
            · ftactic =>
                have handNe : ((63#64 - topBv.clz) &&& 7#64) ≠ 0#64 := by wnf_bv
                have hmodNe : n.log2 % 8 ≠ 0 := by
                  rw [hlogEq]; wnf_omega at handNe hclzLt ⊢
                exact hInvalid (fun ⟨⟨_, hm8⟩, _⟩ => hmodNe hm8)
            · ftactic =>
                have hblenGt : lnSizedBytesMaxLen < byteLen n := by
                  have hlt : byteLen n < 2 ^ 64 := by
                    unfold byteLen; rw [hlogEq]
                    exact Nat.lt_of_le_of_lt (Nat.div_le_div_right
                      (Nat.add_le_add (Nat.mul_le_mul_left 64 (Nat.le_of_lt (Nat.lt_of_le_of_lt
                        (Nat.sub_le _ _) hnlMax))) (Nat.sub_le 63 _))) (by decide)
                  wnf_bv [hblenBv', lnSizedBytesMaxLen]
                exact hInvalid (fun ⟨_, hle⟩ => Nat.not_lt.mpr hle hblenGt)
            · ftactic =>
                have handEq : ((63#64 - topBv.clz) &&& 7#64) = 0#64 := by wnf_bv
                have hmod0 : n.log2 % 8 = 0 := by
                  rw [hlogEq]; wnf_omega at handEq hclzLt ⊢
                have hblenLe : byteLen n ≤ lnSizedBytesMaxLen := by
                  have hlt : byteLen n < 2 ^ 64 := by
                    unfold byteLen; rw [hlogEq]
                    exact Nat.lt_of_le_of_lt (Nat.div_le_div_right
                      (Nat.add_le_add (Nat.mul_le_mul_left 64 (Nat.le_of_lt (Nat.lt_of_le_of_lt
                        (Nat.sub_le _ _) hnlMax))) (Nat.sub_le 63 _))) (by decide)
                  wnf_bv [hblenBv', lnSizedBytesMaxLen]
                rw [hblenBv']
                exact hValid ⟨⟨hnPos, hmod0⟩, hblenLe⟩
        · intro J hJ
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hodd : (a &&& 1#64) ≠ 0#64 := by wnf_bv
                obtain ⟨hn62, hshr, hshrN⟩ := lnDenotes_inline_shr1 hden hodd
                have hnl1 : lnLimbs n = 1 :=
                  limbLenNat_eq_one_of_pos_lt hnPos (Nat.lt_trans hn62 (by decide))
                have htopNe : a >>> (1 : Nat) ≠ 0#64 := fun h0 => hnNe0 (by
                  have := congrArg BitVec.toNat h0; rw [hshrN] at this; exact this)
                have hclz : (a >>> (1 : Nat)).clz.toNat = 64 - (n.log2 + 1) := by
                  rw [BitVec.toNat_clz]
                  have hne' : a >>> (1 : Nat) ≠ 0 := htopNe
                  simp only [hne', ↓reduceIte, hshrN]
                have hlogLt : n.log2 < 64 :=
                  (Nat.log2_lt hnNe0).mpr (Nat.lt_trans hn62 (by decide))
                have h63eq : 63 - (64 - (n.log2 + 1)) = n.log2 := by
                  rw [show 64 - (n.log2 + 1) = 63 - n.log2 from Nat.succ_sub_succ_eq_sub 63 n.log2,
                    Nat.sub_sub_self (Nat.le_of_lt_succ hlogLt)]
                exact ⟨rfl, by rw [hnl1]; rfl, htopNe,
                  by rw [hnl1, hclz, Nat.sub_self, Nat.mul_zero, Nat.zero_add, h63eq]⟩
            · ftactic =>
                have hev : (a &&& 1#64) = 0#64 := by wnf_bv
                obtain ⟨hbound, htopBound, hge62, hidxEq, hlen, hn1, hnm, hidxBv, hget, hdecN,
                  hval, htopNe⟩ := lnDenotes_promoted hwf hden hev
                have hwf2 := hwf.2.1
                have hbound' : a.toNat / 2 - 1 < st.limbs.length := hidxEq ▸ hbound
                have hget' : st.limbs[a.toNat / 2 - 1]'hbound' = BitVec.ofNat 64 (2 * lnLimbs n) :=
                  by simpa only [hidxEq] using hget
                have hidxPos : 0 < a.toNat / 2 := by
                  have hne0 : a ≠ 0#64 := BigInt.Denotes.ne_zero hden
                  wnf_omega at hne0 hev ⊢
                have hm0 : (cell64 pool st.limbsPtr ⋆ array64 st.limbsPtr st.limbs ⋆
                    (cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
                     cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
                     cell64 (pool + 24#64) st.scratchPtr ⋆
                     cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
                     array64 st.scratchPtr st.scratch ⋆ R)) m := by
                  fperm [BiPool.At, BiPool.LimbsAt] hm
                clear hm
                generalize hRlen0 : (cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
                  cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
                  cell64 (pool + 24#64) st.scratchPtr ⋆
                  cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
                  array64 st.scratchPtr st.scratch ⋆ R) = Rlen0 at hm0
                clear hRlen0
                sym =>
                  fsteps_nogrp
                  ftactic =>
                      let idx := (a >>> (1 : Nat)).toNat - 1
                      let nl := lnLimbs n
                      have hnlBv : st.limbs[a.toNat / 2 - 1]'hbound' >>> (1 : Nat) =
                          BitVec.ofNat 64 nl := by
                        rw [hget', hdecN]
                      let sl := (st.limbs.drop (idx + 1)).take nl
                      have hnlLeRem : nl ≤ st.limbs.length - (idx + 1) :=
                        Nat.le_sub_of_add_le' (Nat.le_trans hlen hwf.1)
                      have hsliceL : sl.length = nl := by
                        simp only [sl, List.length_take, List.length_drop, Nat.min_eq_left hnlLeRem]
                      have hsliceNe : sl ≠ [] :=
                        List.ne_nil_of_length_pos (hsliceL.symm ▸ hn1)
                      have hlastEq : sl.getLast hsliceNe = st.limbs[idx + nl]'htopBound := by
                        rw [List.getLast_eq_getElem]
                        simp only [sl, List.getElem_take, List.getElem_drop, hsliceL]
                        congr 1
                        rw [Nat.add_assoc, Nat.add_comm 1, Nat.sub_add_cancel hn1]
                      have hlastNe : sl.getLast hsliceNe ≠ 0#64 := by
                        rw [hlastEq]; exact htopNe
                      have hlog := limbsVal_log2 hsliceNe hlastNe
                      rw [hval, hsliceL, hlastEq] at hlog
                      have hclzLt := clz64_lt_of_ne_zero htopNe
                      have h2nlLt : 2 * nl < 2 ^ 64 :=
                        Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hnm (by decide)) (by decide)
                      have htopIdx : a.toNat / 2 +
                          (st.limbs[a.toNat / 2 - 1]'hbound').toNat / 2 - 1 = idx + nl := by
                        rw [hget', BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2nlLt,
                          Nat.mul_div_cancel_left _ (by decide), Nat.add_comm (a.toNat / 2) nl,
                          Nat.add_sub_assoc hidxPos, Nat.add_comm nl, ← hidxEq]
                      have htopB' : a.toNat / 2 +
                          (st.limbs[a.toNat / 2 - 1]'hbound').toNat / 2 - 1 <
                          st.limbs.length := htopIdx ▸ htopBound
                      have htopEq : st.limbs[a.toNat / 2 +
                          (st.limbs[a.toNat / 2 - 1]'hbound').toNat / 2 - 1]'htopB' =
                          st.limbs[idx + nl]'htopBound := by
                        simp only [htopIdx]
                      have h64nl : 64 * nl - 1 - (st.limbs[idx + nl]'htopBound).clz.toNat =
                          64 * (nl - 1) + (63 - (st.limbs[idx + nl]'htopBound).clz.toNat) := by
                        rw [show 64 * nl = 64 * (nl - 1) + 64 by
                            rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hn1],
                          Nat.add_sub_assoc (by decide : 1 ≤ 64),
                          Nat.add_sub_assoc (Nat.le_of_lt_succ hclzLt)]
                      exact ⟨rfl, hnlBv, by rw [htopEq]; exact htopNe,
                        by rw [htopEq, hlog, h64nl]⟩

/-! ## 4. `ln_decode_sized_bytes_wp` -/

private c0_subexpr! ln_decode_inline_sub from ln_decode_sized_bytes_body at
  [callSkip, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzT]

private c0_subexpr! ln_decode_promoted_sub from ln_decode_sized_bytes_body at
  [callSkip, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF]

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
    rw [hLDef]; unfold byteLen
    exact Nat.div_lt_of_lt_mul (Nat.lt_trans hlogLt (by decide))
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
          fperm hm)
        (fun L1 j ml hjLe hml ih => by
          dsimp only [Blocks.get] at hml ⊢
          have hjToNat : (BitVec.ofNat 64 j).toNat = j := by wnf_omega at hjLe hLLt8 ⊢
          by_cases hjlt : j < L
          · have hj8 : j < 8 := Nat.lt_trans hjlt hLLt8
            have hjCap : j + 1 ≤ dstCap.toNat := Nat.le_trans hjlt hleCap
            have hjDec : j < dec.length := hdecL ▸ hjlt
            have hult : (BitVec.ofNat 64 j).ult (BitVec.ofNat 64 L) = true := by
              wnf_omega at hjlt hLLt8 ⊢
            have hsh3 : BitVec.ofNat 64 j <<< (3 : Nat) = BitVec.ofNat 64 (8 * j) :=
              bv64_shl3_nat (n_mul8_lt_of_lt8 hj8)
            rw [region_pop_chunk dst (k := j) (step := 1) (total := dstCap.toNat)
              hjCap hcapFit] at hml
            have hreg1 : (region (dst + BitVec.ofNat 64 j) 1 ⋆
                (BiPool.At pool st ⋆ bytes dst (dec.take j) ⋆
                 region (dst + BitVec.ofNat 64 (j + 1)) (dstCap.toNat - (j + 1)) ⋆ R)) ml := by
              fperm hml
            obtain ⟨v0, hm_c⟩ := region1_to_cell_i8 hreg1
            clear hml hreg1
            have hj1Eq : (BitVec.ofNat 64 j).toNat + (1 : BitVec 64).toNat = j + 1 := by
              rw [hjToNat]; rfl
            sym =>
              fsteps_nogrp
              · tactic => rw [hj1Eq]; exact n_sub_succ_lt hjlt
              · tactic => rw [hj1Eq]; exact hjlt
              · tactic =>
                  rename_i m1 hm1
                  have hbyteEq : ((a >>> (1 : Nat) >>> (8 * j)) &&& 255#64).setWidth 8 =
                      (dec[j]'hjDec).toBitVec := by
                    rw [decode_byte_from_word (a >>> (1 : Nat)) hj8, hshrN]
                    simp only [hdecDef]
                    congr 1
                    have hg := getByte_decodeBytes n j (hLDef ▸ hjlt)
                    rw [getByte_eq_getByteRaw (hLDef ▸ hjlt)] at hg
                    unfold getByteRaw at hg; rw [Nat.shiftRight_eq_div_pow] at hg
                    exact hg.symm
                  have htkSucc : dec.take (j + 1) = dec.take j ++ [dec[j]'hjDec] := by
                    rw [List.take_add_one, List.getElem?_eq_getElem hjDec]; rfl
                  have hmod64 : (BitVec.ofNat 64 (8 * j)).toNat % 64 = 8 * j := by
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (n_mul8_lt_of_lt8 hj8)]
                    exact n_mod64_mul8_lt8 hj8
                  have htkL : (dec.take j).length = j := List.length_take_of_le (Nat.le_of_lt hjDec)
                  rw [hsh3, hmod64, hbyteEq, cell_i8_eq_bytes] at hm1
                  rw [hj1Eq, htkSucc, bytes_append_split dst _ _ j htkL
                    (by rw [List.length_append, htkL, List.length_singleton]
                        exact Nat.le_trans hjCap hcapFit)]
                  fperm hm1
          · have hjeq : j = L := Nat.le_antisymm hjLe (Nat.not_lt.mp hjlt)
            rw [hjeq] at hml ⊢
            have hult : (BitVec.ofNat 64 L).ult (BitVec.ofNat 64 L) = false := by
              rw [BitVec.ult]; simp
            sym =>
              fsteps_nogrp
              ftactic =>
                rw [List.take_of_length_le (hdecL ▸ Nat.le_refl L)] at hml
                fperm hml)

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
  obtain ⟨sl, hsliceDef⟩ : ∃ s, s = (st.limbs.drop (idx + 1)).take (nw + 1) := ⟨_, rfl⟩
  have hlenLimbs : idx + 1 + (nw + 1) ≤ st.limbs.length :=
    hidxDef ▸ hnlEq ▸ Nat.le_trans hlen hwf1
  have hsliceL : sl.length = nw + 1 := by
    rw [hsliceDef, List.length_take, List.length_drop,
      Nat.min_eq_left (Nat.le_sub_of_add_le' hlenLimbs)]
  have hvalSlice : limbsVal sl = n := by
    rw [hsliceDef, hidxDef, ← hnlEq]; exact hval
  obtain ⟨hnwBv, hremBv, _⟩ := bv64_div_mod8 hLToNat
  rw [← hnwDef] at hnwBv; rw [← hremDef] at hremBv
  obtain ⟨limbsBase, hlbDef⟩ : ∃ p, p = st.limbsPtr + BitVec.ofNat 64 (8 * (idx + 1)) := ⟨_, rfl⟩
  have hlimbsPtr : st.limbsPtr + ((a >>> (1 : Nat)) - 1#64) * 8#64 + 1#64 * 8#64 = limbsBase := by
    rw [hidxBv, ← hidxDef, hlbDef]
    exact bv64_ptr_add_mul8_one st.limbsPtr (Nat.lt_trans (hidxDef ▸ hbound) hwf2)
  have hspLimb := array64_split3 st.limbsPtr st.limbs (idx + 1) (nw + 1) hlenLimbs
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
  have hmSplit : (array64 limbsBase sl ⋆ region dst dstCap.toNat ⋆ RPool) m := by
    unfold BiPool.At BiPool.LimbsAt at hm
    rw [hspLimb] at hm; dsimp only [RPool]; fperm hm
  have hDone : ∀ m', (array64 limbsBase sl ⋆ bytes dst dec ⋆
      region (dst + BitVec.ofNat 64 L) (dstCap.toNat - L) ⋆ RPool) m' →
      Q (BitVec.ofNat 64 L, ()) m' := by
    intro m' hm'
    apply hValid m'
    unfold BiPool.At BiPool.LimbsAt; rw [hspLimb]
    dsimp only [RPool] at hm'
    fperm hm'
  have hmLoad : (cell64 pool st.limbsPtr ⋆ (array64 limbsBase sl ⋆
      region dst dstCap.toNat ⋆
      (cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
       cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
       cell64 (pool + 24#64) st.scratchPtr ⋆
       cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
       array64 st.limbsPtr (st.limbs.take (idx + 1)) ⋆
       array64 (st.limbsPtr + BitVec.ofNat 64 (8 * (idx + 1 + (nw + 1))))
         (st.limbs.drop (idx + 1 + (nw + 1))) ⋆
       array64 st.scratchPtr st.scratch ⋆ R))) m := by
    have hmS := hmSplit; dsimp only [RPool] at hmS; fperm hmS
  clear hm
  generalize hRld0 : (array64 limbsBase sl ⋆ region dst dstCap.toNat ⋆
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
        (fun i => array64 limbsBase sl ⋆ bytes dst (dec.take (8 * i)) ⋆
          region (dst + BitVec.ofNat 64 (8 * i)) (dstCap.toNat - 8 * i)) Rop
        (fun L1 hL1 => by
          dsimp only [wp, vals, Arg.val]
          refine hL1 0 m (Nat.zero_le _) ?_
          rw [Nat.mul_zero, List.take_zero, bytes_nil, sep_emp, Nat.sub_zero,
            show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
          fperm hmSplit)
        (fun L1 i ml hiLe hml ih => by
          dsimp only [Blocks.get] at hml ⊢
          have hiToNat : (BitVec.ofNat 64 i).toNat = i := by
            unfold lnSizedBytesMaxLen at hMaxLen; wnf_omega at hiLe hnwDef hMaxLen ⊢
          by_cases hilt : i < nw
          · have hult : (BitVec.ofNat 64 i).ult (BitVec.ofNat 64 L >>> (3 : Nat)) = true := by
              rw [hnwBv]; unfold lnSizedBytesMaxLen at hMaxLen
              wnf_omega at hilt hnwDef hMaxLen ⊢
            have hoffBv : BitVec.ofNat 64 i <<< (3 : Nat) = BitVec.ofNat 64 (8 * i) :=
              bv64_shl3_nat (n_mul8_lt64_of_max (hnwDef ▸ hiLe) hMaxLen)
            have h8i8L : 8 * i + 8 ≤ L := n_mul8_add8_le hnwDef hilt
            have h8i8Cap : 8 * i + 8 ≤ dstCap.toNat := Nat.le_trans h8i8L hleCap
            rw [region_pop_chunk dst (k := 8 * i) (step := 8) (total := dstCap.toNat)
              h8i8Cap hcapFit] at hml
            have hmlR : (region (dst + BitVec.ofNat 64 (8 * i)) 8 ⋆
                (array64 limbsBase sl ⋆ bytes dst (dec.take (8 * i)) ⋆
                 region (dst + BitVec.ofNat 64 (8 * i + 8)) (dstCap.toNat - (8 * i + 8)) ⋆
                 Rop)) ml := by
              fperm hml
            obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, hml8⟩ := region_to_8cells hmlR
            clear hml hmlR
            have hml8Box : (array64 limbsBase sl ⋆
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
                 Rop)) ml := by
              fperm hml8
            clear hml8
            generalize hRL1 : (bytes dst (dec.take (8 * i)) ⋆
              region (dst + BitVec.ofNat 64 (8 * i + 8)) (dstCap.toNat - (8 * i + 8)) ⋆
              Rop) = RL1 at hml8Box
            have hiLtSlice : i < sl.length := hsliceL ▸ Nat.lt_succ_of_lt hilt
            have hi1Eq : (BitVec.ofNat 64 i).toNat + (1 : BitVec 64).toNat = i + 1 := by
              rw [hiToNat]; rfl
            sym =>
              fsteps_nogrp
              · tactic => rw [hi1Eq]; exact n_sub_succ_lt hilt
              · tactic => rw [hi1Eq]; exact hilt
              · tactic =>
                  rename_i m1 hm1
                  clear hml8Box
                  rw [← hRL1] at hm1
                  rw [hi1Eq, Nat.mul_succ,
                    hdecDef, ← Nat.mul_succ 8 i,
                    decode_word_8_bytes_eq hvalSlice hiLtSlice (hLDef ▸ h8i8L)
                      (Nat.le_trans h8i8Cap hcapFit),
                    ← hdecDef, Nat.mul_succ]
                  fperm hm1
          · have hieq : i = nw := Nat.le_antisymm hiLe (Nat.not_lt.mp hilt)
            rw [hieq] at hml ⊢
            have hult : (BitVec.ofNat 64 nw).ult (BitVec.ofNat 64 L >>> (3 : Nat)) = false := by
              rw [hnwBv, BitVec.ult]; simp
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hrem0 : rem = 0 := by
                    have h0 : BitVec.ofNat 64 L &&& 7#64 = 0#64 := by assumption
                    rw [hremBv] at h0; wnf_omega at h0 hremDef ⊢
                  have h8nw : 8 * nw = L := by
                    have h := n_div_add_rem hnwDef hremDef; rw [hrem0, Nat.add_zero] at h; exact h
                  rw [h8nw, List.take_of_length_le (hdecL ▸ Nat.le_refl L)] at hml
                  fperm hml
              · ftactic =>
                  have hbaseBv : (BitVec.ofNat 64 L >>> (3 : Nat)) <<< (3 : Nat) =
                      BitVec.ofNat 64 (8 * nw) := by
                    rw [hnwBv]
                    exact bv64_shl3_nat (n_mul8_lt64_of_max (hnwDef ▸ Nat.le_refl _) hMaxLen)
                  have hnwLtSlice : nw < sl.length := hsliceL ▸ Nat.lt_succ_self nw
                  have hremLt8 : rem < 8 := hremDef ▸ Nat.mod_lt L (by decide)
                  obtain ⟨wTop, hwTopDef⟩ : ∃ w, w = sl[nw]'hnwLtSlice := ⟨_, rfl⟩
                  have hBTop : L / 8 < sl.length := hnwDef ▸ hnwLtSlice
                  have hwTopEq : sl[L / 8]'hBTop = wTop := by
                    rw [hwTopDef]; simp only [← hnwDef]
                  rw [hwTopEq]
                  refine wp_while_record (ts := [i64]) (α := Nat)
                    (fun j => (BitVec.ofNat 64 j, ())) (fun j => rem - j) (fun j => j ≤ rem)
                    (fun j => array64 limbsBase sl ⋆ bytes dst (dec.take (8 * nw + j)) ⋆
                      region (dst + BitVec.ofNat 64 (8 * nw + j)) (dstCap.toNat - (8 * nw + j))) Rop
                    (fun L2 hL2 => by
                      dsimp only [wp, vals, Arg.val]
                      refine hL2 0 ml (Nat.zero_le _) ?_
                      rw [Nat.add_zero]; fperm hml)
                    (fun L2 j m2 hjLe hm2 ih2 => by
                      dsimp only [Blocks.get] at hm2 ⊢
                      have hjToNat : (BitVec.ofNat 64 j).toNat = j := by
                        wnf_omega at hjLe hremLt8 ⊢
                      by_cases hjlt : j < rem
                      · have hj8 : j < 8 := Nat.lt_trans hjlt hremLt8
                        have hidxL : 8 * nw + j < L := n_mul8_add_lt hnwDef hremDef hjlt
                        have hidxDec : 8 * nw + j < dec.length := hdecL ▸ hidxL
                        have hidxCap : 8 * nw + j + 1 ≤ dstCap.toNat := Nat.le_trans hidxL hleCap
                        have hult2 : (BitVec.ofNat 64 j).ult (BitVec.ofNat 64 L &&& 7#64) =
                            true := by
                          rw [hremBv]; wnf_omega at hjlt hremLt8 ⊢
                        have hsh3 : BitVec.ofNat 64 j <<< (3 : Nat) = BitVec.ofNat 64 (8 * j) :=
                          bv64_shl3_nat (n_mul8_lt_of_lt8 hj8)
                        rw [region_pop_chunk dst (k := 8 * nw + j) (step := 1)
                          (total := dstCap.toNat) hidxCap hcapFit] at hm2
                        have hreg1 : (region (dst + BitVec.ofNat 64 (8 * nw + j)) 1 ⋆
                            (array64 limbsBase sl ⋆ bytes dst (dec.take (8 * nw + j)) ⋆
                             region (dst + BitVec.ofNat 64 (8 * nw + j + 1))
                               (dstCap.toNat - (8 * nw + j + 1)) ⋆ Rop)) m2 := by
                          fperm hm2
                        obtain ⟨v0, hm2_c⟩ := region1_to_cell_i8 hreg1
                        clear hm2 hreg1
                        have hj1Eq : (BitVec.ofNat 64 j).toNat + (1 : BitVec 64).toNat = j + 1 := by
                          rw [hjToNat]; rfl
                        sym =>
                          fsteps_nogrp
                          · tactic => rw [hj1Eq]; exact n_sub_succ_lt hjlt
                          · tactic => rw [hj1Eq]; exact hjlt
                          · tactic =>
                              rename_i m3 hm3
                              have hbyteEq : ((wTop >>> (8 * j)) &&& 255#64).setWidth 8 =
                                  (dec[8 * nw + j]'hidxDec).toBitVec := by
                                rw [decode_byte_from_word wTop hj8, hwTopDef]
                                simp only [hdecDef]
                                congr 1
                                exact limb_byte_eq_decodeBytes hvalSlice hnwLtSlice
                                  hj8 (hLDef ▸ hidxL)
                              have htkSucc : dec.take (8 * nw + j + 1) =
                                  dec.take (8 * nw + j) ++ [dec[8 * nw + j]'hidxDec] := by
                                rw [List.take_add_one, List.getElem?_eq_getElem hidxDec]; rfl
                              have hmod64 : (BitVec.ofNat 64 (8 * j)).toNat % 64 = 8 * j := by
                                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (n_mul8_lt_of_lt8 hj8)]
                                exact n_mod64_mul8_lt8 hj8
                              have htkL : (dec.take (8 * nw + j)).length = 8 * nw + j :=
                                List.length_take_of_le (Nat.le_of_lt hidxDec)
                              rw [hsh3, hmod64, hbyteEq, cell_i8_eq_bytes] at hm3
                              rw [hj1Eq, ← Nat.add_assoc (8 * nw) j 1, htkSucc,
                                bytes_append_split dst _ _ (8 * nw + j) htkL
                                  (by rw [List.length_append, htkL, List.length_singleton]
                                      exact Nat.le_trans hidxCap hcapFit)]
                              fperm hm3
                      · have hjeq : j = rem := Nat.le_antisymm hjLe (Nat.not_lt.mp hjlt)
                        rw [hjeq] at hm2 ⊢
                        have hult2 : (BitVec.ofNat 64 rem).ult (BitVec.ofNat 64 L &&& 7#64) =
                            false := by
                          rw [hremBv, BitVec.ult]; simp
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            have hLsum : 8 * nw + rem = L := n_div_add_rem hnwDef hremDef
                            rw [hLsum, List.take_of_length_le (hdecL ▸ Nat.le_refl L)] at hm2
                            fperm hm2))

theorem ln_decode_sized_bytes_wp (Γ : Env)
    (hLen : Γ.Has "ln_sized_bytes_len" lnSizedBytesLenSpec) :
    ∀ xs m Q X, lnDecodeSizedBytesSpec xs m Q X →
      Func.wp Γ ln_decode_sized_bytes.body xs m Q X := by
  rintro ⟨pool, a, dst, dstCap, ⟨⟩⟩ m Q X ⟨st, n, R, hwf, hden, hm, hValid, hInvalid⟩
  dsimp only [Func.wp, ln_decode_sized_bytes, ln_decode_sized_bytes_body]
  refine wp_call_spec hLen ?_; dsimp only [vals, Arg.val]
  refine ⟨st, n, region dst dstCap.toNat ⋆ R, hwf, hden, by fperm hm, ?_, ?_⟩
  · intro ⟨hEnc, hMaxLen⟩
    obtain ⟨L, hLDef⟩ : ∃ k, k = byteLen n := ⟨_, rfl⟩
    rw [← hLDef] at hMaxLen ⊢
    have hLToNat : (BitVec.ofNat 64 L).toNat = L := by
      unfold lnSizedBytesMaxLen at hMaxLen; wnf_omega at hMaxLen ⊢
    have hLNeInv : BitVec.ofNat 64 L ≠ lnSizedBytesInvalid := by
      unfold lnSizedBytesInvalid lnSizedBytesMaxLen at *; wnf_omega at hMaxLen ⊢
    sym =>
      fsteps_nogrp
      · ftactic =>
          exact absurd (by assumption : BitVec.ofNat 64 L = 0xFFFFFFFFFFFFFFFF#64) hLNeInv
      · ftactic =>
          have hgt : dstCap.toNat < L := by wnf_bv [hLToNat, lnSizedBytesMaxLen]
          exact hInvalid (fun ⟨_, _, hle⟩ => Nat.not_lt.mpr (hLDef ▸ hle) hgt)
      · ftactic =>
          have hleCap : L ≤ dstCap.toNat := by wnf_bv [hLToNat, lnSizedBytesMaxLen]
          have hL0 : L = 0 := by wnf_bv [hLToNat, lnSizedBytesMaxLen]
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
          have hleCap : L ≤ dstCap.toNat := by wnf_bv [hLToNat, lnSizedBytesMaxLen]
          have hOk : IsEncodedBytes n ∧ byteLen n ≤ lnSizedBytesMaxLen ∧
              byteLen n ≤ dstCap.toNat := ⟨hEnc, hLDef ▸ hMaxLen, hLDef ▸ hleCap⟩
          have hodd : (a &&& 1#64) ≠ 0#64 := by wnf_bv
          exact ln_decode_inline_wp (Q := Q) Γ hden hm
            (fun m' hm' => by rw [hLDef]; exact hValid hOk m' (by rwa [← hLDef]))
            hEnc hLDef hleCap hLToNat hodd
      · ftactic =>
          have hleCap : L ≤ dstCap.toNat := by wnf_bv [hLToNat, lnSizedBytesMaxLen]
          have hOk : IsEncodedBytes n ∧ byteLen n ≤ lnSizedBytesMaxLen ∧
              byteLen n ≤ dstCap.toNat := ⟨hEnc, hLDef ▸ hMaxLen, hLDef ▸ hleCap⟩
          have hev : (a &&& 1#64) = 0#64 := by wnf_bv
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
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (n_lt64_of_max hlenMax)]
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
    (R := region dst dstCap.toNat ⋆ R) (by fperm hm) ?_
  intro res st' m1 hwf' hExt hlen' _ hvalid hden hm1
  refine ln_decode_sized_bytes_toList_wp Γ hLen hwf' hvalid
    (by simpa [SizedBytes.ofList] using hlenMax)
    (by simpa [SizedBytes.ofList] using hlenCap) hden
    (R := bytes src bs ⋆ R) (by fperm hm1) ?_
  intro m2 hm2
  rw [SizedBytes.toList_ofList] at hm2
  dsimp only [SizedBytes.ofList] at hm2
  exact hQ st' m2 hwf' hExt hlen' (by fperm hm2)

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
