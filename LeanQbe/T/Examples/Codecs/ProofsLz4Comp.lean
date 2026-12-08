/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Codecs.Spec
public import LeanQbe.T.Examples.Codecs.Program
public import LeanQbe.T.Examples.Codecs.ProofsLz4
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
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.C0Grind
meta import LeanQbe.T.Logic.C0Grind

/-!
# Verified Codec Kernels — LZ4 Block Compression Proof (`<= std3`)

Full FrameCalc WP verification of `lz4_compress_block` matching `lz4CompressBlockSpec` and
establishing `Lz4Encodes [] (src.take srcLen.toNat) (dst'.take outLen.toNat)`.
-/

set_option autoImplicit false
set_option framecalc.check true

public section

namespace LeanQbe.T.Examples.Codecs

open Std Std.ExtHashMap LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.RegionBytes

private theorem bv32_hash_shr20_lt4096 (v : BitVec 32) :
    ((BitVec.setWidth 64 ((v * 2654435761#32) >>> 20#32))).toNat < 4096 := by
  have hlt : ((v * 2654435761#32) >>> 20#32).toNat < 4096 := by
    rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hlt32 := (v * 2654435761#32).isLt
    change (v * 2654435761#32).toNat / 2 ^ ((20#32 : BitVec 32).toNat) < 4096
    rw [show (20#32 : BitVec 32).toNat = 20 from rfl]
    omega
  have hlt64 : ((v * 2654435761#32) >>> 20#32).toNat < 2 ^ 64 := by omega
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt64]
  exact hlt

private theorem bv32_ofInt_ofBytes_take4_eq {src : List UInt8} {a b : Nat}
    (ha : a + 4 ≤ src.length) (hb : b + 4 ≤ src.length)
    (heq : BitVec.ofInt 32 (Int.ofBytes ((src.drop a).take 4)) =
      BitVec.ofInt 32 (Int.ofBytes ((src.drop b).take 4))) :
    ∀ k < 4, src[a + k]? = src[b + k]? := by
  have hbytesEq (p : Nat) (hp : p + 4 ≤ src.length) :
      Int.toBytes 4 (BitVec.ofInt 32 (Int.ofBytes ((src.drop p).take 4))).toInt =
        [src[p], src[p + 1], src[p + 2], src[p + 3]] := by
    have htake : (src.drop p).take 4 = [src[p], src[p + 1], src[p + 2], src[p + 3]] := by
      have d0 : src.drop p = src[p] :: src.drop (p + 1) := List.drop_eq_getElem_cons (by omega)
      have d1 : src.drop (p + 1) = src[p + 1] :: src.drop (p + 2) :=
        List.drop_eq_getElem_cons (by omega)
      have d2 : src.drop (p + 2) = src[p + 2] :: src.drop (p + 3) :=
        List.drop_eq_getElem_cons (by omega)
      have d3 : src.drop (p + 3) = src[p + 3] :: src.drop (p + 4) :=
        List.drop_eq_getElem_cons (by omega)
      rw [d0, List.take_succ_cons, d1, List.take_succ_cons, d2, List.take_succ_cons,
        d3, List.take_succ_cons, List.take_zero]
    rw [htake]
    have htb : Int.toBytes 4
        (BitVec.ofInt 32 (Int.ofBytes [src[p], src[p + 1], src[p + 2], src[p + 3]])).toInt =
        Int.toBytes 4 (Int.ofBytes [src[p], src[p + 1], src[p + 2], src[p + 3]]) := by
      rw [← Int.toBytes_emod,
        ← Int.toBytes_emod (x := Int.ofBytes [src[p], src[p + 1], src[p + 2], src[p + 3]])]
      congr 1
      simp only [Int.take, BitVec.toInt_eq_msb_cond]
      have hpos : (0 : Int) < 2 ^ 32 := by decide
      have hx : ((BitVec.ofInt 32 (Int.ofBytes
          [src[p], src[p + 1], src[p + 2], src[p + 3]])).toNat : Int) =
          (Int.ofBytes [src[p], src[p + 1], src[p + 2], src[p + 3]]) % (2 ^ 32 : Int) := by
        rw [BitVec.toNat_ofInt]
        exact Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt hpos))
      rw [hx]
      by_cases hmsb : (BitVec.ofInt 32 (Int.ofBytes
          [src[p], src[p + 1], src[p + 2], src[p + 3]])).msb = true
      · simp [hmsb]
      · simp [hmsb]
    rw [htb, Int.toBytes_ofBytes 4 _ (by simp)]
    simp
  have h1 := congrArg (fun x : BitVec 32 => Int.toBytes 4 x.toInt) heq
  rw [hbytesEq a ha, hbytesEq b hb] at h1
  simp only [List.cons.injEq] at h1
  rcases h1 with ⟨h0, h1', h2, h3, _⟩
  intro k hk
  rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega with rfl | rfl | rfl | rfl
  · simp [show a < src.length by omega, show b < src.length by omega, h0]
  · simp [show a + 1 < src.length by omega, show b + 1 < src.length by omega, h1']
  · simp [show a + 2 < src.length by omega, show b + 2 < src.length by omega, h2]
  · simp [show a + 3 < src.length by omega, show b + 3 < src.length by omega, h3]

private theorem lz4WriteExtLen_length (n : Nat) :
    (lz4WriteExtLen n).length = n / 255 + 1 := by
  unfold lz4WriteExtLen
  split
  · rw [List.length_singleton, Nat.div_eq_of_lt ‹_›]
  · rw [List.length_cons, lz4WriteExtLen_length (n - 255)]
    omega
termination_by n

private theorem lz4EncodeSeq_none_len (lits : List UInt8) :
    (lz4EncodeSeq lits none).length ≤ lits.length + lits.length / 255 + 2 := by
  simp only [lz4EncodeSeq, List.length_append, List.length_singleton]
  split
  · rw [lz4WriteExtLen_length]; omega
  · simp only [List.length_nil]; omega

private theorem lz4EncodeSeq_some_len (lits : List UInt8) (off m : Nat) :
    (lz4EncodeSeq lits (some (off, m))).length =
      1 + (if lits.length ≥ 15 then (lits.length - 15) / 255 + 1 else 0) + lits.length + 2 +
        (if m ≥ 19 then (m - 19) / 255 + 1 else 0) := by
  simp only [lz4EncodeSeq, List.length_append, List.length_cons, List.length_nil]
  split <;> split <;> simp [lz4WriteExtLen_length, show m - 4 - 15 = m - 19 by omega] <;> omega

private theorem lz4_ext_bound_step (anchor litLen m : Nat) (hm : 4 ≤ m) :
    anchor + anchor / 255 +
        (1 + (if 15 ≤ litLen then (litLen - 15) / 255 + 1 else 0) + litLen + 2 +
          (if 19 ≤ m then (m - 19) / 255 + 1 else 0)) ≤
      anchor + litLen + m + (anchor + litLen + m) / 255 := by
  split <;> split <;> omega

private theorem lz4_compress_work_carve {workPtr : BitVec 64} {wb : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hwLen : 16384 ≤ wb.length) (hwFit : wb.length ≤ 2 ^ 64)
    (hm : (bytes workPtr wb ⋆ R) m) :
    ∃ ws : List (BitVec 32), ws.length = 4096 ∧
      (array (t := i32) workPtr ws ⋆
        region (workPtr + 16384#64) (wb.length - 16384) ⋆ R) m := by
  have hreg : (region workPtr wb.length ⋆ R) m :=
    sep_mono (fun _ h => bytes_to_region h) hm
  obtain ⟨ws, hws, hm'⟩ :=
    region_carve_array32_frame (cnt := 4096) (by omega) hwFit hreg
  refine ⟨ws, hws, ?_⟩
  framecalc using hm'

private theorem lz4_compress_work_rejoin {workPtr : BitVec 64} {wLen : Nat}
    {ws : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hwLen : 16384 ≤ wLen) (hwFit : wLen ≤ 2 ^ 64) (hws : ws.length = 4096)
    (hm : (array (t := i32) workPtr ws ⋆
      region (workPtr + 16384#64) (wLen - 16384) ⋆ R) m) :
    ∃ wb' : List UInt8, wb'.length = wLen ∧ (bytes workPtr wb' ⋆ R) m := by
  have hm1 : ((region workPtr (4 * 4096) ⋆
      region (workPtr + BitVec.ofNat 64 (4 * 4096)) (wLen - 16384)) ⋆ R) m := by
    have ha : (array (t := i32) workPtr ws ⋆
        (region (workPtr + 16384#64) (wLen - 16384) ⋆ R)) m := by
      framecalc using hm
    rcases sep_iff.mp ha with ⟨ml, mr, hu, hd, hArr, hRest⟩
    have hR1 : region workPtr (4 * 4096) ml := array_i32_to_region_len hws (by omega) hArr
    have hmB := sep_iff.mpr ⟨ml, mr, hu, hd, hR1, hRest⟩
    framecalc using hmB
  rw [region_merge_of_sum rfl (by omega : 4 * 4096 + (wLen - 16384) = wLen) hwFit] at hm1
  rcases sep_iff.mp hm1 with ⟨ml, mr, hu, hd, hReg, hRest⟩
  obtain ⟨wb', hwbLen, hbytes⟩ := region_open workPtr wLen ml hReg
  exact ⟨wb', hwbLen, sep_iff.mpr ⟨ml, mr, hu, hd, hbytes, hRest⟩⟩

private theorem toBytes1_bv8 (v : BitVec 8) :
    Int.toBytes 1 v.toInt = [UInt8.ofNat v.toNat] := by
  decide +revert

private theorem take_add1_splice_comp (cur : List UInt8) (p : Nat) (b : UInt8)
    (hp : p < cur.length) :
    (cur.take p ++ [b] ++ cur.drop (p + 1)).take (p + 1) = cur.take p ++ [b] := by
  have hl : (cur.take p ++ [b]).length = p + 1 := by
    rw [List.length_append, List.length_take_of_le (Nat.le_of_lt hp), List.length_singleton]
  rw [List.take_append_of_le_length (Nat.le_of_eq hl.symm),
    List.take_of_length_le (Nat.le_of_eq hl)]

private theorem lz4_compress_final_facts {src dst : List UInt8}
    {srcLen dstCap anchor outPos : BitVec 64}
    (hsrcMax : srcLen.toNat ≤ 2113929216) (hsrcLe : srcLen.toNat ≤ src.length)
    (hdstCap : lz4MaxCompressedSize srcLen.toNat ≤ dstCap.toNat)
    (hdstLe : dstCap.toNat ≤ dst.length)
    (hancLe : anchor.toNat ≤ srcLen.toNat)
    (houtBound : outPos.toNat ≤ anchor.toNat + anchor.toNat / 255) :
    (src.drop anchor.toNat).take (srcLen - anchor).toNat =
      (src.take srcLen.toNat).drop anchor.toNat ∧
    outPos.toNat + (lz4EncodeSeq ((src.take srcLen.toNat).drop anchor.toNat) none).length ≤
      lz4MaxCompressedSize srcLen.toNat ∧
    outPos.toNat + (lz4EncodeSeq ((src.take srcLen.toNat).drop anchor.toNat) none).length ≤
      dst.length ∧
    outPos.toNat + (lz4EncodeSeq ((src.take srcLen.toNat).drop anchor.toNat) none).length <
      2 ^ 64 := by
  have htake : (src.drop anchor.toNat).take (srcLen - anchor).toNat =
      (src.take srcLen.toNat).drop anchor.toNat := by
    rw [List.drop_take]; congr 1
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hancLe)]
  have hremLen : ((src.take srcLen.toNat).drop anchor.toNat).length =
      srcLen.toNat - anchor.toNat := by
    rw [List.length_drop, List.length_take_of_le hsrcLe]
  have hseqLen := lz4EncodeSeq_none_len ((src.take srcLen.toNat).drop anchor.toNat)
  rw [hremLen] at hseqLen
  dsimp only [lz4MaxCompressedSize] at hdstCap ⊢
  refine ⟨htake, by omega, by omega, by omega⟩

private theorem lz4_ext_facts {src : List UInt8} {srcLen ip mref m : BitVec 64}
    {w : BitVec 32}
    (hsrcMax : srcLen.toNat ≤ 2113929216)
    (hsrcLe : srcLen.toNat ≤ src.length) (hmrefLt : mref.toNat < ip.toNat)
    (hmGe4 : 4 ≤ m.toNat) (hipmLe : ip.toNat + m.toNat ≤ srcLen.toNat)
    (hw : mref = BitVec.setWidth 64 w)
    (h1Lim : (ip + m).toNat < (2 ^ 64 - 5 + srcLen.toNat) % 2 ^ 64) :
    ip.toNat + m.toNat < srcLen.toNat - 5 ∧
    mref.toNat + m.toNat < src.length ∧
    ip.toNat + m.toNat < src.length ∧
    (BitVec.setWidth 64 w + m).toNat + 1 ≤ src.length := by
  have hipmLt : ip.toNat + m.toNat < srcLen.toNat - 5 := by
    have ha : (ip + m).toNat = ip.toNat + m.toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    omega
  have hmref32 : w.toNat < 2 ^ 32 := w.isLt
  have hbw : mref.toNat = w.toNat := by
    rw [hw, BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hload : (BitVec.setWidth 64 w + m).toNat + 1 ≤ src.length := by
    rw [BitVec.toNat_add, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt] <;> omega
  exact ⟨hipmLt, by omega, by omega, hload⟩

private theorem lz4_compress_ext_byte_extend {src : List UInt8}
    {srcLen mref ip m : BitVec 64} {w : BitVec 32} {ld1 ld2 : BitVec 8}
    (hmrefLt : mref.toNat < ip.toNat)
    (hmrefM : mref.toNat + m.toNat < src.length) (hipM : ip.toNat + m.toNat < src.length)
    (hipmLt : ip.toNat + m.toNat < srcLen.toNat - 5) (hw : mref = BitVec.setWidth 64 w)
    (hld1 : ld1 = BitVec.ofInt 8
      (Int.ofBytes ((src.drop (BitVec.setWidth 64 w + m).toNat).take 1)))
    (hld2 : ld2 = BitVec.ofInt 8 (Int.ofBytes ((src.drop (ip + m).toNat).take 1)))
    (heqB32 : BitVec.setWidth 32 ld1 = BitVec.setWidth 32 ld2)
    (hMatchK : ∀ k < m.toNat,
      (src.take srcLen.toNat)[mref.toNat + k]? = (src.take srcLen.toNat)[ip.toNat + k]?)
    {k : Nat} (hk : k < (m + 1).toNat) :
    (src.take srcLen.toNat)[mref.toNat + k]? = (src.take srcLen.toNat)[ip.toNat + k]? := by
  have hsrcLt : srcLen.toNat < 2 ^ 64 := srcLen.isLt
  have hm1 : (m + 1).toNat = m.toNat + 1 := by
    rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  rw [hm1] at hk
  by_cases hkm : k < m.toNat
  · exact hMatchK k hkm
  · have hkeq : k = m.toNat := by omega
    subst hkeq
    have htn := congrArg BitVec.toNat heqB32
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)),
      Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))] at htn
    have hb := congrArg UInt8.ofBitVec (BitVec.eq_of_toNat_eq htn)
    rw [hld1, hld2, ← hw] at hb
    have ha1 : (mref + m).toNat = mref.toNat + m.toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    have ha2 : (ip + m).toNat = ip.toNat + m.toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    rw [ha1, ha2, FC.ofInt_ofBytes_take1 src _ hmrefM, FC.ofInt_ofBytes_take1 src _ hipM] at hb
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega),
      List.getElem?_eq_getElem hmrefM, List.getElem?_eq_getElem hipM]
    exact congrArg some hb

private theorem lz4_compress_tok_byte (a b : Nat) (ha : a < 16) (hb : b < 16) :
    UInt8.ofBitVec (BitVec.setWidth 8
      ((BitVec.ofNat 64 a <<< 4) ||| BitVec.ofNat 64 b)) =
      UInt8.ofNat (a * 16 + b) := by
  have hd : ∀ x y : BitVec 4,
      UInt8.ofBitVec (BitVec.setWidth 8
        ((BitVec.setWidth 64 x <<< 4) ||| BitVec.setWidth 64 y)) =
        UInt8.ofNat (x.toNat * 16 + y.toNat) := by decide
  have h1 := hd (BitVec.ofNat 4 a) (BitVec.ofNat 4 b)
  have hx : BitVec.setWidth 64 (BitVec.ofNat 4 a) = BitVec.ofNat 64 a := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64)]
  have hy : BitVec.setWidth 64 (BitVec.ofNat 4 b) = BitVec.ofNat 64 b := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)]
  simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, hx, hy] using h1

private theorem lz4_compress_off_lo (off : BitVec 64) :
    UInt8.ofBitVec (BitVec.setWidth 8 (off &&& 255#64)) = UInt8.ofNat (off.toNat % 256) := by
  have hb : BitVec.setWidth 8 (off &&& 255#64) = BitVec.ofNat 8 (off.toNat % 256) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_and,
      show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp [Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 256))]
  exact congrArg UInt8.ofBitVec hb

private theorem lz4_compress_off_hi (off : BitVec 64) (hoff : off.toNat < 65536) :
    UInt8.ofBitVec (BitVec.setWidth 8 ((off >>> 8) &&& 255#64)) =
      UInt8.ofNat (off.toNat / 256) := by
  have hb : BitVec.setWidth 8 ((off >>> 8) &&& 255#64) =
      BitVec.ofNat 8 (off.toNat / 256) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    simp only [Nat.reducePow, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  exact congrArg UInt8.ofBitVec hb

private theorem toBytes1_eq_ofBitVec (v : BitVec 8) :
    Int.toBytes 1 v.toInt = [UInt8.ofBitVec v] := by
  rw [toBytes1_bv8]
  apply congrArg (fun x => [UInt8.ofBitVec x])
  apply BitVec.eq_of_toNat_eq
  simp

private theorem toBytes1_ofInt_ofBytes_take1 (src : List UInt8) (p : Nat) (hp : p < src.length) :
    Int.toBytes 1 (BitVec.ofInt 8 (Int.ofBytes ((src.drop p).take 1))).toInt =
      [src[p]'hp] := by
  rw [toBytes1_eq_ofBitVec, FC.ofInt_ofBytes_take1 src p hp]

private theorem lz4_compress_emit_bounds {dst : List UInt8}
    {srcLen dstCap anchor ip outPos m : BitVec 64}
    (hsrcMax : srcLen.toNat ≤ 2113929216)
    (hdstCap : lz4MaxCompressedSize srcLen.toNat ≤ dstCap.toNat)
    (hdstLe : dstCap.toNat ≤ dst.length) (hancIp : anchor.toNat ≤ ip.toNat)
    (hmGe4 : 4 ≤ m.toNat) (hipmLe : ip.toNat + m.toNat ≤ srcLen.toNat)
    (houtBound : outPos.toNat ≤ anchor.toNat + anchor.toNat / 255) :
    outPos.toNat +
        (1 + (if 15 ≤ ip.toNat - anchor.toNat then
                (lz4WriteExtLen (ip.toNat - anchor.toNat - 15)).length
              else 0) +
          (ip.toNat - anchor.toNat) + 2 +
          (if 19 ≤ m.toNat then (lz4WriteExtLen (m.toNat - 19)).length else 0)) ≤
      ip.toNat + m.toNat + (ip.toNat + m.toNat) / 255 ∧
    ip.toNat + m.toNat + (ip.toNat + m.toNat) / 255 + 16 ≤ dst.length ∧
    ip.toNat + m.toNat + (ip.toNat + m.toNat) / 255 + 16 < 2 ^ 64 := by
  have h1 := lz4_ext_bound_step anchor.toNat (ip.toNat - anchor.toNat) m.toNat hmGe4
  have hle : anchor.toNat + (ip.toNat - anchor.toNat) + m.toNat = ip.toNat + m.toNat := by omega
  rw [hle] at h1
  have hl1 :
      (if 15 ≤ ip.toNat - anchor.toNat then
          (lz4WriteExtLen (ip.toNat - anchor.toNat - 15)).length else 0) =
        if 15 ≤ ip.toNat - anchor.toNat then (ip.toNat - anchor.toNat - 15) / 255 + 1
        else 0 := by
    split <;> simp [lz4WriteExtLen_length]
  have hm1 : (if 19 ≤ m.toNat then (lz4WriteExtLen (m.toNat - 19)).length else 0) =
      if 19 ≤ m.toNat then (m.toNat - 19) / 255 + 1 else 0 := by
    split <;> simp [lz4WriteExtLen_length]
  rw [hl1, hm1]
  dsimp only [lz4MaxCompressedSize] at hdstCap
  refine ⟨by omega, by omega, by omega⟩

private theorem u8_tok_eq_or (a b : Nat) (ha : a < 16) (hb : b < 16) :
    UInt8.ofNat (a * 16 + b) = UInt8.ofNat ((a <<< 4) ||| b) := by
  have hd : ∀ x y : Fin 16,
      UInt8.ofNat (x.val * 16 + y.val) = UInt8.ofNat ((x.val <<< 4) ||| y.val) := by
    decide +revert
  exact hd ⟨a, ha⟩ ⟨b, hb⟩

private theorem take_add1_append_eq {α : Type _} (xs : List α) {i : Nat} (hi : i < xs.length) :
    xs.take i ++ [xs[i]'hi] = xs.take (i + 1) := by
  apply List.ext_getElem?
  intro j
  simp only [List.getElem?_append, List.length_take_of_le (Nat.le_of_lt hi),
    List.getElem?_take]
  by_cases hj : j < i
  · have hj1 : j < i + 1 := by omega
    simp [hj, hj1]
  · by_cases hji : j = i
    · subst hji
      simp [List.getElem?_eq_getElem hi]
    · have hj1 : ¬ j < i + 1 := by omega
      have hne : j - i ≠ 0 := by omega
      simp [hj, hj1, hne]

private theorem lz4CopyMatch_step_prefix {srcSlice : List UInt8} {ip off k n : Nat}
    (hoff1 : 1 ≤ off) (hoffLe : off ≤ ip) (hLe : ip + k + n ≤ srcSlice.length)
    (hMatch : ∀ j < k + n, srcSlice[(ip - off) + j]? = srcSlice[ip + j]?) :
    lz4CopyMatch (srcSlice.take (ip + k)) off n = srcSlice.take (ip + k + n) := by
  induction n generalizing k with
  | zero => simp [lz4CopyMatch]
  | succ n ih =>
    have hlt : ip + k < srcSlice.length := by omega
    have hprefLt : (ip - off) + k < srcSlice.length := by omega
    have hget : (srcSlice.take (ip + k)).getD ((srcSlice.take (ip + k)).length - off) 0 =
        srcSlice[ip + k]'hlt := by
      have hlen : (srcSlice.take (ip + k)).length = ip + k := List.length_take_of_le (by omega)
      have hidx : (srcSlice.take (ip + k)).length - off = (ip - off) + k := by omega
      have hm := hMatch k (by omega)
      rw [List.getElem?_eq_getElem hprefLt, List.getElem?_eq_getElem hlt] at hm
      have hEq : srcSlice[(ip - off) + k]'hprefLt = srcSlice[ip + k]'hlt := Option.some.inj hm
      rw [hidx]
      have hgd : (srcSlice.take (ip + k)).getD ((ip - off) + k) 0 =
          ((srcSlice.take (ip + k))[(ip - off) + k]?).getD 0 := List.getD_eq_getElem?_getD
      rw [hgd, List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hprefLt,
        Option.getD_some, hEq]
    dsimp only [lz4CopyMatch]
    rw [hget, take_add1_append_eq srcSlice hlt]
    have ih' := ih (k := k + 1) (by omega) (fun j hj => hMatch j (by omega))
    rw [show ip + (k + 1) = ip + k + 1 by omega, show ip + k + 1 + n = ip + k + (n + 1) by omega]
      at ih'
    exact ih'

private theorem lz4_compress_emit_encodes {srcSlice dstCur dst5 encTail : List UInt8}
    {anchor ip outPos m off op5 : BitVec 64}
    (hsrcLe : ip.toNat + m.toNat ≤ srcSlice.length) (hancIp : anchor.toNat ≤ ip.toNat)
    (hmGe4 : 4 ≤ m.toNat) (hoffLt : 1 ≤ off.toNat) (hoffHi : off.toNat < 65536)
    (hmrefEq : off.toNat ≤ ip.toNat)
    (hMatch : ∀ k < m.toNat, srcSlice[(ip.toNat - off.toNat) + k]? = srcSlice[ip.toNat + k]?)
    (hEncInv : ∀ t : List UInt8,
      Lz4Encodes (srcSlice.take anchor.toNat) (srcSlice.drop anchor.toNat) t →
      Lz4Encodes [] srcSlice (dstCur.take outPos.toNat ++ t))
    (hEncTail : Lz4Encodes (srcSlice.take (ip.toNat + m.toNat))
      (srcSlice.drop (ip.toNat + m.toNat)) encTail)
    (hdstEq : dst5.take op5.toNat =
      dstCur.take outPos.toNat ++ lz4EncodeSeq
        ((srcSlice.drop anchor.toNat).take (ip.toNat - anchor.toNat)) (some (off.toNat, m.toNat))) :
    Lz4Encodes [] srcSlice (dst5.take op5.toNat ++ encTail) := by
  rw [hdstEq, List.append_assoc]
  apply hEncInv
  let acc := srcSlice.take anchor.toNat
  let lits := (srcSlice.drop anchor.toNat).take (ip.toNat - anchor.toNat)
  let mb := (srcSlice.drop ip.toNat).take m.toNat
  let rem := srcSlice.drop (ip.toNat + m.toNat)
  have hPref : acc ++ lits = srcSlice.take ip.toNat := by
    have hL : (srcSlice.take ip.toNat).drop anchor.toNat = lits := by
      dsimp only [lits]; rw [List.drop_take]
    have hA : (srcSlice.take ip.toNat).take anchor.toNat = acc := by
      dsimp only [acc]; rw [List.take_take, Nat.min_eq_left hancIp]
    rw [← hA, ← hL, List.take_append_drop]
  have hPrefM : acc ++ lits ++ mb = srcSlice.take (ip.toNat + m.toNat) := by
    rw [hPref]
    have hM : (srcSlice.take (ip.toNat + m.toNat)).drop ip.toNat = mb := by
      dsimp only [mb]; rw [List.drop_take, Nat.add_sub_cancel_left]
    have hI : (srcSlice.take (ip.toNat + m.toNat)).take ip.toNat = srcSlice.take ip.toNat := by
      rw [List.take_take, Nat.min_eq_left (Nat.le_add_right _ _)]
    rw [← hI, ← hM, List.take_append_drop]
  have hDrop : lits ++ mb ++ rem = srcSlice.drop anchor.toNat := by
    have hmbRem : mb ++ rem = srcSlice.drop ip.toNat := by
      dsimp only [mb, rem]
      conv => rhs; rw [← List.take_append_drop m.toNat (srcSlice.drop ip.toNat), List.drop_drop]
    rw [List.append_assoc, hmbRem]
    dsimp only [lits]
    conv =>
      rhs; rw [← List.take_append_drop (ip.toNat - anchor.toNat) (srcSlice.drop anchor.toNat),
        List.drop_drop, show anchor.toNat + (ip.toNat - anchor.toNat) = ip.toNat by omega]
  have hoffLen : off.toNat ≤ (acc ++ lits).length := by
    rw [hPref, List.length_take_of_le (by omega)]; exact hmrefEq
  have hmbLen : mb.length = m.toNat := by
    dsimp only [mb]; rw [List.length_take_of_le]; rw [List.length_drop]; omega
  have hcopy : lz4CopyMatch (acc ++ lits) off.toNat m.toNat = acc ++ lits ++ mb := by
    rw [hPrefM, hPref]
    simpa [Nat.add_zero] using
      lz4CopyMatch_step_prefix hoffLt hmrefEq hsrcLe (k := 0) (n := m.toNat) (by simpa using hMatch)
  have hStep := Lz4Encodes.step hoffLt hoffLen hoffHi hmGe4 hmbLen hcopy
    (by simpa [hPrefM, rem] using hEncTail)
  rwa [hDrop] at hStep

private def lz4MatchCandPred (src : List UInt8) (ip mref : BitVec 64) (vip : BitVec 32)
    (mrefExpr : Mem 64) (v : BitVec 64) (m : Mem 64) : Prop :=
  m = mrefExpr ∧ (v ≠ 0#64 → mref.toNat < ip.toNat ∧ ip.toNat - mref.toNat < 65536 ∧
    BitVec.ofInt 32 (Int.ofBytes ((src.drop mref.toNat).take 4)) = vip)

private def lz4MatchExtPred (srcSlice : List UInt8) (srcLen ip mref : BitVec 64)
    (mrefExpr : Mem 64) (m0 m' c' : BitVec 64) (ml : Mem 64) : Prop :=
  ml = mrefExpr ∧ 4 ≤ m'.toNat ∧ ip.toNat + m'.toNat ≤ srcLen.toNat ∧
    (∀ k < m'.toNat, srcSlice[mref.toNat + k]? = srcSlice[ip.toNat + k]?) ∧
    (srcLen.toNat - 5 - (ip.toNat + m'.toNat) + (if c' = 0#64 then 0 else 1) <
      srcLen.toNat - 5 - (ip.toNat + m0.toNat) + 1)

private def lz4WriteExtJoinPred (srcPtr dstPtr workPtr : BitVec 64) (wbLen : Nat)
    (src : List UInt8) (dstLen : Nat) (pk1 : List (BitVec 32)) (R : Mem 64 → Prop)
    (outStart : Nat) (basePref extBytes : List UInt8)
    (opNext : BitVec 64) (mNext : Mem 64) : Prop :=
  ∃ dst2 : List UInt8,
    dst2.length = dstLen ∧ opNext.toNat = outStart + extBytes.length ∧
    dst2.take opNext.toNat = basePref ++ extBytes ∧
    (bytes srcPtr src ⋆ bytes dstPtr dst2 ⋆ array (t := i32) workPtr pk1 ⋆
      region (workPtr + 16384#64) (wbLen - 16384) ⋆ R) mNext

private theorem lz4_lit_copy_pref_comp {src cur dst : List UInt8}
    {anc li outP : Nat} {b : UInt8}
    (hlen : cur.length = dst.length) (hp : outP + li < dst.length)
    (hsrcLt : anc + li < src.length)
    (hanc : anc + li < dst.length ∨ True)
    (hpref : cur.take (outP + li) = dst.take outP ++ (src.drop anc).take li)
    (hb : b = src[anc + li]'hsrcLt) :
    (cur.take (outP + li) ++ [b] ++ cur.drop (outP + li + 1)).take (outP + li + 1) =
      dst.take outP ++ (src.drop anc).take (li + 1) := by
  have _ := hanc
  rw [take_add1_splice_comp cur (outP + li) b (by omega), hpref, hb,
    List.take_succ_eq_append_getElem (by simp; omega), List.getElem_drop,
    ← List.append_assoc]

private theorem lz4_compress_final_bounds
    {src : List UInt8} {srcLen dstCap anchor outPos : BitVec 64}
    (hsrcLe : srcLen.toNat ≤ src.length)
    (hdstCap : lz4MaxCompressedSize srcLen.toNat ≤ dstCap.toNat)
    (hanc : anchor.toNat ≤ srcLen.toNat)
    (hout : outPos.toNat ≤ anchor.toNat + anchor.toNat / 255) :
    let srcSlice := src.take srcLen.toNat
    (src.drop anchor.toNat).take (srcLen - anchor).toNat = srcSlice.drop anchor.toNat ∧
      outPos.toNat + (lz4EncodeSeq ((src.drop anchor.toNat).take (srcLen - anchor).toNat)
        none).length ≤ dstCap.toNat ∧
      outPos.toNat + (lz4EncodeSeq ((src.drop anchor.toNat).take (srcLen - anchor).toNat)
        none).length < 2 ^ 64 := by
  intro srcSlice
  have hsub : (srcLen - anchor).toNat = srcLen.toNat - anchor.toNat :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr hanc)
  have htakeEq : (src.drop anchor.toNat).take (srcLen - anchor).toNat =
      srcSlice.drop anchor.toNat := by
    dsimp only [srcSlice]; rw [List.drop_take, hsub]
  have hremLen : (srcSlice.drop anchor.toNat).length = srcLen.toNat - anchor.toNat := by
    dsimp only [srcSlice]; rw [List.length_drop, List.length_take_of_le hsrcLe]
  have hseqLen := lz4EncodeSeq_none_len (srcSlice.drop anchor.toNat)
  rw [hremLen] at hseqLen
  dsimp only [lz4MaxCompressedSize] at hdstCap
  have hdivLe : anchor.toNat / 255 + (srcLen.toNat - anchor.toNat) / 255 ≤
      srcLen.toNat / 255 := by omega
  have hd64 := dstCap.isLt
  rw [htakeEq]
  exact ⟨rfl, by omega, by omega⟩

private abbrev EmitBlock : List Ty → Type := fun ts => Tup Val ts → Mem 64 → Prop

private abbrev mkBin (c : OpCode [i64, i64] [i64]) (a b : Arg Val i64)
    (k : Tup Val [i64] → Expr Val EmitBlock [i64]) : Expr Val EmitBlock [i64] :=
  .let_ { sig := [i64, i64], code := c, args := (a, b, ()) } k

private abbrev mkCmp (op : CmpOp) (a b : Arg Val i64)
    (k : Tup Val [Ty.bool] → Expr Val EmitBlock [i64]) : Expr Val EmitBlock [i64] :=
  .let_ { sig := [i64, i64], code := OpCode.cmp op i64 Ty.bool (by decide), args := (a, b, ()) } k

private abbrev mkTrunc (a : Arg Val i64)
    (k : Tup Val [Ty.bits 8] → Expr Val EmitBlock [i64]) : Expr Val EmitBlock [i64] :=
  .let_ { sig := [i64], code := OpCode.trunc 64 8, args := (a, ()) } k

private def lz4CompressEmitExpr (srcPtr dstPtr anchor ip outPos m litLen off : BitVec 64)
    (JsNext : EmitBlock [i64, i64, i64]) : Expr Val EmitBlock [i64] :=
  .group
    (fun _Js =>
      .cons
        (fun (p : Tup Val [i64]) =>
          mkBin (OpCode.sub i64) (Arg.var m) (Arg.imm 4) fun p_1 =>
          .group
            (fun _Js2 =>
              .cons
                (fun (p_2 : Tup Val [i64]) =>
                  mkBin (OpCode.add i64) (Arg.var dstPtr) (Arg.var outPos) fun p_3 =>
                  mkBin (OpCode.shl i64) (Arg.var p.fst) (Arg.imm 4) fun p =>
                  mkBin (OpCode.or i64) (Arg.var p.fst) (Arg.var p_2.fst) fun p =>
                  mkTrunc (Arg.var p.fst) fun p =>
                  .store (Arg.var p.fst) (Arg.var p_3.fst)
                    (mkBin (OpCode.add i64) (Arg.var outPos) (Arg.imm 1) fun p =>
                    .group
                      (fun _Js3 =>
                        .cons
                          (fun (p : Tup Val [i64]) =>
                            .group
                              (fun Js4 =>
                                .cons
                                  (fun (p_4 : Tup Val [i64]) =>
                                    mkCmp .ult (Arg.var p_4.fst) (Arg.var litLen) fun p_5 =>
                                    .jnz (Arg.var p_5.fst)
                                      (mkBin (OpCode.add i64) (Arg.var p.fst) (Arg.var p_4.fst)
                                          fun p =>
                                        mkBin (OpCode.add i64) (Arg.var dstPtr)
                                          (Arg.var p.fst) fun p =>
                                        mkBin (OpCode.add i64) (Arg.var anchor)
                                          (Arg.var p_4.fst) fun p_6 =>
                                        mkBin (OpCode.add i64) (Arg.var srcPtr)
                                          (Arg.var p_6.fst) fun p_7 =>
                                        .load (.bits 8) (Arg.var p_7.fst) fun ld =>
                                        .store (Arg.var ld) (Arg.var p.fst)
                                          (mkBin (OpCode.add i64) (Arg.var p_4.fst)
                                            (Arg.imm 1) fun p =>
                                          .jump Js4.fst (Arg.var p.fst, ())))
                                        (mkBin (OpCode.add i64) (Arg.var p.fst)
                                          (Arg.var litLen) fun p =>
                                        mkBin (OpCode.add i64) (Arg.var dstPtr)
                                          (Arg.var p.fst) fun p_6 =>
                                        mkBin (OpCode.and i64) (Arg.var off) (Arg.imm 255)
                                          fun p_7 =>
                                        mkTrunc (Arg.var p_7.fst) fun p_8 =>
                                        .store (Arg.var p_8.fst) (Arg.var p_6.fst)
                                          (mkBin (OpCode.add i64) (Arg.var p.fst)
                                            (Arg.imm 1) fun p_9 =>
                                          mkBin (OpCode.add i64) (Arg.var dstPtr)
                                            (Arg.var p_9.fst) fun p_10 =>
                                          mkBin (OpCode.lshr i64) (Arg.var off)
                                            (Arg.imm 8) fun p_11 =>
                                          mkBin (OpCode.and i64) (Arg.var p_11.fst) (Arg.imm 255)
                                            fun p_12 =>
                                          mkTrunc (Arg.var p_12.fst) fun p_13 =>
                                          .store (Arg.var p_13.fst) (Arg.var p_10.fst)
                                            (mkBin (OpCode.add i64) (Arg.var p.fst)
                                              (Arg.imm 2) fun p =>
                                            .group
                                              (fun _Js5 =>
                                                .cons
                                                  (fun (p : Tup Val [i64]) =>
                                                    mkBin (OpCode.add i64) (Arg.var ip) (Arg.var m)
                                                      fun p_14 =>
                                                    .jump JsNext
                                                      (Arg.var p_14.fst, Arg.var p_14.fst,
                                                        Arg.var p.fst, ()))
                                                  .nil)
                                              fun Js5 =>
                                              mkCmp .uge (Arg.var p_1.fst) (Arg.imm 15) fun p_14 =>
                                              .jnz (Arg.var p_14.fst)
                                                (mkBin (OpCode.sub i64) (Arg.var p_1.fst)
                                                  (Arg.imm 15) fun p_15 =>
                                                .call (as := [i64, i64, i64]) (bs := [i64])
                                                  "lz4_write_ext"
                                                  (Arg.var dstPtr, Arg.var p.fst,
                                                    Arg.var p_15.fst, ())
                                                  fun (p : Tup Val [i64]) =>
                                                .jump Js5.fst (Arg.var p.fst, ()))
                                                (.jump Js5.fst (Arg.var p.fst, ()))))))
                                  .nil)
                              fun Js4 => .jump Js4.fst (Arg.imm 0, ()))
                          .nil)
                      fun Js3 =>
                      mkCmp .uge (Arg.var litLen) (Arg.imm 15) fun p_4 =>
                      .jnz (Arg.var p_4.fst)
                        (mkBin (OpCode.sub i64) (Arg.var litLen) (Arg.imm 15) fun p_5 =>
                        .call (as := [i64, i64, i64]) (bs := [i64]) "lz4_write_ext"
                          (Arg.var dstPtr, Arg.var p.fst, Arg.var p_5.fst, ())
                          fun (p : Tup Val [i64]) =>
                        .jump Js3.fst (Arg.var p.fst, ()))
                        (.jump Js3.fst (Arg.var p.fst, ()))))
                .nil)
            fun Js2 =>
            mkCmp .uge (Arg.var p_1.fst) (Arg.imm 15) fun p =>
            .jnz (Arg.var p.fst) (.jump Js2.fst (Arg.imm 15, ()))
              (.jump Js2.fst (Arg.var p_1.fst, ())))
        .nil)
    fun Js =>
    mkCmp .uge (Arg.var litLen) (Arg.imm 15) fun p =>
    .jnz (Arg.var p.fst) (.jump Js.fst (Arg.imm 15, ())) (.jump Js.fst (Arg.var litLen, ()))

private theorem lz4_compress_emit_wp {Γ : Env}
    {Q : Tup Val [i64] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    (hWriteExt : Env.Has Γ "lz4_write_ext" lz4WriteExtSpec)
    {JsNext : Tup Val [i64, i64, i64] → Mem 64 → Prop}
    {srcPtr srcLen dstPtr dstCap workPtr anchor ip outPos m mref : BitVec 64}
    {src dstCur : List UInt8} {dstLen wbLen : Nat} {pk1 : List (BitVec 32)}
    {R : Mem 64 → Prop} {mem : Mem 64}
    (hsrcMax : srcLen.toNat ≤ 2113929216) (hsrcLe : srcLen.toNat ≤ src.length)
    (hsrcFit : src.length ≤ 2 ^ 64)
    (hdstCap : lz4MaxCompressedSize srcLen.toNat ≤ dstCap.toNat)
    (hdstLe : dstCap.toNat ≤ dstLen) (hdstCurLen : dstCur.length = dstLen)
    (hdstFit : dstLen ≤ 2 ^ 64)
    (hancIp : anchor.toNat ≤ ip.toNat) (hmGe4 : 4 ≤ m.toNat)
    (hipmLe : ip.toNat + m.toNat ≤ srcLen.toNat)
    (houtBound : outPos.toNat ≤ anchor.toNat + anchor.toNat / 255)
    (hmrefLt : mref.toNat < ip.toNat) (hmref65 : ip.toNat - mref.toNat < 65536)
    (hMatchK : ∀ k < m.toNat,
      (src.take srcLen.toNat)[mref.toNat + k]? = (src.take srcLen.toNat)[ip.toNat + k]?)
    (hEncInv : ∀ t : List UInt8,
      Lz4Encodes ((src.take srcLen.toNat).take anchor.toNat)
        ((src.take srcLen.toNat).drop anchor.toNat) t →
      Lz4Encodes [] (src.take srcLen.toNat) (dstCur.take outPos.toNat ++ t))
    (hm : (bytes srcPtr src ⋆ bytes dstPtr dstCur ⋆ array (t := i32) workPtr pk1 ⋆
      region (workPtr + 16384#64) (wbLen - 16384) ⋆ R) mem)
    (hNext : ∀ dst5 : List UInt8, ∀ m5 : Mem 64, ∀ op5 : BitVec 64,
      dst5.length = dstLen →
      (ip + m).toNat ≤ srcLen.toNat →
      op5.toNat ≤ (ip + m).toNat + (ip + m).toNat / 255 →
      (∀ encTail : List UInt8,
        Lz4Encodes ((src.take srcLen.toNat).take (ip + m).toNat)
          ((src.take srcLen.toNat).drop (ip + m).toNat) encTail →
        Lz4Encodes [] (src.take srcLen.toNat) (dst5.take op5.toNat ++ encTail)) →
      (bytes srcPtr src ⋆ bytes dstPtr dst5 ⋆ array (t := i32) workPtr pk1 ⋆
        region (workPtr + 16384#64) (wbLen - 16384) ⋆ R) m5 →
      JsNext (ip + m, ip + m, op5, ()) m5) :
    wp Γ Q X
      (lz4CompressEmitExpr srcPtr dstPtr anchor ip outPos m (ip - anchor) (ip - mref) JsNext)
      mem := by
  let srcSlice := src.take srcLen.toNat
  let off : BitVec 64 := ip - mref
  let litLen : BitVec 64 := ip - anchor
  let mlAdj : BitVec 64 := m - 4
  have hlitLen : litLen.toNat = ip.toNat - anchor.toNat := by
    dsimp only [litLen]; rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hancIp)]
  have h4 : BitVec.toNat (4 : BitVec 64) = 4 := rfl
  have hmlAdj : mlAdj.toNat = m.toNat - 4 := by
    dsimp only [mlAdj]
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [h4]; exact hmGe4)), h4]
  have hoffNat : off.toNat = ip.toNat - mref.toNat := by
    dsimp only [off]; rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_of_lt hmrefLt))]
  obtain ⟨hbOut, hbDst, hb64⟩ :=
    lz4_compress_emit_bounds hsrcMax hdstCap (by rw [hdstCurLen]; exact hdstLe)
      hancIp hmGe4 hipmLe houtBound
  let litBase : BitVec 64 := if litLen.toNat < 15 then litLen else 15#64
  let mlBase : BitVec 64 := if mlAdj.toNat < 15 then mlAdj else 15#64
  have h15bv : (15 : BitVec 64).toNat = 15 := rfl
  have hancLt64 : anchor.toNat < 2 ^ 64 := anchor.isLt
  have hipLt64 : ip.toNat < 2 ^ 64 := ip.isLt
  have hsrcLt64 : src.length ≤ 2 ^ 64 := hsrcFit
  have hdstLen64 : dstLen ≤ 2 ^ 64 := hdstFit
  dsimp only [lz4CompressEmitExpr, mkBin, mkCmp, mkTrunc]
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := [i64]) (fun (lb, ()) ml => ml = mem ∧ lb = litBase)
        (fun _JsLb (lb, ()) ml ⟨hmlLb, hlb⟩ => ?_)
        (fun JsLb hJsLb => by
          sym =>
            fsteps_nogrp
            · tactic =>
                rw [h15bv] at hc
                have hge : 15 ≤ litLen.toNat := by omega
                exact ⟨rfl, by dsimp only [litBase]; rw [ite_eq_right (by omega)]; rfl⟩
            · tactic =>
                rw [h15bv] at hc
                have hlt : litLen.toNat < 15 := by omega
                exact ⟨rfl, by dsimp only [litBase]; rw [ite_eq_left (by omega)]⟩)
    · tactic =>
        rw [hmlLb]; subst hlb; simp only [Blocks.get]
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join_group (ts := [i64]) (fun (mb, ()) ml => ml = mem ∧ mb = mlBase)
              (fun _JsMb (mb, ()) ml ⟨hmlMb, hmb⟩ => ?_)
              (fun JsMb hJsMb => by
                sym =>
                  fsteps_nogrp
                  · tactic =>
                      rw [h15bv] at hc
                      have hge : 15 ≤ mlAdj.toNat := by omega
                      exact ⟨rfl, by dsimp only [mlBase]; rw [ite_eq_right (by omega)]; rfl⟩
                  · tactic =>
                      rw [h15bv] at hc
                      have hlt : mlAdj.toNat < 15 := by omega
                      exact ⟨rfl, by dsimp only [mlBase]; rw [ite_eq_left (by omega)]⟩)
          · tactic =>
              rw [hmlMb]; subst hmb; simp only [Blocks.get]
              have htokBound : outPos.toNat + 1 ≤ dstCur.length := by omega
              let tokByte :=
                UInt8.ofNat ((min litLen.toNat 15) * 16 + min (m.toNat - 4) 15)
              let litExtBytes :=
                if 15 ≤ litLen.toNat then lz4WriteExtLen (litLen.toNat - 15) else []
              let mlExtBytes :=
                if 15 ≤ mlAdj.toNat then lz4WriteExtLen (mlAdj.toNat - 15) else []
              have hlitExtLen : litExtBytes.length =
                  if 15 ≤ ip.toNat - anchor.toNat then
                    (lz4WriteExtLen (ip.toNat - anchor.toNat - 15)).length else 0 := by
                dsimp only [litExtBytes]; rw [hlitLen]; split <;> simp
              have hmlExtLen : mlExtBytes.length =
                  if 19 ≤ m.toNat then (lz4WriteExtLen (m.toNat - 19)).length else 0 := by
                dsimp only [mlExtBytes]; rw [hmlAdj]
                by_cases hm19 : 19 ≤ m.toNat
                · have hm15 : 15 ≤ m.toNat - 4 := by omega
                  simp [hm19, hm15, show m.toNat - 4 - 15 = m.toNat - 19 by omega]
                · have hm15 : ¬ (15 ≤ m.toNat - 4) := by omega
                  simp [hm19, hm15]
              sym =>
                fsteps_nogrp
                ftactic =>
                  rename_i pkTok pkTokH hpkTokLen hmTok
                  have hop1 : (outPos + 1).toNat = outPos.toNat + 1 := by
                    rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                      Nat.mod_eq_of_lt (by omega)]
                  have hpkTokTake :
                      pkTok.take (outPos.toNat + 1) = dstCur.take outPos.toNat ++ [tokByte] := by
                    rw [pkTokH, toBytes1_eq_ofBitVec]
                    have htb := lz4_compress_tok_byte (min litLen.toNat 15) (min (m.toNat - 4) 15)
                      (Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by decide))
                      (Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by decide))
                    have ha : litBase = BitVec.ofNat 64 (min litLen.toNat 15) := by
                      apply BitVec.eq_of_toNat_eq; dsimp only [litBase]
                      have h15 : (15#64 : BitVec 64).toNat = 15 := rfl
                      split <;> simp [BitVec.toNat_ofNat, h15] <;> omega
                    have hb : mlBase = BitVec.ofNat 64 (min (m.toNat - 4) 15) := by
                      apply BitVec.eq_of_toNat_eq; dsimp only [mlBase]
                      have h15 : (15#64 : BitVec 64).toNat = 15 := rfl
                      split <;> simp [BitVec.toNat_ofNat, h15] <;> omega
                    rw [ha, hb, htb]
                    exact take_add1_splice_comp dstCur outPos.toNat tokByte (by omega)
                  refine wp_join_group (ts := [i64])
                    (fun (op, ()) m =>
                      lz4WriteExtJoinPred srcPtr dstPtr workPtr wbLen src dstLen pk1 R
                        (outPos.toNat + 1) (dstCur.take outPos.toNat ++ [tokByte]) litExtBytes
                        op m)
                    (fun _JsL (op2, ()) ml2 ⟨dst2, hdst2Len, hop2, hdst2Take, hm2'⟩ => ?_)
                    (fun JsL hJsL => by
                      sym =>
                        fsteps_nogrp
                        · tactic =>
                            have hge15 : 15 ≤ litLen.toNat := by
                              rw [h15bv] at hc; rw [hlitLen]; omega
                            fcall hWriteExt
                            sym =>
                              fsteps
                              tactic =>
                                rename_i dst2 m2' hlen2 htake2
                                have hsub15 : (litLen - 15).toNat = litLen.toNat - 15 := by
                                  rw [BitVec.toNat_sub_of_le (x := litLen) (y := 15)
                                    (BitVec.le_def.mpr (by rw [h15bv]; exact hge15)), h15bv]
                                have hextEq :
                                    litExtBytes = lz4WriteExtLen (ip - anchor - 15).toNat := by
                                  dsimp only [litExtBytes]
                                  change (if 15 ≤ litLen.toNat then
                                    lz4WriteExtLen (litLen.toNat - 15) else []) =
                                    lz4WriteExtLen (litLen - 15).toNat
                                  rw [ite_eq_left hge15, hsub15]
                                have hlLenEq :
                                    (lz4WriteExtLen (ip - anchor - 15).toNat).length =
                                      litExtBytes.length :=
                                  congrArg List.length hextEq.symm
                                have hbOutL := hbOut
                                rw [← hlitExtLen, ← hmlExtLen] at hbOutL
                                refine ⟨dst2, by rw [hlen2, hpkTokLen, hdstCurLen], ?_, ?_,
                                  by framecalc using hm⟩
                                · rw [hextEq, BitVec.toNat_add, BitVec.toNat_ofNat, hop1,
                                    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                                · rw [hextEq, BitVec.toNat_add, BitVec.toNat_ofNat, hop1,
                                    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                                    ← hpkTokTake, ← hop1, htake2]
                        · tactic =>
                            rw [h15bv] at hc
                            have hlt15 : litLen.toNat < 15 := by rw [hlitLen]; omega
                            have hextNil : litExtBytes = [] := by
                              dsimp only [litExtBytes]; exact ite_eq_right (by omega)
                            refine ⟨pkTok, by rw [hpkTokLen, hdstCurLen],
                              by rw [hop1, hextNil, List.length_nil, Nat.add_zero],
                              by rw [hop1, hextNil, List.append_nil, hpkTokTake],
                              by framecalc using hmTok⟩)
                · tactic =>
                    simp only [Blocks.get]
                    sym =>
                      ftactic =>
                        refine wp_loop_inv (ts := [i64])
                          (fun (li, ()) mlL =>
                            ∃ dstL : List UInt8,
                              dstL.length = dstLen ∧ li.toNat ≤ litLen.toNat ∧
                              dstL.take (op2.toNat + li.toNat) =
                                dst2.take op2.toNat ++ (src.drop anchor.toNat).take li.toNat ∧
                              (bytes srcPtr src ⋆ bytes dstPtr dstL ⋆ array (t := i32) workPtr pk1 ⋆
                                region (workPtr + 16384#64) (wbLen - 16384) ⋆ R) mlL)
                          (fun (li, ()) _ => litLen.toNat - li.toNat)
                          (fun Jlit hJlit => ?_)
                          (fun Jlit (li, ()) mlL hiLit ihLit => ?_)
                        · sym =>
                            fsteps
                            tactic => exact ⟨dst2, hdst2Len, Nat.zero_le _, by simp, hm2'⟩
                        · rcases hiLit with ⟨dstL, hdstLLen, hliLe, hdstLPref, hmL⟩
                          sym =>
                            fsteps_nogrp
                            · tactic =>
                                have hlilt : li.toNat < litLen.toNat := by rw [hlitLen]; omega
                                have hdstLLt64 : dstL.length ≤ 2 ^ 64 := by omega
                                have hsrcL : (anchor + li).toNat + 1 ≤ src.length := by
                                  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
                                have hdstL : (op2 + li).toNat + 1 ≤ dstL.length := by
                                  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
                                have hli1 : (li + 1).toNat = li.toNat + 1 := by
                                  rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                                    Nat.mod_eq_of_lt (by omega)]
                                omega
                            · tactic =>
                                rename_i ldL _mL' dstL' hdstL' hlenL' hmL'
                                have hlilt : li.toNat < litLen.toNat := by rw [hlitLen]; omega
                                have hdstLLt64 : dstL.length ≤ 2 ^ 64 := by omega
                                have hli1 : (li + 1).toNat = li.toNat + 1 := by
                                  rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                                    Nat.mod_eq_of_lt (by omega)]
                                have haL : (anchor + li).toNat = anchor.toNat + li.toNat := by
                                  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
                                have hoL : (op2 + li).toNat = op2.toNat + li.toNat := by
                                  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
                                refine ⟨dstL', by rw [hlenL', hdstLLen], by omega, ?_,
                                  by framecalc using hmL'⟩
                                rw [hli1, hdstL', hoL]
                                dsimp only [ldL]
                                rw [haL, toBytes1_ofInt_ofBytes_take1 src
                                  (anchor.toNat + li.toNat) (by omega)]
                                exact lz4_lit_copy_pref_comp (hdstLLen.trans hdst2Len.symm)
                                  (by omega) (by omega) (Or.inr True.intro) hdstLPref rfl
                            · tactic =>
                                have hdstLLt64 : dstL.length ≤ 2 ^ 64 := by omega
                                have hlieq : li.toNat = litLen.toNat := by
                                  rw [hlitLen] at *; omega
                                have hop3 : (op2 + litLen).toNat = op2.toNat + litLen.toNat := by
                                  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
                                have hoff0 : (op2 + litLen).toNat + 1 ≤ dstL.length := by omega
                                have hoff1 : ((op2 + litLen) + 1).toNat + 1 ≤ dstL.length := by
                                  rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                                    Nat.mod_eq_of_lt (by omega)]
                                  omega
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    rename_i pkO0 pkO0H hpkO0Len hmO0 _mO1 pkO1 pkO1H hpkO1Len hmO1
                                    have hpkO0Lt64 : pkO0.length ≤ 2 ^ 64 := by rw [hpkO0Len]; omega
                                    have hop4 :
                                        ((op2 + litLen) + 2).toNat =
                                          op2.toNat + litLen.toNat + 2 := by
                                      rw [BitVec.toNat_add, show (2 : BitVec 64).toNat = 2 from rfl,
                                        Nat.mod_eq_of_lt (by omega)]
                                      omega
                                    have hpkO1Take :
                                        pkO1.take (op2.toNat + litLen.toNat + 2) =
                                          dstL.take (op2.toNat + litLen.toNat) ++
                                            [UInt8.ofNat (off.toNat % 256),
                                             UInt8.ofNat (off.toNat / 256)] := by
                                      have ht0 := take_add1_splice_comp dstL (op2 + litLen).toNat
                                        (UInt8.ofNat (off.toNat % 256)) (by omega)
                                      have hp0 : pkO0.take ((op2 + litLen).toNat + 1) =
                                          dstL.take (op2 + litLen).toNat ++
                                            [UInt8.ofNat (off.toNat % 256)] := by
                                        rw [pkO0H, toBytes1_eq_ofBitVec, lz4_compress_off_lo]
                                        exact ht0
                                      have hop21 :
                                          ((op2 + litLen) + 1).toNat =
                                            (op2 + litLen).toNat + 1 := by
                                        rw [BitVec.toNat_add,
                                          show (1 : BitVec 64).toNat = 1 from rfl,
                                          Nat.mod_eq_of_lt (by omega)]
                                      have ht1 :=
                                        take_add1_splice_comp pkO0 ((op2 + litLen) + 1).toNat
                                          (UInt8.ofNat (off.toNat / 256)) (by rw [hpkO0Len]; omega)
                                      have hbvLt : (ip - mref).toNat < 65536 := by
                                        change off.toNat < 65536; rw [hoffNat]; exact hmref65
                                      have hp1 : pkO1.take (((op2 + litLen) + 1).toNat + 1) =
                                          pkO0.take ((op2 + litLen) + 1).toNat ++
                                            [UInt8.ofNat (off.toNat / 256)] := by
                                        rw [pkO1H, toBytes1_eq_ofBitVec,
                                          lz4_compress_off_hi _ hbvLt]
                                        exact ht1
                                      rw [hop21] at hp1
                                      rw [← hop3,
                                        show (op2 + litLen).toNat + 2 = (op2 + litLen).toNat + 1 + 1
                                          by omega, hp1, hp0, List.append_assoc]
                                      rfl
                                    refine wp_join_group (ts := [i64])
                                      (fun (op, ()) m =>
                                        lz4WriteExtJoinPred srcPtr dstPtr workPtr wbLen src dstLen
                                          pk1 R (op2.toNat + litLen.toNat + 2)
                                          (dstL.take (op2.toNat + litLen.toNat) ++
                                            [UInt8.ofNat (off.toNat % 256),
                                             UInt8.ofNat (off.toNat / 256)]) mlExtBytes op m)
                                      (fun _JsM (op5, ()) ml5
                                          ⟨dst5, hdst5Len, hop5, hdst5Take, hm5⟩ => ?_)
                                      (fun JsM hJsM => by
                                        sym =>
                                          fsteps_nogrp
                                          · tactic =>
                                              have hge15M : 15 ≤ mlAdj.toNat := by
                                                rw [h15bv] at hc; rw [hmlAdj]; omega
                                              fcall hWriteExt
                                              sym =>
                                                fsteps
                                                tactic =>
                                                  rename_i dst5 m5' hlen5 htake5
                                                  have hsub15M :
                                                      (mlAdj - 15).toNat = mlAdj.toNat - 15 := by
                                                    rw [BitVec.toNat_sub_of_le (x := mlAdj)
                                                      (y := 15) (BitVec.le_def.mpr
                                                        (by rw [h15bv]; exact hge15M)),
                                                      h15bv]
                                                  have hmExtEq :
                                                      mlExtBytes =
                                                        lz4WriteExtLen (m - 4 - 15).toNat := by
                                                    dsimp only [mlExtBytes]
                                                    change (if 15 ≤ mlAdj.toNat then
                                                      lz4WriteExtLen (mlAdj.toNat - 15) else []) =
                                                      lz4WriteExtLen (mlAdj - 15).toNat
                                                    rw [ite_eq_left hge15M, hsub15M]
                                                  have hmLenEq :
                                                      (lz4WriteExtLen (m - 4 - 15).toNat).length =
                                                        mlExtBytes.length :=
                                                    congrArg List.length hmExtEq.symm
                                                  have hbOutM := hbOut
                                                  rw [← hlitExtLen, ← hmlExtLen] at hbOutM
                                                  refine ⟨dst5,
                                                    by rw [hlen5, hpkO1Len, hpkO0Len, hdstLLen],
                                                    ?_, ?_, by framecalc using hm⟩
                                                  · rw [hmExtEq, BitVec.toNat_add,
                                                      BitVec.toNat_ofNat, hop4,
                                                      Nat.mod_eq_of_lt (by omega),
                                                      Nat.mod_eq_of_lt (by omega)]
                                                  · rw [hmExtEq, BitVec.toNat_add,
                                                      BitVec.toNat_ofNat, hop4,
                                                      Nat.mod_eq_of_lt (by omega),
                                                      Nat.mod_eq_of_lt (by omega),
                                                      ← hpkO1Take, ← hop4, htake5]
                                          · tactic =>
                                              rw [h15bv] at hc
                                              have hlt15M : mlAdj.toNat < 15 := by
                                                rw [hmlAdj]; omega
                                              have hmExtNil : mlExtBytes = [] := by
                                                dsimp only [mlExtBytes]
                                                exact ite_eq_right (by omega)
                                              refine ⟨pkO1, by rw [hpkO1Len, hpkO0Len, hdstLLen],
                                                by
                                                  change (op2 + litLen + 2).toNat = _
                                                  rw [hop4, hmExtNil, List.length_nil,
                                                    Nat.add_zero],
                                                by
                                                  change pkO1.take (op2 + litLen + 2).toNat = _
                                                  rw [hop4, hmExtNil, List.append_nil, hpkO1Take],
                                                by framecalc using hmO1⟩)
                                  · tactic =>
                                      have hseqAll :
                                          dst5.take op5.toNat = dstCur.take outPos.toNat ++
                                            lz4EncodeSeq ((srcSlice.drop anchor.toNat).take
                                              (ip.toNat - anchor.toNat))
                                              (some (off.toNat, m.toNat)) := by
                                        have hlitsEq :
                                            (srcSlice.drop anchor.toNat).take
                                                (ip.toNat - anchor.toNat) =
                                              (src.drop anchor.toNat).take litLen.toNat := by
                                          dsimp only [srcSlice]
                                          rw [List.drop_take, List.take_take, hlitLen,
                                            Nat.min_eq_left (by omega)]
                                        have hlitsLen :
                                            ((srcSlice.drop anchor.toNat).take
                                              (ip.toNat - anchor.toNat)).length = litLen.toNat := by
                                          rw [List.length_take_of_le]
                                          · omega
                                          · rw [List.length_drop, List.length_take_of_le hsrcLe]
                                            omega
                                        have hL2 :
                                            dstL.take (op2.toNat + litLen.toNat) =
                                              dst2.take op2.toNat ++
                                                (srcSlice.drop anchor.toNat).take
                                                  (ip.toNat - anchor.toNat) := by
                                          rw [← hlieq, hdstLPref, hlieq, hlitsEq]
                                        rw [hdst5Take, hL2, hdst2Take]
                                        dsimp only [lz4EncodeSeq]; rw [hlitsLen]
                                        simp only [List.append_assoc, List.cons_append,
                                          List.nil_append]
                                        congr 1
                                        have htok : tokByte = UInt8.ofNat
                                            ((min litLen.toNat 15 <<< 4) |||
                                              min (m.toNat - 4) 15) := by
                                          dsimp only [tokByte]
                                          exact u8_tok_eq_or _ _
                                            (Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by decide))
                                            (Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by decide))
                                        have hmAdjEq : mlExtBytes =
                                            if m.toNat - 4 ≥ 15 then
                                              lz4WriteExtLen (m.toNat - 4 - 15)
                                            else [] := by
                                          dsimp only [mlExtBytes]; rw [hmlAdj]
                                        have hoffMod : off.toNat / 256 % 256 = off.toNat / 256 :=
                                          Nat.mod_eq_of_lt (by omega)
                                        rw [htok, ← hmAdjEq, hoffMod]
                                      simp only [Blocks.get]
                                      sym =>
                                        fsteps_nogrp
                                        tactic =>
                                          have hipm : (ip + m).toNat = ip.toNat + m.toNat := by
                                            rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
                                          refine hNext dst5 ml5 op5 hdst5Len
                                            (by rw [hipm]; exact hipmLe) (by rw [hipm]; omega)
                                            (fun encTail hTail =>
                                              lz4_compress_emit_encodes
                                                (by rw [List.length_take_of_le hsrcLe]; omega)
                                                hancIp hmGe4 (by omega) (by omega) (by omega)
                                                (by intro k hk
                                                    rw [hoffNat,
                                                      show ip.toNat - (ip.toNat - mref.toNat) + k =
                                                        mref.toNat + k by omega]
                                                    exact hMatchK k hk)
                                                hEncInv (by rw [hipm] at hTail; exact hTail)
                                                hseqAll)
                                            (by framecalc using hm5)

private theorem bv64_add1_toNat (x : BitVec 64) (hx : x.toNat + 1 < 2 ^ 64) :
    (x + 1).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hx]

private theorem lz4_ext {src : List UInt8}
    {srcLen ip mref m cont : BitVec 64} {w : BitVec 32} {ld1 ld2 : BitVec 8}
    (hmrefLt : mref.toNat < ip.toNat) (hmrefM : mref.toNat + m.toNat < src.length)
    (hipM : ip.toNat + m.toNat < src.length) (hipmLt : ip.toNat + m.toNat < srcLen.toNat - 5)
    (hmGe4 : 4 ≤ m.toNat) (hsrcLt : srcLen.toNat < 2 ^ 64)
    (hw : mref = BitVec.setWidth 64 w)
    (hld1 : ld1 = BitVec.ofInt 8
      (Int.ofBytes ((src.drop (BitVec.setWidth 64 w + m).toNat).take 1)))
    (hld2 : ld2 = BitVec.ofInt 8 (Int.ofBytes ((src.drop (ip + m).toNat).take 1)))
    (heq : BitVec.setWidth 32 ld1 = BitVec.setWidth 32 ld2)
    (hMatchK : ∀ k < m.toNat,
      (src.take srcLen.toNat)[mref.toNat + k]? = (src.take srcLen.toNat)[ip.toNat + k]?)
    (hcne : cont ≠ 0#64) :
    4 ≤ (m + 1).toNat ∧
    ip.toNat + (m + 1).toNat ≤ srcLen.toNat ∧
    (∀ k < (m + 1).toNat,
      (src.take srcLen.toNat)[mref.toNat + k]? = (src.take srcLen.toNat)[ip.toNat + k]?) ∧
    srcLen.toNat - 5 - (ip.toNat + (m + 1).toNat) + (if cont = 0#64 then 0 else 1) <
      srcLen.toNat - 5 - (ip.toNat + m.toNat) + 1 := by
  have hm1 : (m + 1).toNat = m.toNat + 1 := bv64_add1_toNat m (by omega)
  have hdec : (if cont = 0#64 then 0 else 1) = 1 := ite_eq_right hcne
  refine ⟨by rw [hm1]; omega, by rw [hm1]; omega,
    fun k hk =>
      lz4_compress_ext_byte_extend hmrefLt hmrefM hipM hipmLt hw hld1 hld2 heq hMatchK hk,
    by rw [hm1, hdec]; omega⟩

private theorem lz4_compress_final_emit_post {src dst dstCur dst' wb : List UInt8}
    {srcPtr srcLen dstPtr dstCap workPtr anchor outPos : BitVec 64}
    {wsCur : List (BitVec 32)} {R : Mem 64 → Prop} {m' : Mem 64}
    {Q : Tup Val [i64] → Mem 64 → Prop}
    (hsrcMax : srcLen.toNat ≤ 2113929216) (hsrcLe : srcLen.toNat ≤ src.length)
    (hdstCap : lz4MaxCompressedSize srcLen.toNat ≤ dstCap.toNat)
    (hdstLe : dstCap.toNat ≤ dst.length) (hdstCurLen : dstCur.length = dst.length)
    (hancLe : anchor.toNat ≤ srcLen.toNat)
    (houtBound : outPos.toNat ≤ anchor.toNat + anchor.toNat / 255)
    (hworkFit : wb.length ≤ 2 ^ 64) (hwsLen : wsCur.length = 4096) (hwbGe : 16384 ≤ wb.length)
    (hEncInv : ∀ t : List UInt8,
      Lz4Encodes ((src.take srcLen.toNat).take anchor.toNat)
        ((src.take srcLen.toNat).drop anchor.toNat) t →
      Lz4Encodes [] (src.take srcLen.toNat) (dstCur.take outPos.toNat ++ t))
    (hQ : ∀ ret dst' wb' m', dst'.length = dst.length → wb'.length = wb.length →
      ret.toNat ≤ lz4MaxCompressedSize srcLen.toNat →
      Lz4Encodes [] (src.take srcLen.toNat) (dst'.take ret.toNat) →
      (bytes srcPtr src ⋆ bytes dstPtr dst' ⋆ bytes workPtr wb' ⋆ R) m' → Q (ret, ()) m')
    (htake' : dst'.take (outPos.toNat + (lz4EncodeSeq
      ((src.drop anchor.toNat).take (srcLen - anchor).toNat) none).length) =
      dstCur.take outPos.toNat ++ lz4EncodeSeq ((src.drop anchor.toNat).take
        (srcLen - anchor).toNat) none)
    (hlen' : dst'.length = dstCur.length)
    (hmWreg : (array (t := i32) workPtr wsCur ⋆ region (workPtr + 16384#64) (wb.length - 16384) ⋆
      (bytes srcPtr src ⋆ bytes dstPtr dst' ⋆ R)) m') :
    Q (outPos + BitVec.ofNat 64 (lz4EncodeSeq
      ((src.drop anchor.toNat).take (srcLen - anchor).toNat) none).length, ()) m' := by
  let srcSlice := src.take srcLen.toNat
  obtain ⟨htakeEq, hmaxF, hlenF, h64F⟩ :=
    lz4_compress_final_facts hsrcMax hsrcLe hdstCap hdstLe hancLe houtBound
  have hlenOut :
      (outPos + BitVec.ofNat 64 (lz4EncodeSeq
        ((src.drop anchor.toNat).take (srcLen - anchor).toNat) none).length).toNat =
        outPos.toNat + (lz4EncodeSeq (srcSlice.drop anchor.toNat) none).length := by
    rw [htakeEq, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hEncAll : Lz4Encodes [] srcSlice
      (dst'.take (outPos.toNat + (lz4EncodeSeq (srcSlice.drop anchor.toNat) none).length)) := by
    rw [htakeEq] at htake'
    change Lz4Encodes [] srcSlice
      (dst'.take (outPos.toNat + (lz4EncodeSeq (srcSlice.drop anchor.toNat) none).length))
    rw [htake']
    exact hEncInv _ (Lz4Encodes.final _ _)
  obtain ⟨wb', hwbLen, hmRe⟩ := lz4_compress_work_rejoin hwbGe hworkFit hwsLen hmWreg
  exact hQ _ dst' wb' m' (by rw [hlen', hdstCurLen]) hwbLen (by rw [hlenOut]; exact hmaxF)
    (by rw [hlenOut]; exact hEncAll) (by framecalc using hmRe)

theorem lz4CompressBlock_wp (Γ : Env)
    (hWriteExt : Env.Has Γ "lz4_write_ext" lz4WriteExtSpec)
    (hEmitFinal : Env.Has Γ "lz4_emit_final" lz4EmitFinalSpec) :
    ∀ xs m Q X, lz4CompressBlockSpec xs m Q X →
      Func.wp Γ lz4_compress_block_body xs m Q X := by
  rintro ⟨srcPtr, srcLen, dstPtr, dstCap, workPtr, workLen, ⟨⟩⟩ mem Q X
    ⟨src, dst, wb, R, hsrcMax, hsrcLe, hsrcFit, hdstCap, hdstLe, hdstFit,
      hworkLe, hworkFit, hm, hQ⟩
  let srcSlice := src.take srcLen.toNat
  unfold Func.wp lz4_compress_block_body
  sym =>
    fsteps_nogrp
    · tactic =>
        have hdiv : (srcLen / 255).toNat = srcLen.toNat / 255 := BitVec.toNat_udiv
        have hlt : srcLen.toNat + srcLen.toNat / 255 + 16 < 2 ^ 64 := by
          have : srcLen.toNat / 255 ≤ srcLen.toNat := Nat.div_le_self _ _
          omega
        rw [hdiv, show BitVec.toNat (16 : BitVec 64) = 16 from rfl,
          Nat.mod_eq_of_lt hlt] at hc
        dsimp only [lz4MaxCompressedSize] at hdstCap
        omega
    · ftactic =>
        refine wp_join_group (ts := [])
          (fun () ml1 => ml1 = mem ∧ (srcLen.toNat < 13 ∨ workLen.toNat < 16384))
          (fun _Js () ml1 ⟨rfl, _hSmall⟩ => by
            sym =>
              fsteps_nogrp
              fcall hEmitFinal
              fsteps
              · tactic =>
                  rename_i dst' m' hlen' htake'
                  have hseqLen := lz4EncodeSeq_none_len (src.take srcLen.toNat)
                  rw [List.length_take_of_le hsrcLe] at hseqLen
                  dsimp only [lz4MaxCompressedSize] at hdstCap
                  have htakeEq : (src.drop 0).take srcLen.toNat = src.take srcLen.toNat := by simp
                  have hlenOut : (0 + BitVec.ofNat 64 (lz4EncodeSeq
                      ((src.drop (0 : BitVec 64).toNat).take srcLen.toNat) none).length).toNat =
                      (lz4EncodeSeq (src.take srcLen.toNat) none).length := by
                    have h0 : (0 : BitVec 64).toNat = 0 := rfl
                    rw [h0, List.drop_zero, BitVec.toNat_add, h0, BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt (by omega), Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
                  have hEncFinal : Lz4Encodes [] (src.take srcLen.toNat)
                      (dst'.take (0 + BitVec.ofNat 64
                        (lz4EncodeSeq ((src.drop (0 : BitVec 64).toNat).take srcLen.toNat)
                          none).length).toNat) := by
                    rw [hlenOut]
                    have hfinal := Lz4Encodes.final ([] : List UInt8) (src.take srcLen.toNat)
                    have htk : dst'.take (lz4EncodeSeq (src.take srcLen.toNat) none).length =
                        lz4EncodeSeq (src.take srcLen.toNat) none := by
                      rw [show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero, List.nil_append,
                        List.drop_zero, Nat.zero_add] at htake'
                      exact htake'
                    rw [htk]
                    exact hfinal
                  exact hQ _ dst' wb m' hlen' rfl
                    (by rw [hlenOut]; dsimp only [lz4MaxCompressedSize]; omega)
                    hEncFinal (by framecalc using hm)
              · tactic =>
                  have hseqLen := lz4EncodeSeq_none_len (src.take srcLen.toNat)
                  rw [List.length_take_of_le hsrcLe] at hseqLen
                  dsimp only [lz4MaxCompressedSize] at hdstCap
                  rw [show (0 : BitVec 64).toNat = 0 from rfl, List.drop_zero]; omega
              · tactic =>
                  have hseqLen := lz4EncodeSeq_none_len (src.take srcLen.toNat)
                  rw [List.length_take_of_le hsrcLe] at hseqLen
                  dsimp only [lz4MaxCompressedSize] at hdstCap
                  rw [show (0 : BitVec 64).toNat = 0 from rfl, List.drop_zero]
                  have := dstCap.isLt; omega)
          (fun Js hJs => by
            sym =>
              fsteps_nogrp
              · tactic => exact ⟨rfl, Or.inl hc⟩
              · tactic => exact ⟨rfl, Or.inr hc⟩
              · tactic =>
                  have hge13 : 13 ≤ srcLen.toNat := by
                    have : ¬ srcLen.toNat < 13 := by assumption
                    omega
                  have hgeW : 16384 ≤ workLen.toNat := by
                    have : ¬ workLen.toNat < 16384 := by assumption
                    omega
                  have hmW :
                      (bytes workPtr wb ⋆ (bytes srcPtr src ⋆ bytes dstPtr dst ⋆ R)) mem := by
                    framecalc using hm
                  obtain ⟨ws0, hws0Len, hmArr0⟩ :=
                    lz4_compress_work_carve (by omega) hworkFit hmW
                  sym =>
                    ftactic =>
                      refine wp_loop_inv (ts := [i64])
                        (fun (hi, ()) ml1 => ∃ ws1 : List (BitVec 32),
                          ws1.length = 4096 ∧ hi.toNat ≤ 4096 ∧
                          (bytes srcPtr src ⋆ bytes dstPtr dst ⋆ array (t := i32) workPtr ws1 ⋆
                            region (workPtr + 16384#64) (wb.length - 16384) ⋆ R) ml1)
                        (fun (hi, ()) _ => 4096 - hi.toNat)
                        (fun J hJ => ?_)
                        (fun J (hi, ()) ml1 hi1 ih1 => ?_)
                      · sym =>
                          fsteps
                          tactic => exact ⟨ws0, hws0Len, Nat.zero_le _, by framecalc using hmArr0⟩
                      · rcases hi1 with ⟨ws1, hws1Len, hhiLe, hm1⟩
                        sym =>
                          fsteps_nogrp
                          · tactic =>
                              have hilt : hi.toNat < 4096 := hc
                              have hidx : (hi * 4#64).toNat / 4 = hi.toNat := by
                                rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl,
                                  Nat.mod_eq_of_lt (by omega)]
                                omega
                              have hi1' : (hi + 1).toNat = hi.toNat + 1 := by
                                rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                                  Nat.mod_eq_of_lt (by omega)]
                              omega
                          · tactic =>
                              have hilt : hi.toNat < 4096 := hc
                              have hi1' : (hi + 1).toNat = hi.toNat + 1 := by
                                rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                                  Nat.mod_eq_of_lt (by omega)]
                              rename_i m_nxt pk pk_h hpk hm_nxt
                              exact ⟨pk, by rw [hpk, hws1Len], by omega,
                                by framecalc using hm_nxt⟩
                          · tactic =>
                              have hieq : hi.toNat = 4096 := by bv_omega
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  refine wp_loop_inv (ts := [i64, i64, i64])
                                    (fun (anchor, ip, outPos, ()) ml2 =>
                                      ∃ (dstCur : List UInt8) (wsCur : List (BitVec 32)),
                                        dstCur.length = dst.length ∧
                                        wsCur.length = 4096 ∧
                                        anchor.toNat ≤ ip.toNat ∧
                                        ip.toNat ≤ srcLen.toNat ∧
                                        outPos.toNat ≤ anchor.toNat + anchor.toNat / 255 ∧
                                        (∀ encTail : List UInt8,
                                          Lz4Encodes (srcSlice.take anchor.toNat)
                                            (srcSlice.drop anchor.toNat) encTail →
                                          Lz4Encodes [] srcSlice
                                            (dstCur.take outPos.toNat ++ encTail)) ∧
                                        (bytes srcPtr src ⋆ bytes dstPtr dstCur ⋆
                                          array (t := i32) workPtr wsCur ⋆
                                          region (workPtr + 16384#64) (wb.length - 16384) ⋆ R) ml2)
                                    (fun (_, ip, _, ()) _ => (srcLen.toNat - 5) - ip.toNat)
                                    (fun J2 hJ2 => ?_)
                                    (fun J2 (anchor, ip, outPos, ()) ml2 hi2 ih2 => ?_)
                                  · sym =>
                                      fsteps
                                      tactic =>
                                        rename_i pk0 _pk0h hpk0 hm0'
                                        refine ⟨dst, pk0, rfl, by rw [hpk0, hws1Len],
                                          by decide,
                                          by rw [show (1 : BitVec 64).toNat = 1 from rfl]; omega,
                                          by decide, ?_,
                                          by framecalc using hm0'⟩
                                        intro encTail hEnc
                                        simpa [srcSlice] using hEnc
                                  · rcases hi2 with ⟨dstCur, wsCur, hdstCurLen, hwsCurLen,
                                      hancIp, hipSrc, houtBound, hEncInv, hm2⟩
                                    sym =>
                                      fsteps_nogrp
                                      · tactic =>
                                          have h5 : (5 : BitVec 64).toNat = 5 := rfl
                                          have hipLim : ip.toNat < srcLen.toNat - 5 := by
                                            have h1 : ip.toNat <
                                                (2 ^ 64 - (5 : BitVec 64).toNat + srcLen.toNat) %
                                                  2 ^ 64 := hc
                                            have : 13 ≤ srcLen.toNat := hge13
                                            have : srcLen.toNat ≤ 2113929216 := hsrcMax
                                            rw [h5] at h1
                                            omega
                                          let vip := BitVec.ofInt 32 (Int.ofBytes
                                            ((src.drop ip.toNat).take 4))
                                          let hIdx := ((vip * 2654435761#32) >>> 20#32)
                                          have hhLt : (BitVec.setWidth 64 hIdx).toNat < 4096 :=
                                            bv32_hash_shr20_lt4096 vip
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                rename_i mref_expr pk1 pk1_h hpk1 hm_post
                                                let hIdxNat : Nat := ((BitVec.ofInt 32 (Int.ofBytes
                                                  ((src.drop ip.toNat).take 4)) *
                                                  2654435761#32) >>> 20).toNat
                                                have hhIdxLt : hIdxNat < wsCur.length := by
                                                  rw [hwsCurLen]
                                                  have hlt := bv32_hash_shr20_lt4096 vip
                                                  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt
                                                    (Nat.lt_trans (BitVec.isLt _)
                                                      (by decide))] at hlt
                                                  exact hlt
                                                let mref := BitVec.setWidth 64 wsCur[hIdxNat]
                                                refine wp_join_group (ts := [i64])
                                                  (fun (matched, ()) ml3 =>
                                                    lz4MatchCandPred src ip mref vip mref_expr
                                                      matched ml3)
                                                  (fun Js (matched, ()) ml3 ⟨hml3Eq, hMatch⟩ => ?_)
                                                  (fun Js hJs => ?_)
                                                · sym =>
                                                    ftactic =>
                                                      dsimp only [Blocks.get]
                                                      refine wp_join_group (ts := [i64, i64, i64])
                                                        (fun ys m' => J2 ys m')
                                                        (fun _JsIf (anc', ip', op', ()) m' h => by
                                                          simp only [Blocks.get, wp, vals]
                                                          exact h)
                                                        (fun JsIf hJsIf => ?_)
                                                    fsteps_nogrp
                                                    · tactic =>
                                                        have hne0 : matched ≠ 0#64 := hc
                                                        rcases hMatch hne0 with
                                                          ⟨hmrefLt, hmref65, hmrefBytes⟩
                                                        have hmref4 :
                                                            mref.toNat + 4 ≤ src.length := by
                                                          omega
                                                        have hip4 : ip.toNat + 4 ≤ src.length := by
                                                          omega
                                                        have hmBase : ∀ k < 4,
                                                            srcSlice[mref.toNat + k]? =
                                                              srcSlice[ip.toNat + k]? := by
                                                          have heq := bv32_ofInt_ofBytes_take4_eq
                                                            hmref4 hip4 hmrefBytes
                                                          intro k hk
                                                          dsimp only [srcSlice]
                                                          rw [List.getElem?_take_of_lt (by omega),
                                                            List.getElem?_take_of_lt (by omega)]
                                                          exact heq k hk
                                                        sym =>
                                                          ftactic =>
                                                            refine wp_loop_inv (ts := [i64, i64])
                                                              (fun (m, cont, ()) ml4 =>
                                                                ml4 = mref_expr ∧
                                                                4 ≤ m.toNat ∧
                                                                ip.toNat + m.toNat ≤ srcLen.toNat ∧
                                                                (∀ k < m.toNat,
                                                                  srcSlice[mref.toNat + k]? =
                                                                    srcSlice[ip.toNat + k]?))
                                                              (fun (m, cont, ()) _ =>
                                                                (srcLen.toNat - 5) -
                                                                  (ip.toNat + m.toNat) +
                                                                  (if cont = 0#64 then 0 else 1))
                                                              (fun Jm hJm => ?_)
                                                              (fun Jm (m, cont, ()) ml4 hiM ihM =>
                                                                ?_)
                                                            · sym =>
                                                                fsteps
                                                                tactic =>
                                                                  refine ⟨hml3Eq, by decide,
                                                                    ?_, hmBase⟩
                                                                  rw [show (4 : BitVec 64).toNat =
                                                                    4 from rfl]
                                                                  omega
                                                            · rcases hiM with
                                                                ⟨rfl, hmGe4, hipmLe, hMatchK⟩
                                                              sym =>
                                                                fsteps_nogrp
                                                                · ftactic =>
                                                                    have hcne : cont ≠ 0#64 := hc
                                                                    refine wp_join_group
                                                                      (ts := [i64, i64])
                                                                      (fun (m', c', ()) ml =>
                                                                        lz4MatchExtPred srcSlice
                                                                          srcLen ip mref mref_expr
                                                                          m m' c' ml)
                                                                      (fun _Js (m', c', ()) ml h =>
                                                                        by
                                                                        simp only [Blocks.get, wp,
                                                                          vals]
                                                                        rcases h with
                                                                          ⟨hml, hG, hL, hK, hMs⟩
                                                                        refine ihM (m', c', ()) ml
                                                                          ?_ ⟨hml, hG, hL, hK⟩
                                                                        dsimp only
                                                                        rw [ite_eq_right hcne]
                                                                        by_cases hc' : c' = 0#64 <;>
                                                                          · simp [hc'] at hMs ⊢
                                                                            exact hMs)
                                                                      (fun JsM hJsM => by
                                                                        sym =>
                                                                          fsteps_nogrp
                                                                          · ftactic =>
                                                                              obtain ⟨hipmLt,
                                                                                hmrefM, hipM, _⟩ :=
                                                                                lz4_ext_facts
                                                                                  hsrcMax hsrcLe
                                                                                  hmrefLt hmGe4
                                                                                  hipmLe rfl hc
                                                                              let hSL := srcLen.isLt
                                                                              refine wp_join_group
                                                                                (ts := [i64, i64])
                                                                                (fun (m', c', ())
                                                                                    ml =>
                                                                                  lz4MatchExtPred
                                                                                    srcSlice srcLen
                                                                                    ip mref
                                                                                    mref_expr m m'
                                                                                    c' ml)
                                                                                (fun _Js1
                                                                                    (m', c', ())
                                                                                    ml h => by
                                                                                  simp only
                                                                                    [Blocks.get, wp,
                                                                                    vals]
                                                                                  exact hJsM _ _ h)
                                                                                (fun JsB hJsB => by
                                                                                  sym =>
                                                                                    fsteps_nogrp
                                                                                    · tactic =>
                                                                                        exact ⟨rfl,
                                                                                          lz4_ext
                                                                                            hmrefLt
                                                                                            hmrefM
                                                                                            hipM
                                                                                            hipmLt
                                                                                            hmGe4
                                                                                            hSL rfl
                                                                                            rfl rfl
                                                                                            hc
                                                                                            hMatchK
                                                                                            hcne⟩
                                                                                    · tactic =>
                                                                                        exact ⟨rfl,
                                                                                          hmGe4,
                                                                                          hipmLe,
                                                                                          hMatchK,
                                                                                          by simp⟩)
                                                                          · tactic =>
                                                                              exact ⟨rfl, hmGe4,
                                                                                hipmLe, hMatchK,
                                                                                by simp⟩)
                                                                · tactic =>
                                                                    exact lz4_compress_emit_wp
                                                                      (workPtr := workPtr)
                                                                      (dstLen := dst.length)
                                                                      (wbLen := wb.length)
                                                                      (pk1 := pk1) (R := R)
                                                                      (mem := mref_expr) hWriteExt
                                                                      hsrcMax hsrcLe hsrcFit hdstCap
                                                                      hdstLe hdstCurLen hdstFit
                                                                      hancIp hmGe4 hipmLe houtBound
                                                                      hmrefLt hmref65 hMatchK
                                                                      hEncInv
                                                                      (by framecalc using hm_post)
                                                                      fun dst5 m5 op5 hdst5Len
                                                                        hipmLe' hop5B hEnc5 hm5 =>
                                                                      hJsIf _ _ (ih2
                                                                        (ip + m, ip + m, op5, ())
                                                                        m5
                                                                        (by
                                                                          dsimp only
                                                                          have hipm :
                                                                              (ip + m).toNat =
                                                                                ip.toNat +
                                                                                  m.toNat := by
                                                                            rw [BitVec.toNat_add,
                                                                              Nat.mod_eq_of_lt
                                                                                (by omega)]
                                                                          rw [hipm]; omega)
                                                                        ⟨dst5, pk1, hdst5Len,
                                                                          by rw [hpk1, hwsCurLen],
                                                                          Nat.le_refl _, hipmLe',
                                                                          hop5B, hEnc5,
                                                                          by framecalc using hm5⟩)
                                                    · tactic =>
                                                        rw [bv64_add1_toNat ip (by omega)]
                                                        omega
                                                    · tactic =>
                                                        rw [bv64_add1_toNat ip (by omega)]
                                                        refine ⟨dstCur, pk1, hdstCurLen,
                                                          by rw [hpk1, hwsCurLen],
                                                          by omega, by omega, houtBound,
                                                          hEncInv, ?_⟩
                                                        try rw [hml3Eq]
                                                        framecalc using hm_post
                                                · sym =>
                                                    fsteps_nogrp
                                                    · ftactic =>
                                                        have hmrefLt : mref.toNat < ip.toNat := by
                                                          dsimp only [mref, hIdxNat]
                                                          rw [BitVec.toNat_setWidth]
                                                          exact hc
                                                        refine wp_join_group (ts := [i64])
                                                          (fun (v, ()) m =>
                                                            lz4MatchCandPred src ip mref vip
                                                              mref_expr v m)
                                                          (fun _Js1 (m2, ()) ml3 h => by
                                                            simp only [Blocks.get, wp, vals]
                                                            exact hJs _ _ h)
                                                          (fun Js1 hJs1 => by
                                                            sym =>
                                                              fsteps_nogrp
                                                              · ftactic =>
                                                                  have hdiffLt0 :
                                                                      (2 ^ 64 - mref.toNat +
                                                                        ip.toNat) % 2 ^ 64 <
                                                                        65536 := by
                                                                    dsimp only [mref, hIdxNat]
                                                                    rw [BitVec.toNat_setWidth]
                                                                    exact hc
                                                                  have hdiffLt :
                                                                      ip.toNat - mref.toNat <
                                                                        65536 := by omega
                                                                  have hmrefM :
                                                                      mref.toNat + 4 ≤
                                                                        src.length := by omega
                                                                  refine wp_join_group (ts := [i64])
                                                                    (fun (v, ()) m =>
                                                                      lz4MatchCandPred src ip mref
                                                                        vip mref_expr v m)
                                                                    (fun _Js2 (m3, ()) ml3 h => by
                                                                      simp only [Blocks.get, wp,
                                                                        vals]
                                                                      exact hJs1 _ _ h)
                                                                    (fun Js2 hJs2 => by
                                                                      sym =>
                                                                        fsteps_nogrp
                                                                        · tactic =>
                                                                            exact ⟨rfl, fun _ =>
                                                                              ⟨hmrefLt, hdiffLt,
                                                                                by dsimp only [mref,
                                                                                    hIdxNat, vip]
                                                                                   exact hc⟩⟩
                                                                        · tactic =>
                                                                            exact ⟨rfl, fun h0 =>
                                                                              absurd rfl h0⟩)
                                                              · tactic =>
                                                                  exact ⟨rfl,
                                                                    fun h0 => absurd rfl h0⟩)
                                                    · tactic => exact ⟨rfl, fun h0 => absurd rfl h0⟩
                                      · tactic =>
                                          obtain ⟨_htakeEq, _, _hlenF, _h64F⟩ :=
                                            lz4_compress_final_facts hsrcMax hsrcLe hdstCap hdstLe
                                              (Nat.le_trans hancIp hipSrc) houtBound
                                          sym =>
                                            fsteps_nogrp
                                            fcall hEmitFinal
                                            fsteps
                                            tactic =>
                                              exact lz4_compress_final_emit_post hsrcMax hsrcLe
                                                hdstCap hdstLe hdstCurLen
                                                (Nat.le_trans hancIp hipSrc) houtBound hworkFit
                                                hwsCurLen (by omega) hEncInv hQ
                                                (by assumption) (by assumption)
                                                (by framecalc using hm))

end LeanQbe.T.Examples.Codecs
