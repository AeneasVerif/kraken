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
import LeanQbe.T.Examples.Codecs.ProofKit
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
import LeanQbe.T.Logic.FrameCalc.Std.Index64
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
open LeanQbe.T.FC.Index64

private theorem bv32_hash_shr20_lt4096 (v : BitVec 32) :
    ((BitVec.setWidth 64 ((v * 2654435761#32) >>> 20#32))).toNat < 4096 := by
  have hlt : ((v * 2654435761#32) >>> 20#32).toNat < 4096 := by
    rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hlt32 := (v * 2654435761#32).isLt
    change (v * 2654435761#32).toNat / 2 ^ ((20#32 : BitVec 32).toNat) < 4096
    rw [show (20#32 : BitVec 32).toNat = 20 from rfl]; omega
  rw [LeanQbe.T.FC.bv32_setWidth64_toNat]; exact hlt

private theorem bv32_ofInt_ofBytes_take4_eq {src : List UInt8} {a b : Nat}
    (ha : a + 4 ≤ src.length) (hb : b + 4 ≤ src.length)
    (heq : BitVec.ofInt 32 (Int.ofBytes ((src.drop a).take 4)) =
      BitVec.ofInt 32 (Int.ofBytes ((src.drop b).take 4))) :
    ∀ k < 4, src[a + k]? = src[b + k]? := by
  have hbytesEq (p : Nat) (hp : p + 4 ≤ src.length) :
      Int.toBytes 4 (BitVec.ofInt 32 (Int.ofBytes ((src.drop p).take 4))).toInt =
        [src[p], src[p + 1], src[p + 2], src[p + 3]] := by
    have htake : (src.drop p).take 4 = [src[p], src[p + 1], src[p + 2], src[p + 3]] := by
      rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
        List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
        List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
        List.drop_eq_getElem_cons (by omega), List.take_succ_cons, List.take_zero]
    rw [htake]
    have htb : Int.toBytes 4
        (BitVec.ofInt 32 (Int.ofBytes [src[p], src[p + 1], src[p + 2], src[p + 3]])).toInt =
        Int.toBytes 4 (Int.ofBytes [src[p], src[p + 1], src[p + 2], src[p + 3]]) := by
      rw [← Int.toBytes_emod,
        ← Int.toBytes_emod (x := Int.ofBytes [src[p], src[p + 1], src[p + 2], src[p + 3]])]
      congr 1; simp only [Int.take, BitVec.toInt_eq_msb_cond]
      rw [show ((BitVec.ofInt 32 (Int.ofBytes
          [src[p], src[p + 1], src[p + 2], src[p + 3]])).toNat : Int) =
          (Int.ofBytes [src[p], src[p + 1], src[p + 2], src[p + 3]]) % (2 ^ 32 : Int) by
        rw [BitVec.toNat_ofInt]; exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
      cases (BitVec.ofInt 32 (Int.ofBytes [src[p], src[p + 1], src[p + 2], src[p + 3]])).msb <;>
        simp
    rw [htb, Int.toBytes_ofBytes 4 _ (by simp)]; simp
  have h1 := congrArg (fun x : BitVec 32 => Int.toBytes 4 x.toInt) heq
  rw [hbytesEq a ha, hbytesEq b hb] at h1; simp only [List.cons.injEq] at h1
  rcases h1 with ⟨h0, h1', h2, h3, _⟩
  intro k hk
  have hkLe (j : Nat) (hj : j < 4) : a + j < src.length ∧ b + j < src.length :=
    ⟨Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj a) ha,
     Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj b) hb⟩
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
    rw [List.getElem?_eq_getElem (hkLe _ hk).1, List.getElem?_eq_getElem (hkLe _ hk).2]
  · exact congrArg some h0
  · exact congrArg some h1'
  · exact congrArg some h2
  · exact congrArg some h3

private theorem lz4WriteExtLen_length (n : Nat) :
    (lz4WriteExtLen n).length = n / 255 + 1 := by
  unfold lz4WriteExtLen
  split
  · rw [List.length_singleton, Nat.div_eq_of_lt ‹_›]
  · rw [List.length_cons, lz4WriteExtLen_length (n - 255)]; omega
termination_by n

private theorem lz4EncodeSeq_none_len (lits : List UInt8) :
    (lz4EncodeSeq lits none).length ≤ lits.length + lits.length / 255 + 2 := by
  simp only [lz4EncodeSeq, List.length_append, List.length_singleton]
  split
  · rw [lz4WriteExtLen_length]; omega
  · simp only [List.length_nil]; omega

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
  have hreg : (region workPtr wb.length ⋆ R) m := sep_mono (fun _ h => bytes_to_region h) hm
  obtain ⟨ws, hws, hm'⟩ := region_carve_array32_frame (cnt := 4096) (by omega) hwFit hreg
  exact ⟨ws, hws, by framecalc using hm'⟩

private theorem lz4_compress_work_rejoin {workPtr : BitVec 64} {wLen : Nat}
    {ws : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hwLen : 16384 ≤ wLen) (hwFit : wLen ≤ 2 ^ 64) (hws : ws.length = 4096)
    (hm : (array (t := i32) workPtr ws ⋆
      region (workPtr + 16384#64) (wLen - 16384) ⋆ R) m) :
    ∃ wb' : List UInt8, wb'.length = wLen ∧ (bytes workPtr wb' ⋆ R) m := by
  have hm1 : ((region workPtr (4 * 4096) ⋆
      region (workPtr + BitVec.ofNat 64 (4 * 4096)) (wLen - 16384)) ⋆ R) m := by
    have ha : (array (t := i32) workPtr ws ⋆
        (region (workPtr + 16384#64) (wLen - 16384) ⋆ R)) m := by framecalc using hm
    rcases sep_iff.mp ha with ⟨ml, mr, hu, hd, hArr, hRest⟩
    have hmB := sep_iff.mpr ⟨ml, mr, hu, hd, array_i32_to_region_len hws (by omega) hArr, hRest⟩
    framecalc using hmB
  rw [region_merge_of_sum rfl (by omega : 4 * 4096 + (wLen - 16384) = wLen) hwFit] at hm1
  rcases sep_iff.mp hm1 with ⟨ml, mr, hu, hd, hReg, hRest⟩
  obtain ⟨wb', hwbLen, hbytes⟩ := region_open workPtr wLen ml hReg
  exact ⟨wb', hwbLen, sep_iff.mpr ⟨ml, mr, hu, hd, hbytes, hRest⟩⟩

private theorem lz4_compress_final_facts {src dst : List UInt8}
    {srcLen dstCap anchor outPos : BitVec 64}
    (hsrcMax : srcLen.toNat ≤ 2113929216) (hsrcLe : srcLen.toNat ≤ src.length)
    (hdstCap : lz4MaxCompressedSize srcLen.toNat ≤ dstCap.toNat)
    (hdstLe : dstCap.toNat ≤ dst.length) (hancLe : anchor.toNat ≤ srcLen.toNat)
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
    rw [List.drop_take, bv64_sub_toNat hancLe]
  have hseqLen := lz4EncodeSeq_none_len ((src.take srcLen.toNat).drop anchor.toNat)
  rw [List.length_drop, List.length_take_of_le hsrcLe] at hseqLen
  dsimp only [lz4MaxCompressedSize] at hdstCap ⊢
  exact ⟨htake, by omega, by omega, by omega⟩

private theorem lz4_ext_facts {src : List UInt8} {srcLen ip mref m : BitVec 64} {w : BitVec 32}
    (hsrcMax : srcLen.toNat ≤ 2113929216)
    (hsrcLe : srcLen.toNat ≤ src.length) (hmrefLt : mref.toNat < ip.toNat)
    (hmGe4 : 4 ≤ m.toNat) (hipmLe : ip.toNat + m.toNat ≤ srcLen.toNat)
    (hw : mref = BitVec.setWidth 64 w)
    (h1Lim : (ip + m).toNat < (2 ^ 64 - 5 + srcLen.toNat) % 2 ^ 64) :
    ip.toNat + m.toNat < srcLen.toNat - 5 ∧
    mref.toNat + m.toNat < src.length ∧
    ip.toNat + m.toNat < src.length ∧
    (BitVec.setWidth 64 w + m).toNat + 1 ≤ src.length := by
  have hraw : (2 ^ 64 - 5 + srcLen.toNat) % 2 ^ 64 = srcLen.toNat - 5 :=
    ProofKit.raw_sub64_eq (by omega) (by omega)
  rw [hraw, bv64_add_toNat (by omega)] at h1Lim
  have hbw : mref.toNat = w.toNat := by rw [hw, LeanQbe.T.FC.bv32_setWidth64_toNat]
  have hload : (BitVec.setWidth 64 w + m).toNat + 1 ≤ src.length := by
    rw [bv64_add_toNat (by rw [LeanQbe.T.FC.bv32_setWidth64_toNat]; omega),
      LeanQbe.T.FC.bv32_setWidth64_toNat]
    omega
  exact ⟨h1Lim, by omega, by omega, hload⟩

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
  have hm1 : (m + 1).toNat = m.toNat + 1 := bv64_add1_toNat (by omega)
  rw [hm1] at hk
  by_cases hkm : k < m.toNat
  · exact hMatchK k hkm
  · have hkeq : k = m.toNat := by omega
    subst hkeq
    have htn := congrArg BitVec.toNat heqB32
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_trans ld1.isLt (by decide)),
      Nat.mod_eq_of_lt (Nat.lt_trans ld2.isLt (by decide))] at htn
    have hb := congrArg UInt8.ofBitVec (BitVec.eq_of_toNat_eq htn)
    rw [hld1, hld2, ← hw, bv64_add_toNat (by omega), bv64_add_toNat (by omega),
      FC.ofInt_ofBytes_take1 src _ hmrefM, FC.ofInt_ofBytes_take1 src _ hipM] at hb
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
  have hx : BitVec.setWidth 64 (BitVec.ofNat 4 a) = BitVec.ofNat 64 a :=
    BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64)])
  have hy : BitVec.setWidth 64 (BitVec.ofNat 4 b) = BitVec.ofNat 64 b :=
    BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)])
  simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, hx, hy] using h1

private theorem lz4_compress_off_lo (off : BitVec 64) :
    UInt8.ofBitVec (BitVec.setWidth 8 (off &&& 255#64)) = UInt8.ofNat (off.toNat % 256) := by
  refine congrArg UInt8.ofBitVec (BitVec.eq_of_toNat_eq ?_)
  rw [BitVec.toNat_setWidth, BitVec.toNat_and,
    show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp [Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 256))]

private theorem lz4_compress_off_hi (off : BitVec 64) (hoff : off.toNat < 65536) :
    UInt8.ofBitVec (BitVec.setWidth 8 ((off >>> 8) &&& 255#64)) =
      UInt8.ofNat (off.toNat / 256) := by
  refine congrArg UInt8.ofBitVec (BitVec.eq_of_toNat_eq ?_)
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  simp only [Nat.reducePow, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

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
  rw [show anchor.toNat + (ip.toNat - anchor.toNat) + m.toNat = ip.toNat + m.toNat by omega] at h1
  have hl1 : (if 15 ≤ ip.toNat - anchor.toNat then
      (lz4WriteExtLen (ip.toNat - anchor.toNat - 15)).length else 0) =
      if 15 ≤ ip.toNat - anchor.toNat then (ip.toNat - anchor.toNat - 15) / 255 + 1 else 0 := by
    split <;> simp [lz4WriteExtLen_length]
  have hm1 : (if 19 ≤ m.toNat then (lz4WriteExtLen (m.toNat - 19)).length else 0) =
      if 19 ≤ m.toNat then (m.toNat - 19) / 255 + 1 else 0 := by
    split <;> simp [lz4WriteExtLen_length]
  rw [hl1, hm1]; dsimp only [lz4MaxCompressedSize] at hdstCap
  exact ⟨by omega, by omega, by omega⟩

private theorem u8_tok_eq_or (a b : Nat) (ha : a < 16) (hb : b < 16) :
    UInt8.ofNat (a * 16 + b) = UInt8.ofNat ((a <<< 4) ||| b) := by
  have hd : ∀ x y : Fin 16,
      UInt8.ofNat (x.val * 16 + y.val) = UInt8.ofNat ((x.val <<< 4) ||| y.val) := by
    decide +revert
  exact hd ⟨a, ha⟩ ⟨b, hb⟩

private theorem take_add1_append_eq {α : Type _} (xs : List α) {i : Nat} (hi : i < xs.length) :
    xs.take i ++ [xs[i]'hi] = xs.take (i + 1) :=
  (List.take_succ_eq_append_getElem hi).symm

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
      have hm := hMatch k (by omega)
      rw [List.getElem?_eq_getElem hprefLt, List.getElem?_eq_getElem hlt] at hm
      rw [show (srcSlice.take (ip + k)).length - off = (ip - off) + k by omega,
        List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega),
        List.getElem?_eq_getElem hprefLt, Option.getD_some, Option.some.inj hm]
    dsimp only [lz4CopyMatch]
    rw [hget, take_add1_append_eq srcSlice hlt]
    have ih' := ih (k := k + 1) (by omega) (fun j hj => hMatch j (by omega))
    rwa [show ip + (k + 1) = ip + k + 1 by omega,
      show ip + k + 1 + n = ip + k + (n + 1) by omega] at ih'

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
  rw [hdstEq, List.append_assoc]; apply hEncInv
  let acc := srcSlice.take anchor.toNat
  let lits := (srcSlice.drop anchor.toNat).take (ip.toNat - anchor.toNat)
  let mb := (srcSlice.drop ip.toNat).take m.toNat
  let rem := srcSlice.drop (ip.toNat + m.toNat)
  have hPref : acc ++ lits = srcSlice.take ip.toNat := by
    have hL : (srcSlice.take ip.toNat).drop anchor.toNat = lits := List.drop_take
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
    rw [List.append_assoc, hmbRem]; dsimp only [lits]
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

private abbrev lz4WriteExtOrSkipExpr (dstPtr opVar lenVar : BitVec 64)
    (K : Tup Val [i64] → Expr Val EmitBlock [i64]) : Expr Val EmitBlock [i64] :=
  .group (fun _Js => .cons K .nil) fun Js =>
    mkCmp .uge (Arg.var lenVar) (Arg.imm 15) fun p_c =>
    .jnz (Arg.var p_c.fst)
      (mkBin (OpCode.sub i64) (Arg.var lenVar) (Arg.imm 15) fun p_sub =>
      .call (as := [i64, i64, i64]) (bs := [i64]) "lz4_write_ext"
        (Arg.var dstPtr, Arg.var opVar, Arg.var p_sub.fst, ())
        fun (p_r : Tup Val [i64]) => .jump Js.fst (Arg.var p_r.fst, ()))
      (.jump Js.fst (Arg.var opVar, ()))

private def lz4CompressEmitExpr (srcPtr dstPtr anchor ip outPos m litLen off : BitVec 64)
    (JsNext : EmitBlock [i64, i64, i64]) : Expr Val EmitBlock [i64] :=
  .group (fun _Js => .cons (fun (p : Tup Val [i64]) =>
    mkBin (OpCode.sub i64) (Arg.var m) (Arg.imm 4) fun p_1 =>
    .group (fun _Js2 => .cons (fun (p_2 : Tup Val [i64]) =>
      mkBin (OpCode.add i64) (Arg.var dstPtr) (Arg.var outPos) fun p_3 =>
      mkBin (OpCode.shl i64) (Arg.var p.fst) (Arg.imm 4) fun p =>
      mkBin (OpCode.or i64) (Arg.var p.fst) (Arg.var p_2.fst) fun p =>
      mkTrunc (Arg.var p.fst) fun p =>
      .store (Arg.var p.fst) (Arg.var p_3.fst)
        (mkBin (OpCode.add i64) (Arg.var outPos) (Arg.imm 1) fun p =>
        lz4WriteExtOrSkipExpr dstPtr p.fst litLen fun (p : Tup Val [i64]) =>
        .group (fun Js4 => .cons (fun (p_4 : Tup Val [i64]) =>
          mkCmp .ult (Arg.var p_4.fst) (Arg.var litLen) fun p_5 =>
          .jnz (Arg.var p_5.fst)
            (mkBin (OpCode.add i64) (Arg.var p.fst) (Arg.var p_4.fst) fun p =>
              mkBin (OpCode.add i64) (Arg.var dstPtr) (Arg.var p.fst) fun p =>
              mkBin (OpCode.add i64) (Arg.var anchor) (Arg.var p_4.fst) fun p_6 =>
              mkBin (OpCode.add i64) (Arg.var srcPtr) (Arg.var p_6.fst) fun p_7 =>
              .load (.bits 8) (Arg.var p_7.fst) fun ld => .store (Arg.var ld) (Arg.var p.fst)
                (mkBin (OpCode.add i64) (Arg.var p_4.fst) (Arg.imm 1) fun p =>
                .jump Js4.fst (Arg.var p.fst, ())))
            (mkBin (OpCode.add i64) (Arg.var p.fst) (Arg.var litLen) fun p =>
              mkBin (OpCode.add i64) (Arg.var dstPtr) (Arg.var p.fst) fun p_6 =>
              mkBin (OpCode.and i64) (Arg.var off) (Arg.imm 255) fun p_7 =>
              mkTrunc (Arg.var p_7.fst) fun p_8 => .store (Arg.var p_8.fst) (Arg.var p_6.fst)
                (mkBin (OpCode.add i64) (Arg.var p.fst) (Arg.imm 1) fun p_9 =>
                mkBin (OpCode.add i64) (Arg.var dstPtr) (Arg.var p_9.fst) fun p_10 =>
                mkBin (OpCode.lshr i64) (Arg.var off) (Arg.imm 8) fun p_11 =>
                mkBin (OpCode.and i64) (Arg.var p_11.fst) (Arg.imm 255) fun p_12 =>
                mkTrunc (Arg.var p_12.fst) fun p_13 => .store (Arg.var p_13.fst) (Arg.var p_10.fst)
                  (mkBin (OpCode.add i64) (Arg.var p.fst) (Arg.imm 2) fun p =>
                  lz4WriteExtOrSkipExpr dstPtr p.fst p_1.fst fun (p : Tup Val [i64]) =>
                  mkBin (OpCode.add i64) (Arg.var ip) (Arg.var m) fun p_14 =>
                  .jump JsNext (Arg.var p_14.fst, Arg.var p_14.fst, Arg.var p.fst, ()))))) .nil)
          fun Js4 => .jump Js4.fst (Arg.imm 0, ()))) .nil)
      fun Js2 => mkCmp .uge (Arg.var p_1.fst) (Arg.imm 15) fun p =>
        .jnz (Arg.var p.fst) (.jump Js2.fst (Arg.imm 15, ()))
          (.jump Js2.fst (Arg.var p_1.fst, ()))) .nil)
    fun Js => mkCmp .uge (Arg.var litLen) (Arg.imm 15) fun p =>
      .jnz (Arg.var p.fst) (.jump Js.fst (Arg.imm 15, ())) (.jump Js.fst (Arg.var litLen, ()))

private def lz4MatchExtEmitExpr (srcPtr dstPtr anchor ip outPos mref limit : BitVec 64)
    (JsNext : EmitBlock [i64, i64, i64]) : Expr Val EmitBlock [i64] :=
  .group (fun Js => .cons (fun (p : Tup Val [i64, i64]) =>
    mkCmp .ne (Arg.var p.snd.fst) (Arg.imm 0) fun p_1 =>
    .jnz (Arg.var p_1.fst)
      (.group (fun _Js1 => .cons (fun (q : Tup Val [i64, i64]) =>
        .jump Js.fst (Arg.var q.fst, Arg.var q.snd.fst, ())) .nil) fun Js1 =>
        mkBin (OpCode.add i64) (Arg.var ip) (Arg.var p.fst) fun p_2 =>
        mkCmp .ult (Arg.var p_2.fst) (Arg.var limit) fun p_3 =>
        .jnz (Arg.var p_3.fst)
          (.group (fun _Js2 => .cons (fun (q : Tup Val [i64, i64]) =>
            .jump Js1.fst (Arg.var q.fst, Arg.var q.snd.fst, ())) .nil) fun Js2 =>
            mkBin (OpCode.add i64) (Arg.var mref) (Arg.var p.fst) fun p_4 =>
            mkBin (OpCode.add i64) (Arg.var srcPtr) (Arg.var p_4.fst) fun p_5 =>
            .load (.bits 8) (Arg.var p_5.fst) fun ld =>
            mkBin (OpCode.add i64) (Arg.var ip) (Arg.var p.fst) fun p_6 =>
            mkBin (OpCode.add i64) (Arg.var srcPtr) (Arg.var p_6.fst) fun p_7 =>
            .load (.bits 8) (Arg.var p_7.fst) fun ld_1 =>
            .let_ { sig := [Ty.bits 8], code := OpCode.zext 8 32, args := (Arg.var ld, ()) }
              fun p_8 =>
            .let_ { sig := [Ty.bits 8], code := OpCode.zext 8 32, args := (Arg.var ld_1, ()) }
              fun p_9 =>
            .let_ { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool (by decide),
                    args := (Arg.var p_8.fst, Arg.var p_9.fst, ()) } fun p_10 =>
            .jnz (Arg.var p_10.fst)
              (mkBin (OpCode.add i64) (Arg.var p.fst) (Arg.imm 1) fun p_11 =>
                .jump Js2.fst (Arg.var p_11.fst, Arg.var p.snd.fst, ()))
              (.jump Js2.fst (Arg.var p.fst, Arg.imm 0, ())))
          (.jump Js1.fst (Arg.var p.fst, Arg.imm 0, ())))
      (mkBin (OpCode.sub i64) (Arg.var ip) (Arg.var mref) fun p_off =>
        mkBin (OpCode.sub i64) (Arg.var ip) (Arg.var anchor) fun p_lit =>
        lz4CompressEmitExpr srcPtr dstPtr anchor ip outPos p.fst p_lit.fst p_off.fst JsNext)) .nil)
    fun Js => .jump Js.fst (Arg.imm 4, Arg.imm 1, ())

private theorem lz4_write_ext_or_skip_wp {Γ : Env}
    {Q : Tup Val [i64] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    (hWriteExt : Env.Has Γ "lz4_write_ext" lz4WriteExtSpec)
    {dstPtr : BitVec 64} {dstLen outStart : Nat}
    {dstCur basePref extBytes : List UInt8}
    (frame : Mem 64 → Prop) {mem : Mem 64} {opStart lenVar : BitVec 64}
    {K : Tup Val [i64] → Expr Val EmitBlock [i64]}
    (hDstLen : dstCur.length = dstLen) (hOp : opStart.toNat = outStart)
    (hPref : dstCur.take outStart = basePref) (hBound : outStart + extBytes.length ≤ dstLen)
    (hFit : dstLen ≤ 2 ^ 64) (hExtBound64 : outStart + extBytes.length < 2 ^ 64)
    (hExtEq : 15 ≤ lenVar.toNat → extBytes = lz4WriteExtLen (lenVar - 15).toNat)
    (hExtNil : lenVar.toNat < 15 → extBytes = [])
    (hm : (bytes dstPtr dstCur ⋆ frame) mem)
    (hCont : ∀ opNext dst2 m2,
      dst2.length = dstLen → opNext.toNat = outStart + extBytes.length →
      dst2.take opNext.toNat = basePref ++ extBytes →
      (bytes dstPtr dst2 ⋆ frame) m2 → wp Γ Q X (K (opNext, ())) m2) :
    wp Γ Q X (lz4WriteExtOrSkipExpr dstPtr opStart lenVar K) mem := by
  refine wp_join_group (ts := [i64])
    (fun (op, ()) m => ∃ dst2 : List UInt8,
      dst2.length = dstLen ∧ op.toNat = outStart + extBytes.length ∧
      dst2.take op.toNat = basePref ++ extBytes ∧ (bytes dstPtr dst2 ⋆ frame) m)
    (fun _Js (opNext, ()) ml ⟨dst2, hdst2Len, hopNext, hdst2Take, hm2⟩ =>
      hCont opNext dst2 ml hdst2Len hopNext hdst2Take hm2)
    (fun _ _ => by
      sym =>
        fsteps_nogrp
        · tactic =>
            have hge15 : 15 ≤ lenVar.toNat := hc
            have hextEq := hExtEq hge15
            have hlenEq : (lz4WriteExtLen (lenVar - 15).toNat).length = extBytes.length :=
              congrArg List.length hextEq.symm
            fcall hWriteExt
            sym =>
              fsteps
              tactic =>
                rename_i dst2 m2 hlen2 htake2
                have hopNext : (opStart + BitVec.ofNat 64
                    (lz4WriteExtLen (lenVar - 15).toNat).length).toNat =
                    outStart + extBytes.length := by
                  rw [BitVec.toNat_add, BitVec.toNat_ofNat, hOp, hlenEq,
                    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hExtBound64),
                    Nat.mod_eq_of_lt hExtBound64]
                refine ⟨dst2, hlen2.trans hDstLen, hopNext, ?_, hm⟩
                rw [hopNext, ← hlenEq, ← hOp, htake2, hOp, hPref, hextEq]
        · tactic =>
            have hextNil := hExtNil (Nat.lt_of_not_le (hc : ¬ 15 ≤ lenVar.toNat))
            exact ⟨dstCur, hDstLen, by rw [hOp, hextNil, List.length_nil, Nat.add_zero],
              by rw [hOp, hextNil, List.append_nil, hPref], hm⟩)

private theorem lz4_clamp15_ge {x : BitVec 64} (h : (15 : BitVec 64).toNat ≤ x.toNat) :
    15#64 = (if x.toNat < 15 then x else 15#64) :=
  (ite_eq_right (Nat.not_lt.mpr h)).symm

private theorem lz4_clamp15_lt {x : BitVec 64} (h : ¬ (15 : BitVec 64).toNat ≤ x.toNat) :
    x = (if x.toNat < 15 then x else 15#64) :=
  (ite_eq_left (Nat.lt_of_not_le h)).symm

private theorem lz4_clamp15_ofNat (x : BitVec 64) :
    (if x.toNat < 15 then x else 15#64) = BitVec.ofNat 64 (min x.toNat 15) := by
  by_cases h : x.toNat < 15
  · rw [ite_eq_left h, Nat.min_eq_left (Nat.le_of_lt h)]; simp
  · rw [ite_eq_right h, Nat.min_eq_right (Nat.le_of_not_lt h)]

private theorem lz4_emit_tok_splice {dstCur : List UInt8} {outPos litLen mlAdj : BitVec 64}
    (htokBound : outPos.toNat + 1 ≤ dstCur.length) (hout64 : outPos.toNat + 1 < 2 ^ 64) :
    (outPos + 1).toNat = outPos.toNat + 1 ∧
    (dstCur.take outPos.toNat ++
      Int.toBytes 1 (BitVec.setWidth 8
        (((if litLen.toNat < 15 then litLen else 15#64) <<< 4) |||
          (if mlAdj.toNat < 15 then mlAdj else 15#64))).toInt ++
      dstCur.drop (outPos.toNat + 1)).take (outPos.toNat + 1) =
      dstCur.take outPos.toNat ++
        [UInt8.ofNat ((min litLen.toNat 15) * 16 + min mlAdj.toNat 15)] := by
  refine ⟨bv64_add1_toNat hout64, ?_⟩
  rw [toBytes1_bv8, lz4_clamp15_ofNat litLen, lz4_clamp15_ofNat mlAdj,
    lz4_compress_tok_byte (min litLen.toNat 15) (min mlAdj.toNat 15)
      (Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by decide))
      (Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by decide))]
  exact take_add1_splice dstCur outPos.toNat _ (Nat.le_of_lt htokBound)

private theorem lz4_emit_lit_step {src dst2 dstL : List UInt8}
    {srcLen anchor ip op2 litLen li : BitVec 64} {dstLen : Nat}
    (hsrcLe : srcLen.toNat ≤ src.length) (hancIp : anchor.toNat ≤ ip.toNat)
    (hipLe : ip.toNat ≤ srcLen.toNat) (hlitLen : litLen.toNat = ip.toNat - anchor.toNat)
    (hop2Bound : op2.toNat + litLen.toNat ≤ dstLen) (hdstFit : dstLen ≤ 2 ^ 64)
    (hdstLLen : dstL.length = dstLen) (hlilt : li.toNat < litLen.toNat)
    (hdstLPref : dstL.take (op2.toNat + li.toNat) =
      dst2.take op2.toNat ++ (src.drop anchor.toNat).take li.toNat) :
    (op2 + li).toNat + 1 ≤ dstL.length ∧ (anchor + li).toNat + 1 ≤ src.length ∧
    (dstL.take (op2 + li).toNat ++
        Int.toBytes 1
          (BitVec.ofInt 8 (Int.ofBytes ((src.drop (anchor + li).toNat).take 1))).toInt ++
        dstL.drop ((op2 + li).toNat + 1)).take (op2.toNat + (li + 1).toNat) =
      dst2.take op2.toNat ++ (src.drop anchor.toNat).take (li + 1).toNat := by
  have hli1 : (li + 1).toNat = li.toNat + 1 := (ProofKit.bv64_step1_bv hlilt).1
  have haL : (anchor + li).toNat = anchor.toNat + li.toNat :=
    bv64_add_toNat (by have := srcLen.isLt; omega)
  have hoL : (op2 + li).toNat = op2.toNat + li.toNat := bv64_add_toNat (by omega)
  refine ⟨by omega, by omega, ?_⟩
  rw [hli1]
  exact ProofKit.lit_copy_step_pref (by omega) (by omega) haL hoL hdstLPref

private theorem lz4_emit_off16_bnds {dstL : List UInt8} {op2 litLen : BitVec 64} {dstLen : Nat}
    (hop2LitLe : op2.toNat + litLen.toNat + 2 ≤ dstLen)
    (hoff64 : op2.toNat + litLen.toNat + 2 < 2 ^ 64) (hdstLLen : dstL.length = dstLen) :
    (op2 + litLen).toNat + 1 ≤ dstL.length ∧ ((op2 + litLen) + 1).toNat + 1 ≤ dstL.length := by
  have hop3 : (op2 + litLen).toNat = op2.toNat + litLen.toNat := bv64_add_toNat (by omega)
  have hop31 : ((op2 + litLen) + 1).toNat = op2.toNat + litLen.toNat + 1 :=
    (bv64_add1_toNat (by rw [hop3]; omega)).trans (congrArg (· + 1) hop3)
  exact ⟨by rw [hop3, hdstLLen]; omega, by rw [hop31, hdstLLen]; omega⟩

private theorem lz4_emit_off16_pref {dstL pkO0 pkO1 : List UInt8}
    {op2 litLen off ip mref : BitVec 64} {dstLen : Nat}
    (hdstLLen : dstL.length = dstLen) (hpkO0Len : pkO0.length = dstL.length)
    (hoffBnd : op2.toNat + litLen.toNat + 2 ≤ dstLen)
    (hoff64 : op2.toNat + litLen.toNat + 2 < 2 ^ 64)
    (hoffNat : off.toNat = ip.toNat - mref.toNat) (hmref65 : ip.toNat - mref.toNat < 65536)
    (hpkO0 : pkO0 = dstL.take (op2 + litLen).toNat ++
      Int.toBytes 1 (BitVec.setWidth 8 (off &&& 255#64)).toInt ++
      dstL.drop ((op2 + litLen).toNat + 1))
    (hpkO1 : pkO1 = pkO0.take ((op2 + litLen + 1).toNat) ++
      Int.toBytes 1 (BitVec.setWidth 8 ((off >>> 8) &&& 255#64)).toInt ++
      pkO0.drop ((op2 + litLen + 1).toNat + 1)) :
    ((op2 + litLen) + 2).toNat = op2.toNat + litLen.toNat + 2 ∧
    pkO1.take (op2.toNat + litLen.toNat + 2) =
      dstL.take (op2.toNat + litLen.toNat) ++
        [UInt8.ofNat (off.toNat % 256), UInt8.ofNat (off.toNat / 256)] := by
  have hop3 : (op2 + litLen).toNat = op2.toNat + litLen.toNat := bv64_add_toNat (by omega)
  have hop21 : ((op2 + litLen) + 1).toNat = (op2 + litLen).toNat + 1 :=
    bv64_add1_toNat (by omega)
  have hop4 : ((op2 + litLen) + 2).toNat = op2.toNat + litLen.toNat + 2 := by
    rw [bv64_add_toNat (by rw [hop3, show (2 : BitVec 64).toNat = 2 from rfl]; omega),
      hop3, show (2 : BitVec 64).toNat = 2 from rfl]
  have hp0 : pkO0.take ((op2 + litLen).toNat + 1) =
      dstL.take (op2 + litLen).toNat ++ [UInt8.ofNat (off.toNat % 256)] := by
    rw [hpkO0, toBytes1_bv8, lz4_compress_off_lo]
    exact take_add1_splice dstL (op2 + litLen).toNat _ (by omega)
  have hp1 : pkO1.take (((op2 + litLen) + 1).toNat + 1) =
      pkO0.take ((op2 + litLen) + 1).toNat ++ [UInt8.ofNat (off.toNat / 256)] := by
    rw [hpkO1, toBytes1_bv8, lz4_compress_off_hi _ (hoffNat ▸ hmref65)]
    exact take_add1_splice pkO0 ((op2 + litLen) + 1).toNat _ (by omega)
  rw [hop21] at hp1
  refine ⟨hop4, ?_⟩
  rw [← hop3, show (op2 + litLen).toNat + 2 = (op2 + litLen).toNat + 1 + 1 from rfl,
    hp1, hp0, List.append_assoc]; rfl

private theorem lz4_emit_seq_eq {src dstCur dst2 dstL dst5 : List UInt8}
    {srcLen anchor ip outPos op2 op5 m off litLen : BitVec 64}
    (hsrcLe : srcLen.toNat ≤ src.length) (hancIp : anchor.toNat ≤ ip.toNat)
    (hipmLe : ip.toNat + m.toNat ≤ srcLen.toNat) (hmGe4 : 4 ≤ m.toNat)
    (hlitLen : litLen.toNat = ip.toNat - anchor.toNat) (hoffLt : off.toNat < 65536)
    (hdst2Take : dst2.take op2.toNat = dstCur.take outPos.toNat ++
      [UInt8.ofNat ((min litLen.toNat 15) * 16 + min (m.toNat - 4) 15)] ++
      (if 15 ≤ litLen.toNat then lz4WriteExtLen (litLen.toNat - 15) else []))
    (hdstLPref : dstL.take (op2.toNat + litLen.toNat) =
      dst2.take op2.toNat ++ (src.drop anchor.toNat).take litLen.toNat)
    (hdst5Take : dst5.take op5.toNat = dstL.take (op2.toNat + litLen.toNat) ++
      [UInt8.ofNat (off.toNat % 256), UInt8.ofNat (off.toNat / 256)] ++
      (if 15 ≤ m.toNat - 4 then lz4WriteExtLen (m.toNat - 4 - 15) else [])) :
    dst5.take op5.toNat = dstCur.take outPos.toNat ++
      lz4EncodeSeq (((src.take srcLen.toNat).drop anchor.toNat).take (ip.toNat - anchor.toNat))
        (some (off.toNat, m.toNat)) := by
  let srcSlice := src.take srcLen.toNat
  have hlitsEq : (srcSlice.drop anchor.toNat).take (ip.toNat - anchor.toNat) =
      (src.drop anchor.toNat).take litLen.toNat := by
    dsimp only [srcSlice]; rw [List.drop_take, List.take_take, hlitLen, Nat.min_eq_left (by omega)]
  have hlitsLen : ((srcSlice.drop anchor.toNat).take (ip.toNat - anchor.toNat)).length =
      litLen.toNat := by
    rw [List.length_take_of_le (by rw [List.length_drop, List.length_take_of_le hsrcLe]; omega)]
    omega
  rw [hdst5Take, hdstLPref, ← hlitsEq, hdst2Take]
  dsimp only [lz4EncodeSeq]; rw [hlitsLen]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  congr 1
  rw [u8_tok_eq_or _ _ (Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by decide))
      (Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by decide)),
    Nat.mod_eq_of_lt (by omega : off.toNat / 256 < 256)]

private theorem lz4_emit_plan_bounds {dstCur : List UInt8}
    {srcLen dstCap anchor ip outPos m litLen mlAdj : BitVec 64} {dstLen : Nat}
    (hsrcMax : srcLen.toNat ≤ 2113929216)
    (hdstCap : lz4MaxCompressedSize srcLen.toNat ≤ dstCap.toNat)
    (hdstLe : dstCap.toNat ≤ dstLen) (hdstCurLen : dstCur.length = dstLen)
    (hancIp : anchor.toNat ≤ ip.toNat) (hmGe4 : 4 ≤ m.toNat)
    (hipmLe : ip.toNat + m.toNat ≤ srcLen.toNat)
    (houtBound : outPos.toNat ≤ anchor.toNat + anchor.toNat / 255)
    (hlitEq : litLen = ip - anchor) (hmlEq : mlAdj = m - 4) :
    let litExt := if 15 ≤ litLen.toNat then lz4WriteExtLen (litLen.toNat - 15) else []
    let mlExt := if 15 ≤ mlAdj.toNat then lz4WriteExtLen (mlAdj.toNat - 15) else []
    outPos.toNat + 1 ≤ dstCur.length ∧
    (outPos.toNat + 1) + litExt.length ≤ dstLen ∧
    (outPos.toNat + 1) + litExt.length < 2 ^ 64 ∧
    (outPos.toNat + 1) + litExt.length + litLen.toNat + 2 + mlExt.length ≤
      ip.toNat + m.toNat + (ip.toNat + m.toNat) / 255 ∧
    (outPos.toNat + 1) + litExt.length + litLen.toNat + 2 + mlExt.length ≤ dstLen ∧
    (outPos.toNat + 1) + litExt.length + litLen.toNat + 2 + mlExt.length < 2 ^ 64 ∧
    (ip + m).toNat = ip.toNat + m.toNat := by
  intro litExt mlExt
  have hlitLen : litLen.toNat = ip.toNat - anchor.toNat := by rw [hlitEq, bv64_sub_toNat hancIp]
  have hmlAdj : mlAdj.toNat = m.toNat - 4 := by
    rw [hmlEq, bv64_sub_toNat (show (4 : BitVec 64).toNat ≤ m.toNat from hmGe4)]; rfl
  obtain ⟨hbOut, hbDst, hb64⟩ :=
    lz4_compress_emit_bounds hsrcMax hdstCap (hdstCurLen ▸ hdstLe) hancIp hmGe4 hipmLe houtBound
  have hlitExtLen : litExt.length = if 15 ≤ ip.toNat - anchor.toNat then
      (lz4WriteExtLen (ip.toNat - anchor.toNat - 15)).length else 0 := by
    dsimp only [litExt]; rw [hlitLen]; split <;> simp
  have hmlExtLen : mlExt.length =
      if 19 ≤ m.toNat then (lz4WriteExtLen (m.toNat - 19)).length else 0 := by
    dsimp only [mlExt]; rw [hmlAdj]
    by_cases hm19 : 19 ≤ m.toNat
    · simp [hm19, show 15 ≤ m.toNat - 4 by omega, show m.toNat - 4 - 15 = m.toNat - 19 by omega]
    · simp [hm19, show ¬ 15 ≤ m.toNat - 4 by omega]
  rw [← hlitExtLen, ← hmlExtLen, ← hlitLen] at hbOut
  rw [hdstCurLen] at hbDst
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, bv64_add_toNat (by omega)⟩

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
      dst5.length = dstLen → (ip + m).toNat ≤ srcLen.toNat →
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
  let off : BitVec 64 := ip - mref
  let litLen : BitVec 64 := ip - anchor
  let mlAdj : BitVec 64 := m - 4
  have hlitLen : litLen.toNat = ip.toNat - anchor.toNat := bv64_sub_toNat hancIp
  have hmlAdj : mlAdj.toNat = m.toNat - 4 :=
    bv64_sub_toNat (show (4 : BitVec 64).toNat ≤ m.toNat from hmGe4)
  have hoffNat : off.toNat = ip.toNat - mref.toNat := bv64_sub_toNat (Nat.le_of_lt hmrefLt)
  obtain ⟨htokBound, hbL1, hbL2, hbOutAll, hbDstAll, hb64All, hipm⟩ :=
    lz4_emit_plan_bounds hsrcMax hdstCap hdstLe hdstCurLen hancIp hmGe4 hipmLe houtBound
      (litLen := litLen) (mlAdj := mlAdj) rfl rfl
  let litExtBytes := if 15 ≤ litLen.toNat then lz4WriteExtLen (litLen.toNat - 15) else []
  let mlExtBytes := if 15 ≤ mlAdj.toNat then lz4WriteExtLen (mlAdj.toNat - 15) else []
  let frame := bytes srcPtr src ⋆ array (t := i32) workPtr pk1 ⋆
    region (workPtr + 16384#64) (wbLen - 16384) ⋆ R
  dsimp only [lz4CompressEmitExpr, mkBin, mkCmp, mkTrunc]
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := [i64])
        (fun (lb, ()) ml => ml = mem ∧ lb = if litLen.toNat < 15 then litLen else 15#64)
        (fun _ (lb, ()) ml ⟨hmlLb, hlb⟩ => ?_)
        (fun _ _ => by
          sym =>
            fsteps_nogrp
            · tactic => exact ⟨rfl, lz4_clamp15_ge hc⟩
            · tactic => exact ⟨rfl, lz4_clamp15_lt hc⟩)
    · tactic =>
        rw [hmlLb]; subst hlb
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join_group (ts := [i64])
              (fun (mb, ()) ml => ml = mem ∧ mb = if mlAdj.toNat < 15 then mlAdj else 15#64)
              (fun _ (mb, ()) ml ⟨hmlMb, hmb⟩ => ?_)
              (fun _ _ => by
                sym =>
                  fsteps_nogrp
                  · tactic => exact ⟨rfl, lz4_clamp15_ge hc⟩
                  · tactic => exact ⟨rfl, lz4_clamp15_lt hc⟩)
          · tactic =>
              rw [hmlMb]; subst hmb
              sym =>
                fsteps_nogrp
                ftactic =>
                  rename_i pkTok pkTokH hpkTokLen hmTok
                  obtain ⟨hop1, hpkTokTake⟩ :=
                    lz4_emit_tok_splice (litLen := litLen) (mlAdj := mlAdj) htokBound
                      (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hbL2)
                  rw [← pkTokH, hmlAdj] at hpkTokTake
                  refine lz4_write_ext_or_skip_wp hWriteExt frame
                    (dstCur := pkTok) (outStart := outPos.toNat + 1) (extBytes := litExtBytes)
                    (hpkTokLen.trans hdstCurLen) hop1 hpkTokTake hbL1 hdstFit hbL2
                    (fun hge15 => by
                      dsimp only [litExtBytes]
                      rw [ite_eq_left hge15,
                        bv64_sub_toNat (show (15 : BitVec 64).toNat ≤ _ from hge15)]
                      rfl)
                    (fun hlt15 => ite_eq_right (Nat.not_le_of_lt hlt15))
                    (by dsimp only [frame]; framecalc using hmTok)
                    (fun op2 dst2 m2 hdst2Len hop2 hdst2Take hm2' => ?_)
                  dsimp only
                  have hop2LitLe : op2.toNat + litLen.toNat + 2 ≤ dstLen := by
                    rw [hop2]; exact Nat.le_trans (Nat.le_add_right _ _) hbDstAll
                  sym =>
                    ftactic =>
                      refine wp_loop_inv (ts := [i64])
                        (fun (li, ()) mlL => ∃ dstL : List UInt8,
                          dstL.length = dstLen ∧ li.toNat ≤ litLen.toNat ∧
                          dstL.take (op2.toNat + li.toNat) =
                            dst2.take op2.toNat ++ (src.drop anchor.toNat).take li.toNat ∧
                          (bytes srcPtr src ⋆ bytes dstPtr dstL ⋆ array (t := i32) workPtr pk1 ⋆
                            region (workPtr + 16384#64) (wbLen - 16384) ⋆ R) mlL)
                        (fun (li, ()) _ => litLen.toNat - li.toNat)
                        (fun _ _ => ?_) (fun _ (li, ()) mlL hiLit _ => ?_)
                      · sym =>
                          fsteps
                          tactic =>
                            exact ⟨dst2, hdst2Len, Nat.zero_le _, by simp, by
                              dsimp only [frame] at hm2'; framecalc using hm2'⟩
                      · rcases hiLit with ⟨dstL, hdstLLen, hliLe, hdstLPref, hmL⟩
                        have hdstLLt64 : dstL.length ≤ 2 ^ 64 := hdstLLen ▸ hdstFit
                        sym =>
                          fsteps_nogrp
                          · tactic => exact (ProofKit.bv64_step1_bv hc).2.2.1
                          · tactic =>
                              rename_i ldL _mL' dstL' hdstL' hlenL' hmL'
                              exact ⟨dstL', hlenL'.trans hdstLLen,
                                (ProofKit.bv64_step1_bv hc).2.1,
                                hdstL' ▸ (lz4_emit_lit_step hsrcLe hancIp
                                  (Nat.le_trans (Nat.le_add_right _ _) hipmLe) hlitLen
                                  (Nat.le_trans (Nat.le_add_right _ 2) hop2LitLe) hdstFit
                                  hdstLLen hc hdstLPref).2.2,
                                by framecalc using hmL'⟩
                          · tactic =>
                              have hlieq := ProofKit.nat_eq_of_le_not_lt hliLe hc
                              have hoff64 : op2.toNat + litLen.toNat + 2 < 2 ^ 64 :=
                                Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (hop2.symm ▸ hb64All)
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  rename_i pkO0 pkO0H hpkO0Len hmO0 _mO1 pkO1 pkO1H hpkO1Len hmO1
                                  obtain ⟨hop4, hpkO1Take⟩ := lz4_emit_off16_pref hdstLLen
                                    hpkO0Len hop2LitLe hoff64 hoffNat hmref65 pkO0H pkO1H
                                  refine lz4_write_ext_or_skip_wp hWriteExt frame
                                    (dstCur := pkO1) (outStart := op2.toNat + litLen.toNat + 2)
                                    (extBytes := mlExtBytes)
                                    (hpkO1Len.trans (hpkO0Len.trans hdstLLen)) hop4 hpkO1Take
                                    (hop2.symm ▸ hbDstAll) hdstFit (hop2.symm ▸ hb64All)
                                    (fun hge15M => by
                                      dsimp only [mlExtBytes]
                                      rw [ite_eq_left hge15M,
                                        bv64_sub_toNat
                                          (show (15 : BitVec 64).toNat ≤ _ from hge15M)]
                                      rfl)
                                    (fun hlt15M => ite_eq_right (Nat.not_le_of_lt hlt15M))
                                    (by dsimp only [frame]; framecalc using hmO1)
                                    (fun op5 dst5 m5 hdst5Len hop5 hdst5Take hm5 => ?_)
                                  have hseqAll := lz4_emit_seq_eq hsrcLe hancIp hipmLe hmGe4
                                    hlitLen (hoffNat ▸ hmref65) hdst2Take (hlieq ▸ hdstLPref)
                                    (by dsimp only [mlExtBytes] at hdst5Take
                                        rwa [hmlAdj] at hdst5Take)
                                  dsimp only
                                  sym =>
                                    fsteps_nogrp
                                    tactic =>
                                      refine hNext dst5 m5 op5 hdst5Len (hipm.symm ▸ hipmLe)
                                        (by rw [hop5, hop2, hipm]; exact hbOutAll)
                                        (fun encTail hTail => lz4_compress_emit_encodes
                                          (by rw [List.length_take_of_le hsrcLe]; exact hipmLe)
                                          hancIp hmGe4 (hoffNat ▸ Nat.sub_pos_of_lt hmrefLt)
                                          (hoffNat ▸ hmref65) (hoffNat ▸ Nat.sub_le _ _)
                                          (fun k hk => by
                                            rw [hoffNat, Nat.sub_sub_self (Nat.le_of_lt hmrefLt)]
                                            exact hMatchK k hk)
                                          hEncInv (hipm ▸ hTail) hseqAll)
                                        (by dsimp only [frame] at hm5; framecalc using hm5)
                                all_goals tactic =>
                                  try rename_i pkO0 _ hpkO0Len _; try rw [hpkO0Len]
                                  first
                                  | exact (lz4_emit_off16_bnds hop2LitLe hoff64 hdstLLen).1
                                  | exact (lz4_emit_off16_bnds hop2LitLe hoff64 hdstLLen).2
                          all_goals tactic =>
                            first
                            | exact (lz4_emit_lit_step hsrcLe hancIp
                                (Nat.le_trans (Nat.le_add_right _ _) hipmLe) hlitLen
                                (Nat.le_trans (Nat.le_add_right _ 2) hop2LitLe) hdstFit
                                hdstLLen hc hdstLPref).1
                            | exact (lz4_emit_lit_step hsrcLe hancIp
                                (Nat.le_trans (Nat.le_add_right _ _) hipmLe) hlitLen
                                (Nat.le_trans (Nat.le_add_right _ 2) hop2LitLe) hdstFit
                                hdstLLen hc hdstLPref).2.1

private theorem lz4_compress_small_post {src dst dst' wb : List UInt8}
    {srcPtr srcLen dstPtr dstCap workPtr : BitVec 64}
    {R : Mem 64 → Prop} {m' : Mem 64} {Q : Tup Val [i64] → Mem 64 → Prop}
    (hsrcLe : srcLen.toNat ≤ src.length)
    (hdstCap : lz4MaxCompressedSize srcLen.toNat ≤ dstCap.toNat)
    (hm' : (bytes srcPtr src ⋆ (bytes dstPtr dst' ⋆ (bytes workPtr wb ⋆ R))) m')
    (hlen' : dst'.length = dst.length)
    (htake' : dst'.take ((0 : BitVec 64).toNat + (lz4EncodeSeq
        ((src.drop (0 : BitVec 64).toNat).take srcLen.toNat) none).length) =
      dst.take (0 : BitVec 64).toNat ++ lz4EncodeSeq
        ((src.drop (0 : BitVec 64).toNat).take srcLen.toNat) none)
    (hQ : ∀ ret dst' wb' m', dst'.length = dst.length → wb'.length = wb.length →
      ret.toNat ≤ lz4MaxCompressedSize srcLen.toNat →
      Lz4Encodes [] (src.take srcLen.toNat) (dst'.take ret.toNat) →
      (bytes srcPtr src ⋆ bytes dstPtr dst' ⋆ bytes workPtr wb' ⋆ R) m' → Q (ret, ()) m') :
    Q (0 + BitVec.ofNat 64 (lz4EncodeSeq
      ((src.drop (0 : BitVec 64).toNat).take srcLen.toNat) none).length, ()) m' := by
  have hseqLen := lz4EncodeSeq_none_len (src.take srcLen.toNat)
  rw [List.length_take_of_le hsrcLe] at hseqLen
  dsimp only [lz4MaxCompressedSize] at hdstCap
  have hlenOut : (0 + BitVec.ofNat 64 (lz4EncodeSeq
      ((src.drop (0 : BitVec 64).toNat).take srcLen.toNat) none).length).toNat =
      (lz4EncodeSeq (src.take srcLen.toNat) none).length := by
    have h0 : (0 : BitVec 64).toNat = 0 := rfl
    rw [h0, List.drop_zero, BitVec.toNat_add, h0, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  have htk : dst'.take (lz4EncodeSeq (src.take srcLen.toNat) none).length =
      lz4EncodeSeq (src.take srcLen.toNat) none := by
    simpa [show (0 : BitVec 64).toNat = 0 from rfl] using htake'
  exact hQ _ dst' wb m' hlen' rfl (by rw [hlenOut]; dsimp only [lz4MaxCompressedSize]; omega)
    (by rw [hlenOut, htk]; exact Lz4Encodes.final [] (src.take srcLen.toNat))
    (by framecalc using hm')

private theorem lz4_compress_small_bnds {src dst : List UInt8} {srcLen dstCap : BitVec 64}
    (hsrcLe : srcLen.toNat ≤ src.length)
    (hdstCap : lz4MaxCompressedSize srcLen.toNat ≤ dstCap.toNat)
    (hdstLe : dstCap.toNat ≤ dst.length) :
    (0 : BitVec 64).toNat +
      (lz4EncodeSeq ((src.drop (0 : BitVec 64).toNat).take srcLen.toNat) none).length ≤ dst.length ∧
    (0 : BitVec 64).toNat +
      (lz4EncodeSeq ((src.drop (0 : BitVec 64).toNat).take srcLen.toNat) none).length < 2 ^ 64 := by
  have hseqLen := lz4EncodeSeq_none_len (src.take srcLen.toNat)
  rw [List.length_take_of_le hsrcLe] at hseqLen; dsimp only [lz4MaxCompressedSize] at hdstCap
  rw [show (0 : BitVec 64).toNat = 0 from rfl, List.drop_zero]
  have := dstCap.isLt; exact ⟨by omega, by omega⟩

private theorem lz4_compress_cand_base_eq {src : List UInt8} {srcLen ip mref matched : BitVec 64}
    (hsrcLe : srcLen.toNat ≤ src.length) (hipm4 : ip.toNat + 4 ≤ srcLen.toNat)
    (hMatch : matched ≠ 0#64 → mref.toNat < ip.toNat ∧ ip.toNat - mref.toNat < 65536 ∧
      BitVec.ofInt 32 (Int.ofBytes ((src.drop mref.toNat).take 4)) =
        BitVec.ofInt 32 (Int.ofBytes ((src.drop ip.toNat).take 4))) (hne0 : matched ≠ 0#64) :
    mref.toNat < ip.toNat ∧ ip.toNat - mref.toNat < 65536 ∧
    ∀ k < 4, (src.take srcLen.toNat)[mref.toNat + k]? = (src.take srcLen.toNat)[ip.toNat + k]? := by
  rcases hMatch hne0 with ⟨hmrefLt, hmref65, hmrefBytes⟩
  have heq := bv32_ofInt_ofBytes_take4_eq (by omega) (by omega) hmrefBytes
  refine ⟨hmrefLt, hmref65, fun k hk => ?_⟩
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega)]; exact heq k hk

private def Lz4CompLoopInv (srcPtr srcLen dstPtr workPtr : BitVec 64) (src : List UInt8)
    (dstLen wbLen : Nat) (R : Mem 64 → Prop) (anchor ip outPos : BitVec 64) (ml : Mem 64) : Prop :=
  ∃ (dstCur : List UInt8) (wsCur : List (BitVec 32)),
    dstCur.length = dstLen ∧ wsCur.length = 4096 ∧ anchor.toNat ≤ ip.toNat ∧
    ip.toNat ≤ srcLen.toNat ∧ outPos.toNat ≤ anchor.toNat + anchor.toNat / 255 ∧
    (∀ encTail : List UInt8,
      Lz4Encodes ((src.take srcLen.toNat).take anchor.toNat)
        ((src.take srcLen.toNat).drop anchor.toNat) encTail →
      Lz4Encodes [] (src.take srcLen.toNat) (dstCur.take outPos.toNat ++ encTail)) ∧
    (bytes srcPtr src ⋆ bytes dstPtr dstCur ⋆ array (t := i32) workPtr wsCur ⋆
      region (workPtr + 16384#64) (wbLen - 16384) ⋆ R) ml

private theorem lz4_compress_emit_cont_pred {src dst5 : List UInt8} {wsCur pk1 : List (BitVec 32)}
    {srcPtr srcLen dstPtr workPtr ip m op5 : BitVec 64} {dstLen wbLen : Nat}
    {R : Mem 64 → Prop} {m5 : Mem 64} (hwsCurLen : wsCur.length = 4096)
    (hpk1 : pk1.length = wsCur.length) (hdst5Len : dst5.length = dstLen)
    (hipmLe' : (ip + m).toNat ≤ srcLen.toNat)
    (hop5B : op5.toNat ≤ (ip + m).toNat + (ip + m).toNat / 255)
    (hEnc5 : ∀ encTail : List UInt8,
      Lz4Encodes ((src.take srcLen.toNat).take (ip + m).toNat)
        ((src.take srcLen.toNat).drop (ip + m).toNat) encTail →
      Lz4Encodes [] (src.take srcLen.toNat) (dst5.take op5.toNat ++ encTail))
    (hm5 : (bytes srcPtr src ⋆ bytes dstPtr dst5 ⋆ array (t := i32) workPtr pk1 ⋆
      region (workPtr + 16384#64) (wbLen - 16384) ⋆ R) m5)
    (hipmLe : ip.toNat + m.toNat ≤ srcLen.toNat) (hipLim : ip.toNat < srcLen.toNat - 5)
    (hmGe4 : 4 ≤ m.toNat) :
    (srcLen.toNat - 5 - (ip + m).toNat < srcLen.toNat - 5 - ip.toNat) ∧
    Lz4CompLoopInv srcPtr srcLen dstPtr workPtr src dstLen wbLen R (ip + m) (ip + m) op5 m5 := by
  have hipmEq := bv64_add_toNat (Nat.lt_of_le_of_lt hipmLe srcLen.isLt)
  exact ⟨by rw [hipmEq]; omega, ⟨dst5, pk1, hdst5Len, hpk1.trans hwsCurLen, Nat.le_refl _,
    hipmLe', hop5B, hEnc5, by framecalc using hm5⟩⟩

private theorem lz4_ext {src : List UInt8} {srcLen ip mref m cont : BitVec 64}
    {w : BitVec 32} {ld1 ld2 : BitVec 8} (hmrefLt : mref.toNat < ip.toNat)
    (hmrefM : mref.toNat + m.toNat < src.length) (hipM : ip.toNat + m.toNat < src.length)
    (hipmLt : ip.toNat + m.toNat < srcLen.toNat - 5) (hmGe4 : 4 ≤ m.toNat)
    (hsrcLt : srcLen.toNat < 2 ^ 64) (hw : mref = BitVec.setWidth 64 w)
    (hld1 : ld1 = BitVec.ofInt 8 (Int.ofBytes ((src.drop (BitVec.setWidth 64 w + m).toNat).take 1)))
    (hld2 : ld2 = BitVec.ofInt 8 (Int.ofBytes ((src.drop (ip + m).toNat).take 1)))
    (heq : BitVec.setWidth 32 ld1 = BitVec.setWidth 32 ld2)
    (hMatchK : ∀ k < m.toNat,
      (src.take srcLen.toNat)[mref.toNat + k]? = (src.take srcLen.toNat)[ip.toNat + k]?)
    (hcne : cont ≠ 0#64) :
    4 ≤ (m + 1).toNat ∧ ip.toNat + (m + 1).toNat ≤ srcLen.toNat ∧
    (∀ k < (m + 1).toNat,
      (src.take srcLen.toNat)[mref.toNat + k]? = (src.take srcLen.toNat)[ip.toNat + k]?) ∧
    srcLen.toNat - 5 - (ip.toNat + (m + 1).toNat) + (if cont = 0#64 then 0 else 1) <
      srcLen.toNat - 5 - (ip.toNat + m.toNat) + 1 := by
  have hm1 : (m + 1).toNat = m.toNat + 1 := bv64_add1_toNat (by omega)
  exact ⟨by rw [hm1]; omega, by rw [hm1]; omega,
    fun _ hk => lz4_compress_ext_byte_extend hmrefLt hmrefM hipM hipmLt hw hld1 hld2 heq hMatchK hk,
    by rw [hm1, ite_eq_right hcne]; omega⟩

private theorem lz4_match_ext_emit_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hWriteExt : Env.Has Γ "lz4_write_ext" lz4WriteExtSpec)
    {J2 JsIf : Tup Val [i64, i64, i64] → Mem 64 → Prop}
    {srcPtr srcLen dstPtr dstCap workPtr anchor ip outPos : BitVec 64} {w : BitVec 32}
    {src dstCur : List UInt8} {dstLen wbLen : Nat} {wsCur pk1 : List (BitVec 32)}
    {R : Mem 64 → Prop} {mrefExpr : Mem 64} (hsrcMax : srcLen.toNat ≤ 2113929216)
    (hsrcLe : srcLen.toNat ≤ src.length) (hsrcFit : src.length ≤ 2 ^ 64)
    (hdstCap : lz4MaxCompressedSize srcLen.toNat ≤ dstCap.toNat) (hdstLe : dstCap.toNat ≤ dstLen)
    (hdstCurLen : dstCur.length = dstLen) (hdstFit : dstLen ≤ 2 ^ 64)
    (hwsCurLen : wsCur.length = 4096) (hpk1 : pk1.length = wsCur.length)
    (hancIp : anchor.toNat ≤ ip.toNat) (hipLim : ip.toNat < srcLen.toNat - 5)
    (houtBound : outPos.toNat ≤ anchor.toNat + anchor.toNat / 255)
    (hmrefLt : (BitVec.setWidth 64 w).toNat < ip.toNat)
    (hmref65 : ip.toNat - (BitVec.setWidth 64 w).toNat < 65536)
    (hmBase : ∀ k < 4, (src.take srcLen.toNat)[(BitVec.setWidth 64 w).toNat + k]? =
      (src.take srcLen.toNat)[ip.toNat + k]?)
    (hEncInv : ∀ t : List UInt8,
      Lz4Encodes ((src.take srcLen.toNat).take anchor.toNat)
        ((src.take srcLen.toNat).drop anchor.toNat) t →
      Lz4Encodes [] (src.take srcLen.toNat) (dstCur.take outPos.toNat ++ t))
    (hmPost : (bytes srcPtr src ⋆ bytes dstPtr dstCur ⋆ array (t := i32) workPtr pk1 ⋆
      region (workPtr + 16384#64) (wbLen - 16384) ⋆ R) mrefExpr)
    (hJsIf : ∀ ys m', J2 ys m' → JsIf ys m')
    (ih2 : ∀ (ys : Tup Val [i64, i64, i64]) (m' : Mem 64),
      srcLen.toNat - 5 - ys.2.1.toNat < srcLen.toNat - 5 - ip.toNat →
      Lz4CompLoopInv srcPtr srcLen dstPtr workPtr src dstLen wbLen R
        ys.1 ys.2.1 ys.2.2.1 m' → J2 ys m') :
    wp Γ Q X (lz4MatchExtEmitExpr srcPtr dstPtr anchor ip outPos (BitVec.setWidth 64 w)
      (srcLen - 5) JsIf) mrefExpr := by
  let srcSlice := src.take srcLen.toNat; let mref := BitVec.setWidth 64 w
  dsimp only [lz4MatchExtEmitExpr, mkBin, mkCmp]
  sym =>
    ftactic =>
      refine wp_loop_inv (ts := [i64, i64])
        (fun (m, _cont, ()) ml4 =>
          ml4 = mrefExpr ∧ 4 ≤ m.toNat ∧ ip.toNat + m.toNat ≤ srcLen.toNat ∧
          (∀ k < m.toNat, srcSlice[mref.toNat + k]? = srcSlice[ip.toNat + k]?))
        (fun (m, cont, ()) _ =>
          (srcLen.toNat - 5) - (ip.toNat + m.toNat) + (if cont = 0#64 then 0 else 1))
        (fun _ _ => by
          sym => fsteps; tactic =>
            exact ⟨rfl, by decide, by rw [show (4 : BitVec 64).toNat = 4 from rfl]; omega, hmBase⟩)
        (fun _ (m, cont, ()) ml4 ⟨rfl, hmGe4, hipmLe, hMatchK⟩ ihM => ?_)
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hcne : cont ≠ 0#64 := hc
            refine wp_join_group (ts := [i64, i64])
              (fun (m', c', ()) ml => lz4MatchExtPred srcSlice srcLen ip mref ml4 m m' c' ml)
              (fun _ (m', c', ()) ml ⟨hml, hG, hL, hK, hMs⟩ =>
                ihM (m', c', ()) ml (by dsimp only; rw [ite_eq_right hcne]; exact hMs)
                  ⟨hml, hG, hL, hK⟩)
              (fun JsM hJsM => by
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      obtain ⟨hipmLt, hmrefM, hipM, hloadW⟩ :=
                        lz4_ext_facts hsrcMax hsrcLe hmrefLt hmGe4 hipmLe rfl hc
                      have hloadIp : (ip + m).toNat + 1 ≤ src.length := by
                        rw [bv64_add_toNat (by have := srcLen.isLt; omega)]; exact hipM
                      refine wp_join_group (ts := [i64, i64])
                        (fun (m', c', ()) ml =>
                          lz4MatchExtPred srcSlice srcLen ip mref ml4 m m' c' ml)
                        (fun _ (m', c', ()) ml h => hJsM _ _ h)
                        (fun _ _ => by
                          sym =>
                            fsteps_nogrp
                            · tactic =>
                                exact ⟨rfl, lz4_ext hmrefLt hmrefM hipM hipmLt hmGe4 srcLen.isLt
                                  rfl rfl rfl hc hMatchK hcne⟩
                            · tactic => exact ⟨rfl, hmGe4, hipmLe, hMatchK, by simp⟩)
                  · tactic => exact ⟨rfl, hmGe4, hipmLe, hMatchK, by simp⟩)
        · tactic =>
            exact lz4_compress_emit_wp hWriteExt hsrcMax hsrcLe hsrcFit hdstCap hdstLe
              hdstCurLen hdstFit hancIp hmGe4 hipmLe houtBound hmrefLt hmref65 hMatchK hEncInv
              hmPost fun dst5 m5 op5 hdst5Len hipmLe' hop5B hEnc5 hm5 =>
                let ⟨hDec, hInv⟩ := lz4_compress_emit_cont_pred hwsCurLen hpk1 hdst5Len hipmLe'
                  hop5B hEnc5 hm5 hipmLe hipLim hmGe4
                hJsIf _ _ (ih2 (ip + m, ip + m, op5, ()) m5 hDec hInv)

private theorem lz4_compress_final_emit_post {src dst dstCur dst' wb : List UInt8}
    {srcPtr srcLen dstPtr dstCap workPtr anchor outPos : BitVec 64} {wsCur : List (BitVec 32)}
    {R : Mem 64 → Prop} {m' : Mem 64} {Q : Post [i64]} (hsrcMax : srcLen.toNat ≤ 2113929216)
    (hsrcLe : srcLen.toNat ≤ src.length)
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
        (srcLen - anchor).toNat) none) (hlen' : dst'.length = dstCur.length)
    (hmWreg : (array (t := i32) workPtr wsCur ⋆ region (workPtr + 16384#64) (wb.length - 16384) ⋆
      (bytes srcPtr src ⋆ bytes dstPtr dst' ⋆ R)) m') :
    Q (outPos + BitVec.ofNat 64 (lz4EncodeSeq
      ((src.drop anchor.toNat).take (srcLen - anchor).toNat) none).length, ()) m' := by
  let srcSlice := src.take srcLen.toNat
  obtain ⟨htakeEq, hmaxF, _, h64F⟩ :=
    lz4_compress_final_facts hsrcMax hsrcLe hdstCap hdstLe hancLe houtBound
  have hlenOut : (outPos + BitVec.ofNat 64 (lz4EncodeSeq
      ((src.drop anchor.toNat).take (srcLen - anchor).toNat) none).length).toNat =
      outPos.toNat + (lz4EncodeSeq (srcSlice.drop anchor.toNat) none).length := by
    rw [htakeEq, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h64F), Nat.mod_eq_of_lt h64F]
  have hEncAll : Lz4Encodes [] srcSlice
      (dst'.take (outPos.toNat + (lz4EncodeSeq (srcSlice.drop anchor.toNat) none).length)) := by
    rw [htakeEq] at htake'
    change Lz4Encodes [] srcSlice
      (dst'.take (outPos.toNat + (lz4EncodeSeq (srcSlice.drop anchor.toNat) none).length))
    rw [htake']; exact hEncInv _ (Lz4Encodes.final _ _)
  obtain ⟨wb', hwbLen, hmRe⟩ := lz4_compress_work_rejoin hwbGe hworkFit hwsLen hmWreg
  exact hQ _ dst' wb' m' (hlen'.trans hdstCurLen) hwbLen (hlenOut ▸ hmaxF)
    (hlenOut ▸ hEncAll) (by framecalc using hmRe)

private theorem lz4_compress_need_false {srcLen dstCap : BitVec 64}
    (hsrcMax : srcLen.toNat ≤ 2113929216)
    (hdstCap : lz4MaxCompressedSize srcLen.toNat ≤ dstCap.toNat)
    (hc : dstCap.toNat < (srcLen.toNat + (srcLen / 255).toNat + BitVec.toNat (16 : BitVec 64)) %
      2 ^ 64) : False := by
  have hlt : srcLen.toNat + srcLen.toNat / 255 + 16 < 2 ^ 64 := by
    have := Nat.div_le_self srcLen.toNat 255; omega
  rw [show (srcLen / 255).toNat = srcLen.toNat / 255 from BitVec.toNat_udiv,
    show BitVec.toNat (16 : BitVec 64) = 16 from rfl, Nat.mod_eq_of_lt hlt] at hc
  dsimp only [lz4MaxCompressedSize] at hdstCap; omega

private theorem lz4_comp_ip_lt_lim {srcLen anchor ip : BitVec 64}
    (hsrcMax : srcLen.toNat ≤ 2113929216) (hge13 : 13 ≤ srcLen.toNat)
    (hancIp : anchor.toNat ≤ ip.toNat)
    (hc : ip.toNat < (2 ^ 64 - (5 : BitVec 64).toNat + srcLen.toNat) % 2 ^ 64) :
    ip.toNat < srcLen.toNat - 5 ∧ ip.toNat + 4 ≤ srcLen.toNat ∧
    (srcLen.toNat - 5 - (ip + 1).toNat < srcLen.toNat - 5 - ip.toNat) ∧
    anchor.toNat ≤ (ip + 1).toNat ∧ (ip + 1).toNat ≤ srcLen.toNat := by
  rw [show (5 : BitVec 64).toNat = 5 from rfl,
    ProofKit.raw_sub64_eq (by omega) (by omega)] at hc
  have hip1 : (ip + 1).toNat = ip.toNat + 1 := bv64_add1_toNat (by omega)
  exact ⟨hc, by omega, by rw [hip1]; omega, by rw [hip1]; omega, by rw [hip1]; omega⟩

private theorem lz4_comp_cand_diff {src : List UInt8} {srcLen ip : BitVec 64} {w : BitVec 32}
    (hsrcLe : srcLen.toNat ≤ src.length) (hipLim : ip.toNat < srcLen.toNat - 5)
    (hmrefLt : (BitVec.setWidth 64 w).toNat < ip.toNat)
    (hc : (2 ^ 64 - w.toNat % 2 ^ 64 + ip.toNat) % 2 ^ 64 < BitVec.toNat (65536 : BitVec 64)) :
    ip.toNat - (BitVec.setWidth 64 w).toNat < 65536 ∧
    (BitVec.setWidth 64 w).toNat + 4 ≤ src.length := by
  have hwEq := LeanQbe.T.FC.bv32_setWidth64_toNat w
  rw [hwEq] at hmrefLt ⊢
  rw [ProofKit.raw_sub64_mod_eq (Nat.le_of_lt hmrefLt) ip.isLt] at hc
  change ip.toNat - w.toNat < 65536 at hc
  exact ⟨hc, by omega⟩

theorem lz4CompressBlock_wp (Γ : Env)
    (hWriteExt : Env.Has Γ "lz4_write_ext" lz4WriteExtSpec)
    (hEmitFinal : Env.Has Γ "lz4_emit_final" lz4EmitFinalSpec) :
    ∀ xs m Q X, lz4CompressBlockSpec xs m Q X →
      Func.wp Γ lz4_compress_block_body xs m Q X := by
  rintro ⟨srcPtr, srcLen, dstPtr, dstCap, workPtr, workLen, ⟨⟩⟩ mem Q X
    ⟨src, dst, wb, R, hsrcMax, hsrcLe, hsrcFit, hdstCap, hdstLe, hdstFit,
      hworkLe, hworkFit, hm, hQ⟩
  unfold Func.wp lz4_compress_block_body
  sym =>
    fsteps_nogrp
    · tactic => exact False.elim (lz4_compress_need_false hsrcMax hdstCap hc)
    · ftactic =>
        refine wp_join_group (ts := [])
          (fun () ml1 => ml1 = mem ∧ (srcLen.toNat < 13 ∨ workLen.toNat < 16384))
          (fun _ () ml1 ⟨rfl, _⟩ => by
            sym =>
              fsteps_nogrp; fcall hEmitFinal; fsteps
              · tactic =>
                  rename_i dst' m' hlen' htake'
                  exact lz4_compress_small_post hsrcLe hdstCap hm hlen' htake' hQ
              · tactic => exact (lz4_compress_small_bnds hsrcLe hdstCap hdstLe).1
              · tactic => exact (lz4_compress_small_bnds hsrcLe hdstCap hdstLe).2)
          (fun _ _ => by
            sym =>
              fsteps_nogrp
              · tactic => exact ⟨rfl, Or.inl hc⟩
              · tactic => exact ⟨rfl, Or.inr hc⟩
              · tactic =>
                  have hge13 := Nat.le_of_not_lt (by assumption : ¬ srcLen.toNat < 13)
                  have hwbGe := Nat.le_trans
                    (Nat.le_of_not_lt (by assumption : ¬ workLen.toNat < 16384)) hworkLe
                  obtain ⟨ws0, hws0Len, hmArr0⟩ := lz4_compress_work_carve hwbGe hworkFit
                    (by framecalc using hm :
                      (bytes workPtr wb ⋆ (bytes srcPtr src ⋆ bytes dstPtr dst ⋆ R)) mem)
                  sym =>
                    ftactic =>
                      refine wp_loop_inv (ts := [i64])
                        (fun (hi, ()) ml1 => ∃ ws1 : List (BitVec 32),
                          ws1.length = 4096 ∧ hi.toNat ≤ 4096 ∧
                          (bytes srcPtr src ⋆ bytes dstPtr dst ⋆ array (t := i32) workPtr ws1 ⋆
                            region (workPtr + 16384#64) (wb.length - 16384) ⋆ R) ml1)
                        (fun (hi, ()) _ => 4096 - hi.toNat)
                        (fun _ _ => by
                          sym => fsteps; tactic =>
                            exact ⟨ws0, hws0Len, Nat.zero_le _, by framecalc using hmArr0⟩)
                        (fun _ (hi, ()) ml1 ⟨ws1, hws1Len, hhiLe, hm1⟩ _ => ?_)
                      sym =>
                        fsteps_nogrp
                        · tactic =>
                            exact (ProofKit.bv64_step1_of_lt (by decide : 4096 < 2 ^ 64) hc).2.2.1
                        · tactic =>
                            rename_i m_nxt pk _ hpk hm_nxt
                            exact ⟨pk, hpk.trans hws1Len,
                              (ProofKit.bv64_step1_of_lt (by decide : 4096 < 2 ^ 64) hc).2.1,
                              by framecalc using hm_nxt⟩
                        · tactic =>
                            have hsrc4 : 4 ≤ src.length :=
                              Nat.le_trans (by decide : 4 ≤ 13) (Nat.le_trans hge13 hsrcLe)
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                refine wp_loop_inv (ts := [i64, i64, i64])
                                  (fun (anchor, ip, outPos, ()) ml2 =>
                                    Lz4CompLoopInv srcPtr srcLen dstPtr workPtr src dst.length
                                      wb.length R anchor ip outPos ml2)
                                  (fun (_, ip, _, ()) _ => (srcLen.toNat - 5) - ip.toNat)
                                  (fun J2 hJ2 => by
                                    sym => fsteps; tactic =>
                                      rename_i pk0 _ hpk0 hm0'
                                      exact ⟨dst, pk0, rfl, hpk0.trans hws1Len, by decide,
                                        Nat.le_trans (by decide : 1 ≤ 13) hge13, by decide,
                                        fun _ hEnc => by simpa using hEnc, by framecalc using hm0'⟩)
                                  (fun J2 (anchor, ip, outPos, ()) ml2
                                    ⟨dstCur, wsCur, hdstCurLen, hwsCurLen, hancIp, hipSrc,
                                      houtBound, hEncInv, hm2⟩ ih2 => ?_)
                                sym =>
                                  fsteps_nogrp
                                  · tactic =>
                                      obtain ⟨hipLim, hipm4, hip1Var, hancIp1, hip1Le⟩ :=
                                        lz4_comp_ip_lt_lim hsrcMax hge13 hancIp hc
                                      let vip := BitVec.ofInt 32
                                        (Int.ofBytes ((src.drop ip.toNat).take 4))
                                      have hhLt := bv32_hash_shr20_lt4096 vip
                                      have hipSrc4 : ip.toNat + 4 ≤ src.length :=
                                        Nat.le_trans hipm4 hsrcLe
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            rename_i mref_expr pk1 _ hpk1 hm_post
                                            let hIdxNat : Nat :=
                                              ((vip * 2654435761#32) >>> 20).toNat
                                            have hhIdxLt : hIdxNat < wsCur.length := by
                                              rw [hwsCurLen]
                                              rwa [LeanQbe.T.FC.bv32_setWidth64_toNat] at hhLt
                                            let mref := BitVec.setWidth 64 wsCur[hIdxNat]
                                            refine wp_join_group (ts := [i64])
                                              (fun (matched, ()) ml3 => lz4MatchCandPred src ip mref
                                                vip mref_expr matched ml3)
                                              (fun _ (matched, ()) ml3 ⟨hml3Eq, hMatch⟩ => ?_)
                                              (fun Js hJs => ?_)
                                            · sym =>
                                                ftactic =>
                                                  refine wp_join_group (ts := [i64, i64, i64])
                                                    (fun ys m' => J2 ys m') (fun _ _ _ h => h)
                                                    (fun JsIf hJsIf => ?_)
                                                fsteps_nogrp
                                                · tactic =>
                                                    obtain ⟨hmrefLt, hmref65, hmBase⟩ :=
                                                      lz4_compress_cand_base_eq hsrcLe hipm4 hMatch
                                                        hc
                                                    subst hml3Eq
                                                    exact lz4_match_ext_emit_wp hWriteExt hsrcMax
                                                      hsrcLe hsrcFit hdstCap hdstLe hdstCurLen
                                                      hdstFit hwsCurLen hpk1 hancIp hipLim houtBound
                                                      hmrefLt hmref65 hmBase hEncInv
                                                      (by framecalc using hm_post) hJsIf ih2
                                                · tactic => exact hip1Var
                                                · tactic =>
                                                    subst hml3Eq
                                                    exact ⟨dstCur, pk1, hdstCurLen,
                                                      hpk1.trans hwsCurLen, hancIp1, hip1Le,
                                                      houtBound, hEncInv,
                                                      by framecalc using hm_post⟩
                                            · sym =>
                                                fsteps_nogrp
                                                · ftactic =>
                                                    have hmrefLt : mref.toNat < ip.toNat := by
                                                      dsimp only [mref, hIdxNat, vip]
                                                      rw [BitVec.toNat_setWidth]; exact hc
                                                    refine wp_join_group (ts := [i64])
                                                      (fun (v, ()) m => lz4MatchCandPred src ip mref
                                                        vip mref_expr v m)
                                                      (fun _ _ _ h => by
                                                        dsimp only [Blocks.get, wp, vals]
                                                        exact hJs _ _ h)
                                                      (fun Js1 hJs1 => by
                                                        sym =>
                                                          fsteps_nogrp
                                                          · ftactic =>
                                                              obtain ⟨hdiffLt, hmrefM⟩ :=
                                                                lz4_comp_cand_diff hsrcLe hipLim
                                                                  hmrefLt hc
                                                              have hmrefM' : mref.toNat + 4 ≤
                                                                  src.length := hmrefM
                                                              refine wp_join_group (ts := [i64])
                                                                (fun (v, ()) m =>
                                                                  lz4MatchCandPred src ip mref vip
                                                                    mref_expr v m)
                                                                (fun _ _ _ h => by
                                                                  dsimp only [Blocks.get, wp, vals]
                                                                  exact hJs1 _ _ h)
                                                                (fun _ _ => by
                                                                  sym =>
                                                                    fsteps_nogrp
                                                                    · tactic =>
                                                                        exact ⟨rfl, fun _ =>
                                                                          ⟨hmrefLt, hdiffLt, hc⟩⟩
                                                                    · tactic =>
                                                                        exact ⟨rfl, fun h0 =>
                                                                          absurd rfl h0⟩)
                                                          · tactic =>
                                                              exact ⟨rfl, fun h0 => absurd rfl h0⟩)
                                                · tactic => exact ⟨rfl, fun h0 => absurd rfl h0⟩
                                  · tactic =>
                                      have hancLe := Nat.le_trans hancIp hipSrc
                                      obtain ⟨_htakeEq, _, _hlenF, _h64F⟩ :=
                                        lz4_compress_final_facts hsrcMax hsrcLe hdstCap hdstLe
                                          hancLe houtBound
                                      sym =>
                                        fsteps_nogrp; fcall hEmitFinal; fsteps; tactic =>
                                          exact lz4_compress_final_emit_post hsrcMax hsrcLe hdstCap
                                            hdstLe hdstCurLen hancLe houtBound hworkFit hwsCurLen
                                            hwbGe hEncInv hQ (by assumption) (by assumption)
                                            (by framecalc using hm))

end LeanQbe.T.Examples.Codecs
