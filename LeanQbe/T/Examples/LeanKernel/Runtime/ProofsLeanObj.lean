/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.Spec
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import Kraken.Separation

/-! # WP Soundness & Two-Zone Preservation Proofs for `LeanObj` (`Runtime/ProofsLeanObj.lean`) -/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open scoped LeanQbe.T.FC

/-! ## 1. Pure `LeanObjHdr`, Bit-Packing & Region Helpers -/

public section

private theorem bv64_and_mask32 (w : BitVec 64) :
    w &&& 0xFFFFFFFF#64 = (w.setWidth 32).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by omega : w.toNat % 2 ^ 32 < 2 ^ 64)]

private theorem bv64_and_mask8 (w : BitVec 64) :
    w &&& 255#64 = (w.setWidth 8).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by omega : w.toNat % 2 ^ 8 < 2 ^ 64)]

theorem leanObjHdr_toWord_low32 (h : LeanObjHdr) :
    h.toWord &&& 0xFFFFFFFF#64 = h.rc.setWidth 64 := by
  rw [bv64_and_mask32]
  exact congrArg (BitVec.setWidth 64) (congrArg LeanObjHdr.rc (LeanObjHdr.fromWord_toWord h))

theorem leanObjHdr_toWord_other (h : LeanObjHdr) :
    (h.toWord >>> (48 : Nat)) &&& 255#64 = h.other.setWidth 64 := by
  rw [bv64_and_mask8]
  exact congrArg (BitVec.setWidth 64) (congrArg LeanObjHdr.other (LeanObjHdr.fromWord_toWord h))

theorem leanObjHdr_toWord_tag (h : LeanObjHdr) :
    (h.toWord >>> (56 : Nat)) &&& 255#64 = h.tag.setWidth 64 := by
  rw [bv64_and_mask8]
  exact congrArg (BitVec.setWidth 64) (congrArg LeanObjHdr.tag (LeanObjHdr.fromWord_toWord h))

theorem leanObjHdr_withRc_toWord (h : LeanObjHdr) (rc' : BitVec 32) :
    (h.toWord &&& 0xFFFFFFFF00000000#64) ||| rc'.setWidth 64 =
      ({ h with rc := rc' } : LeanObjHdr).toWord := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_setWidth]
  by_cases h32 : i < 32
  · have hm := (by decide : ∀ k : Fin 32,
      (0xFFFFFFFF00000000#64 : BitVec 64).getLsbD k.val = false) ⟨i, h32⟩
    have h48 : i < 48 := by omega
    have h56 : i < 56 := by omega
    rw [hm, Bool.and_false, Bool.false_or]; simp [LeanObjHdr.toWord, hi, h32, h48, h56]
  · have hm : (0xFFFFFFFF00000000#64 : BitVec 64).getLsbD i = true := by
      simpa [show 32 + (i - 32) = i by omega] using (by decide : ∀ k : Fin 32,
        (0xFFFFFFFF00000000#64 : BitVec 64).getLsbD (32 + k.val) = true) ⟨i - 32, by omega⟩
    have h1 := BitVec.getLsbD_of_ge h.rc i (by omega)
    have h2 := BitVec.getLsbD_of_ge rc' i (by omega)
    rw [hm, Bool.and_true, h2, Bool.and_false, Bool.or_false]; simp [LeanObjHdr.toWord, hi, h1, h2]

theorem leanObjHdr_withTag_toWord (h : LeanObjHdr) (tag' : BitVec 8) :
    (h.toWord &&& 0x00FFFFFFFFFFFFFF#64) ||| (tag'.setWidth 64 <<< (56 : Nat)) =
      ({ h with tag := tag' } : LeanObjHdr).toWord := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft]
  by_cases h56 : i < 56
  · have hm : (0x00FFFFFFFFFFFFFF#64 : BitVec 64).getLsbD i = true := by
      simpa using (by decide : ∀ k : Fin 56,
        (0x00FFFFFFFFFFFFFF#64 : BitVec 64).getLsbD k.val = true) ⟨i, h56⟩
    rw [hm, Bool.and_true]; simp [LeanObjHdr.toWord, hi, h56]
  · have hm : (0x00FFFFFFFFFFFFFF#64 : BitVec 64).getLsbD i = false := by
      simpa [show 56 + (i - 56) = i by omega] using (by decide : ∀ k : Fin 8,
        (0x00FFFFFFFFFFFFFF#64 : BitVec 64).getLsbD (56 + k.val) = false) ⟨i - 56, by omega⟩
    have h1 := BitVec.getLsbD_of_ge h.rc i (by omega)
    have h2 := BitVec.getLsbD_of_ge h.csSz (i - 32) (by omega)
    have h3 := BitVec.getLsbD_of_ge h.other (i - 48) (by omega)
    rw [hm, Bool.and_false, Bool.false_or]
    simp [LeanObjHdr.toWord, hi, show ¬ (i < 32) by omega, show ¬ (i < 48) by omega,
      show ¬ (i < 56) by omega, h1, h2, h3, show i - 56 < 64 by omega]

theorem bv32_setWidth64_toNat (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  have := x.isLt; rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]

private theorem bv8_setWidth64_setWidth32 (x : BitVec 8) :
    (x.setWidth 64).setWidth 32 = x.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq; have := x.isLt; simp [BitVec.toNat_setWidth]

theorem bv32_setWidth64_eq_zero_iff (x : BitVec 32) : x.setWidth 64 = 0#64 ↔ x = 0#32 :=
  ⟨fun h => BitVec.eq_of_toNat_eq
     (by have := congrArg BitVec.toNat h; rwa [bv32_setWidth64_toNat] at this),
   fun h => by subst h; rfl⟩

private theorem bv32_setWidth64_eq_one_iff (x : BitVec 32) : x.setWidth 64 = 1#64 ↔ x = 1#32 :=
  ⟨fun h => BitVec.eq_of_toNat_eq
     (by have := congrArg BitVec.toNat h; rwa [bv32_setWidth64_toNat] at this),
   fun h => by subst h; rfl⟩

theorem lkDecRc1_shared_eq (hdr : LeanObjHdr) (hgt : 1 < hdr.rc.toNat)
    (hlt : hdr.rc.toNat < 2 ^ 31) :
    lkDecRc1 hdr = { hdr with rc := hdr.rc - 1#32 } ∧ (lkDecRc1 hdr).rc ≠ 0#32 ∧
      (hdr.toWord &&& 0xFFFFFFFF#64) - 1#64 = (hdr.rc - 1#32).setWidth 64 := by
  have hst : lkDecRc1 hdr = { hdr with rc := hdr.rc - 1#32 } := by
    unfold lkDecRc1; rw [ite_eq_left (show 1 < hdr.rc.toNat ∧ hdr.rc.toNat < 2 ^ 31 by omega)]
  have htn := bv32_setWidth64_toNat hdr.rc
  refine ⟨hst, ?_, ?_⟩
  · rw [hst]; intro hz; have h1 := congrArg BitVec.toNat hz
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega)] at h1
    change hdr.rc.toNat - 1 = 0 at h1; omega
  · rw [leanObjHdr_toWord_low32]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, htn]; change 1 ≤ _; omega), htn,
      show (1#64 : BitVec 64).toNat = 1 from rfl, bv32_setWidth64_toNat,
      BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
      show (1#32 : BitVec 32).toNat = 1 from rfl]

theorem lkDecRc1_activeMt_eq (hdr : LeanObjHdr) (hgt : lkRcStickyDrop.toNat < hdr.rc.toNat)
    (hlt : hdr.rc.toNat < 0xFFFFFFFF) :
    lkDecRc1 hdr = { hdr with rc := hdr.rc + 1#32 } ∧ (lkDecRc1 hdr).rc ≠ 0#32 ∧
      (hdr.toWord &&& 0xFFFFFFFF#64) + 1#64 = (hdr.rc + 1#32).setWidth 64 := by
  have hsd : lkRcStickyDrop.toNat = 0xA0000000 := rfl
  have hmt : lkDecRc1 hdr = { hdr with rc := hdr.rc + 1#32 } := by
    unfold lkDecRc1
    rw [ite_eq_right (by omega : ¬ (1 < hdr.rc.toNat ∧ hdr.rc.toNat < 2 ^ 31)),
      ite_eq_left (by omega : lkRcStickyDrop.toNat < hdr.rc.toNat ∧ hdr.rc.toNat < 0xFFFFFFFF)]
  have htn := bv32_setWidth64_toNat hdr.rc
  refine ⟨hmt, ?_, ?_⟩
  · rw [hmt]; intro hz; have h1 := congrArg BitVec.toNat hz
    rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega : hdr.rc.toNat + 1 < 2 ^ 32)] at h1
    change hdr.rc.toNat + 1 = 0 at h1; omega
  · rw [leanObjHdr_toWord_low32]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, htn, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega : hdr.rc.toNat + 1 < 2 ^ 64), bv32_setWidth64_toNat,
      BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega : hdr.rc.toNat + 1 < 2 ^ 32)]

theorem isTaggedScalar_iff_and1_ne (p : BitVec 64) :
    isTaggedScalar p = true ↔ (p &&& 1#64) ≠ 0#64 := by unfold isTaggedScalar; simp [bne_iff_ne]

theorem isTaggedScalar_false_iff_and1_eq (p : BitVec 64) :
    isTaggedScalar p = false ↔ (p &&& 1#64) = 0#64 := by
  unfold isTaggedScalar; simp [bne_eq_false_iff_eq]

private theorem bv64_and1_eq_one_iff (p : BitVec 64) :
    (p &&& 1#64) = 1#64 ↔ isTaggedScalar p = true := by
  have hmod : (p &&& 1#64).toNat = p.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
  rw [isTaggedScalar_iff_and1_ne]
  refine ⟨fun h1 h0 => by rw [h1] at h0; exact absurd h0 (by decide), fun hne => ?_⟩
  apply BitVec.eq_of_toNat_eq
  have : (p &&& 1#64).toNat ≠ 0 := fun hz => hne (BitVec.eq_of_toNat_eq hz)
  change (p &&& 1#64).toNat = 1; omega

private theorem isTaggedScalar_of_align16 {p : BitVec 64} (h : p.toNat % 16 = 0) :
    isTaggedScalar p = false := isTaggedScalar_of_aligned8 (by unfold aligned; omega)

private theorem bv64_align8_eq (x : BitVec 64) (hno : x.toNat + 7 < 2 ^ 64) :
    (x + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64 = BitVec.ofNat 64 (lkAlign8 x.toNat) := by
  have hadd : (x + 7#64).toNat = x.toNat + 7 := by
    rw [BitVec.toNat_add, show (7#64 : BitVec 64).toNat = 7 from rfl, Nat.mod_eq_of_lt hno]
  rw [show (0xFFFFFFFFFFFFFFF8#64 : BitVec 64) = ~~~7#64 from BitVec.eq_of_toNat_eq rfl]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
  simp only [hi, decide_true, Bool.true_and]
  by_cases h3 : i < 3
  · have h7 : Nat.testBit 7 i = true := by match i, h3 with | 0, _ | 1, _ | 2, _ => rfl
    have hdiv : (lkAlign8 x.toNat) / 2 ^ i % 2 = 0 := by
      unfold lkAlign8; match i, h3 with | 0, _ | 1, _ | 2, _ => omega
    rw [h7, Bool.not_true, Bool.and_false, Nat.testBit_eq_decide_div_mod_eq]; simp [hdiv]
  · have h7 : Nat.testBit 7 i = false := Nat.testBit_lt_two_pow <|
      Nat.lt_of_lt_of_le (by decide : 7 < 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [h7, Bool.not_false, Bool.and_true]
    change Nat.testBit (x + 7#64).toNat i = Nat.testBit (lkAlign8 x.toNat) i
    rw [hadd]; simp only [Nat.testBit_eq_decide_div_mod_eq, lkAlign8]; congr 1
    have hpow : 2 ^ i = 8 * 2 ^ (i - 3) := by
      conv => lhs; rw [show i = 3 + (i - 3) by omega]
      rw [Nat.pow_add]
    rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
      Nat.mul_div_cancel _ (by decide : 0 < 8)]

private theorem lkMkPersistHdr_toWord_eq (cs : BitVec 64) (sz tag other : BitVec 32)
    (hcs_eq : cs = (BitVec.ofNat 16
      (if sz.toNat = 0 then 1 else if sz.toNat < 65536 then sz.toNat else 65535)).setWidth 64) :
    ((cs <<< (32 : Nat)) |||
      ((other &&& 255#32).setWidth 64 <<< (48 : Nat)) |||
      ((tag &&& 255#32).setWidth 64 <<< (56 : Nat))) =
      (lkMkPersistHdr sz.toNat tag.toNat other.toNat).toWord := by
  have h8 : ∀ x : BitVec 32,
      (x &&& 255#32).setWidth 64 = (BitVec.ofNat 8 x.toNat).setWidth 64 := fun x => by
    apply BitVec.eq_of_toNat_eq; have := x.isLt
    rw [bv32_setWidth64_toNat, BitVec.toNat_and,
      show (255#32 : BitVec 32).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : x.toNat % 2 ^ 8 < 2 ^ 64)]
  unfold LeanObjHdr.toWord lkMkPersistHdr; dsimp only
  rw [hcs_eq, h8 other, h8 tag, show (0#32 : BitVec 32).setWidth 64 = 0#64 from rfl, BitVec.zero_or]

private theorem lkMkCtorHdr_toWord_eq (tag numObjs scalarSz : BitVec 32)
    (htag : tag.toNat ≤ lkMaxCtorTag) (hno : numObjs.toNat ≤ lkMaxCtorNumObjs)
    (hsc : scalarSz.toNat ≤ lkMaxCtorScalarsSize) :
    let aligned := lkCtorAlignedSize numObjs.toNat scalarSz.toNat
    (1#64 ||| (BitVec.ofNat 64 aligned <<< (32 : Nat)) |||
      (numObjs.setWidth 64 <<< (48 : Nat)) ||| (tag.setWidth 64 <<< (56 : Nat))) =
      (lkMkCtorHdr tag.toNat numObjs.toNat scalarSz.toNat).toWord := by
  dsimp only; unfold lkMaxCtorTag at htag; unfold lkMaxCtorNumObjs at hno
  unfold lkMaxCtorScalarsSize at hsc
  have hal_lt : lkCtorAlignedSize numObjs.toNat scalarSz.toNat < 65536 := by
    unfold lkCtorAlignedSize lkCtorRawSize lkAlign8; omega
  have hcs : BitVec.ofNat 64 (lkCtorAlignedSize numObjs.toNat scalarSz.toNat) =
      (BitVec.ofNat 16 (lkCtorAlignedSize numObjs.toNat scalarSz.toNat)).setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : lkCtorAlignedSize numObjs.toNat scalarSz.toNat < 2 ^ 16),
      Nat.mod_eq_of_lt (by omega : lkCtorAlignedSize numObjs.toNat scalarSz.toNat < 2 ^ 64)]
  have hw8 : ∀ x : BitVec 32, x.toNat < 256 →
      x.setWidth 64 = (BitVec.ofNat 8 x.toNat).setWidth 64 := fun x hx => by
    apply BitVec.eq_of_toNat_eq
    rw [bv32_setWidth64_toNat, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 8),
      Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64)]
  unfold LeanObjHdr.toWord lkMkCtorHdr; dsimp only
  rw [ite_eq_left hal_lt, hcs, hw8 numObjs (by omega), hw8 tag (by omega),
    show (1#32 : BitVec 32).setWidth 64 = 1#64 from rfl]

theorem region_split_at {p : BitVec 64} {a b : Nat} (hle : a ≤ b) (hfit : b ≤ 2 ^ 64) :
    region p b = (region p a ⋆ region (p + BitVec.ofNat 64 a) (b - a)) :=
  (region_merge_eq (by omega : a + (b - a) = b) hfit).symm

theorem region_merge_off {a b : BitVec 64} {n1 n2 n : Nat}
    (hb : a + BitVec.ofNat 64 n1 = b) (hsum : n1 + n2 = n) (hfit : n ≤ 2 ^ 64) :
    (region a n1 ⋆ region b n2) = region a n := by rw [← hb]; exact region_merge_eq hsum hfit

theorem addr_off_add (p : BitVec 64) (a b : Nat) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem cell64_to_region8 {a v : BitVec 64} {m : Mem 64} (h : cell64 a v m) :
    region a 8 m := by simpa [Int.toBytes_length] using bytes_to_region h

theorem cell_to_region_bits {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (h : cell a v m) : region a t.bytes m := by simpa [Int.toBytes_length] using bytes_to_region h

theorem lkCtorTailMem_to_region {p : BitVec 64} {numObjs scalarSz cap : Nat} {m : Mem 64}
    (hle : lkCtorAlignedSize numObjs scalarSz ≤ cap) (hfit : cap ≤ 2 ^ 64)
    (hm : lkCtorTailMem p numObjs scalarSz cap m) :
    region (p + BitVec.ofNat 64 (8 + numObjs * 8)) (cap - (8 + numObjs * 8)) m := by
  unfold lkCtorTailMem at hm
  by_cases hgt : lkCtorRawSize numObjs scalarSz < lkCtorAlignedSize numObjs scalarSz
  · rw [ite_eq_left hgt] at hm
    have hge_al : 8 + numObjs * 8 + 8 ≤ lkCtorAlignedSize numObjs scalarSz := by
      unfold lkCtorAlignedSize lkCtorRawSize lkAlign8 at hgt ⊢; omega
    have hm1 := sep_mono
      (P' := region (p + BitVec.ofNat 64 (lkCtorAlignedSize numObjs scalarSz - 8)) 8)
      (fun _ => cell64_to_region8) (sep_cast hm (by ac_rfl) :
        (cell64 (p + BitVec.ofNat 64 (lkCtorAlignedSize numObjs scalarSz - 8)) 0#64 ⋆
          (region (p + BitVec.ofNat 64 (8 + numObjs * 8))
            (lkCtorAlignedSize numObjs scalarSz - 8 - (8 + numObjs * 8)) ⋆
           region (p + BitVec.ofNat 64 (lkCtorAlignedSize numObjs scalarSz))
            (cap - lkCtorAlignedSize numObjs scalarSz))) m)
    have h1 : (region (p + BitVec.ofNat 64 (8 + numObjs * 8))
        (lkCtorAlignedSize numObjs scalarSz - 8 - (8 + numObjs * 8)) ⋆
        region (p + BitVec.ofNat 64 (lkCtorAlignedSize numObjs scalarSz - 8)) 8) =
        region (p + BitVec.ofNat 64 (8 + numObjs * 8))
          (lkCtorAlignedSize numObjs scalarSz - (8 + numObjs * 8)) :=
      region_merge_off (by rw [addr_off_add]; congr 2; omega) (by omega) (by omega)
    have hm2 : ((region (p + BitVec.ofNat 64 (8 + numObjs * 8))
        (lkCtorAlignedSize numObjs scalarSz - 8 - (8 + numObjs * 8)) ⋆
        region (p + BitVec.ofNat 64 (lkCtorAlignedSize numObjs scalarSz - 8)) 8) ⋆
        region (p + BitVec.ofNat 64 (lkCtorAlignedSize numObjs scalarSz))
          (cap - lkCtorAlignedSize numObjs scalarSz)) m := sep_cast hm1 (by ac_rfl)
    rw [h1, region_merge_off (n := cap - (8 + numObjs * 8))
      (by rw [addr_off_add]; congr 2; omega) (by omega) (by omega)] at hm2
    exact hm2
  · rwa [ite_eq_right hgt] at hm

private theorem list_take_set_replicate {n i : Nat} {xs : List (BitVec 64)} {v : BitVec 64}
    (hlen : xs.length = n) (hilt : i < n) (htake : xs.take i = List.replicate i v) :
    (xs.set i v).take (i + 1) = List.replicate (i + 1) v := by
  apply List.ext_getElem
  · simp [List.length_take, hlen]; omega
  · intro k hk1 hk2; simp only [List.length_replicate] at hk2
    rw [List.getElem_take, List.getElem_replicate]
    by_cases hki : k = i
    · subst hki; rw [List.getElem_set_self]
    · rw [List.getElem_set_ne (Ne.symm hki)]
      have htk := congrArg (fun l => l[k]?) htake
      rw [List.getElem?_eq_getElem (by simp [List.length_take, hlen]; omega), List.getElem_take,
        List.getElem?_eq_getElem (by simp; omega), List.getElem_replicate, Option.some.injEq] at htk
      exact htk

theorem list_set_append_cons {α : Type} (Q : List α) (d o : α) (rest : List α) :
    (Q ++ d :: rest).set Q.length o = (Q ++ [o]) ++ rest := by
  induction Q with | nil => rfl | cons _ _ ih => simp [ih]

/-! ## 2. Runtime Lifecycle WP Proofs (`lk_rt_init`, `lk_rt_add_region`, `lk_rt_destroy`) -/

/-- WP soundness proof for `lk_rt_init` against `lkRtInitSpec`. -/
theorem lk_rt_init_wp (Γ : Env) (hInit : Γ.Has "c0_mheap_init" c0MheapInitSpec) :
    ∀ xs m Q X, lkRtInitSpec xs m Q X → Func.wp Γ lk_rt_init.body xs m Q X := by
  dsimp [lk_rt_init]; rintro ⟨rt, ⟨⟩⟩ m Q X ⟨R, hm_slot, hQ⟩
  obtain ⟨m0, mR, hu, hd, ⟨w0, w1, w2, w3, w4, w5, hm0⟩, hR⟩ := sep_iff.mp hm_slot
  have hm1 := sep_iff.mpr ⟨m0, mR, hu, hd, hm0, hR⟩; unfold Func.wp lk_rt_init_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hInit; dsimp only [vals, Arg.val]
      refine ⟨cell64 (rt + 1552#64) w0 ⋆ cell64 (rt + 1560#64) w1 ⋆ cell64 (rt + 1568#64) w2 ⋆
        cell64 (rt + 1576#64) w3 ⋆ cell64 (rt + 1584#64) w4 ⋆ cell64 (rt + 1592#64) w5 ⋆ R,
        sep_cast hm1 (by ac_rfl), fun m1 hm2 => ?_⟩
      sym => fsteps; tactic => rename_i hm3; unfold lkRtMetaMem; framecalc using hm3

/-- WP soundness proof for `lk_rt_add_region` against `lkRtAddRegionSpec`. -/
theorem lk_rt_add_region_wp (Γ : Env)
    (hAdd : Γ.Has "c0_mheap_add_region" c0MheapAddRegionSpec) :
    ∀ xs m Q X, lkRtAddRegionSpec xs m Q X → Func.wp Γ lk_rt_add_region.body xs m Q X := by
  dsimp [lk_rt_add_region]; rintro ⟨rt, base, len, ⟨⟩⟩ m Q X ⟨regs, live, R, hm, hQ⟩
  unfold Func.wp lk_rt_add_region_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hAdd; dsimp only [vals, Arg.val]
      refine ⟨regs, live, R, hm, fun ok m' hres => ?_⟩; sym => fsteps; tactic => exact hres

/-- WP soundness proof for `lk_rt_destroy` against `lkRtDestroySpec`. -/
theorem lk_rt_destroy_wp (Γ : Env) (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ xs m Q X, lkRtDestroySpec xs m Q X → Func.wp Γ lk_rt_destroy.body xs m Q X := by
  dsimp [lk_rt_destroy]; rintro ⟨rt, ⟨⟩⟩ m Q X ⟨regs, live, rm, R, hbranch⟩
  unfold Func.wp lk_rt_destroy_body
  by_cases hds : rm.delStack = 0#64
  · rw [ite_eq_left hds] at hbranch; rcases hbranch with ⟨hm, hQ⟩; unfold lkRtMetaMem at hm
    sym => fsteps; tactic => unfold lkRtMetaMem; framecalc using hm
  · rw [ite_eq_right hds] at hbranch; rcases hbranch with ⟨cap, hlive, hm, hQ⟩
    unfold lkRtMetaMem at hm
    sym =>
      fsteps
      ftactic =>
        apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
        refine ⟨regs, live, lkRtMetaMem rt rm ⋆ R, ?_⟩; rw [ite_eq_right hds]
        refine ⟨cap, hlive, by unfold lkRtMetaMem; sep_ac hm, fun regs' m1 hgeom hm1 => ?_⟩
        unfold lkRtMetaMem at hm1
        sym =>
          fsteps
          tactic => rename_i hm2; apply hQ regs' _ hgeom; unfold lkRtMetaMem; framecalc using hm2

/-! ## 3. Scalar, Tag & RC-Band Predicate WP Proofs -/

/-- WP soundness proof for `lk_box` against `lkBoxSpec`. -/
theorem lk_box_wp (Γ : Env) :
    ∀ xs m Q X, lkBoxSpec xs m Q X → Func.wp Γ lk_box.body xs m Q X := by
  dsimp [lk_box]; rintro ⟨n, ⟨⟩⟩ m Q X hQ; unfold Func.wp lk_box_body
  dsimp only [lkBoxSpec, lkBox] at hQ; sym => fsteps

/-- WP soundness proof for `lk_unbox` against `lkUnboxSpec`. -/
theorem lk_unbox_wp (Γ : Env) :
    ∀ xs m Q X, lkUnboxSpec xs m Q X → Func.wp Γ lk_unbox.body xs m Q X := by
  dsimp [lk_unbox]; rintro ⟨o, ⟨⟩⟩ m Q X hQ; unfold Func.wp lk_unbox_body
  dsimp only [lkUnboxSpec, lkUnbox] at hQ; sym => fsteps

/-- WP soundness proof for `lk_is_scalar` against `lkIsScalarSpec`. -/
theorem lk_is_scalar_wp (Γ : Env) :
    ∀ xs m Q X, lkIsScalarSpec xs m Q X → Func.wp Γ lk_is_scalar.body xs m Q X := by
  dsimp [lk_is_scalar]; rintro ⟨o, ⟨⟩⟩ m Q X hQ; unfold Func.wp lk_is_scalar_body
  dsimp only [lkIsScalarSpec] at hQ
  by_cases hsc : isTaggedScalar o = true
  · have h1 := (bv64_and1_eq_one_iff o).mpr hsc; rw [ite_eq_left hsc] at hQ; sym => fsteps
  · have hne1 : (o &&& 1#64) ≠ 1#64 := fun h1 => hsc ((bv64_and1_eq_one_iff o).mp h1)
    rw [ite_eq_right hsc] at hQ; sym => fsteps

/-- WP soundness proof for `lk_obj_tag` against `lkObjTagSpec`. -/
theorem lk_obj_tag_wp (Γ : Env) :
    ∀ xs m Q X, lkObjTagSpec xs m Q X → Func.wp Γ lk_obj_tag.body xs m Q X := by
  dsimp [lk_obj_tag]; rintro ⟨o, ⟨⟩⟩ m Q X hspec; unfold Func.wp lk_obj_tag_body
  dsimp only [lkObjTagSpec] at hspec
  by_cases hsc : isTaggedScalar o = true
  · have h1 := (bv64_and1_eq_one_iff o).mpr hsc; rw [ite_eq_left hsc] at hspec
    unfold lkUnbox at hspec; sym => fsteps
  · have hne1 : (o &&& 1#64) ≠ 1#64 := fun h1 => hsc ((bv64_and1_eq_one_iff o).mp h1)
    rw [ite_eq_right hsc] at hspec; rcases hspec with ⟨hdr, R, hm, hQ⟩
    change (cell64 o hdr.toWord ⋆ R) m at hm
    have htag : ((hdr.toWord >>> (56 : BitVec 64)) &&& (255 : BitVec 64)).setWidth 32 =
        hdr.tag.setWidth 32 := by
      change ((hdr.toWord >>> (56 : Nat)) &&& 255#64).setWidth 32 = _
      rw [leanObjHdr_toWord_tag hdr, bv8_setWidth64_setWidth32]
    sym => fsteps; tactic => exact htag ▸ hQ

/-- WP soundness proof for `lk_is_persistent` against `lkIsPersistentSpec`. -/
theorem lk_is_persistent_wp (Γ : Env) :
    ∀ xs m Q X, lkIsPersistentSpec xs m Q X → Func.wp Γ lk_is_persistent.body xs m Q X := by
  dsimp [lk_is_persistent]; rintro ⟨o, ⟨⟩⟩ m Q X hspec; unfold Func.wp lk_is_persistent_body
  dsimp only [lkIsPersistentSpec] at hspec
  by_cases hskip : o = 0#64 ∨ isTaggedScalar o = true
  · rw [ite_eq_left hskip] at hspec; rcases hskip with rfl | hsc; · sym => fsteps
    · have hand := (isTaggedScalar_iff_and1_ne o).mp hsc
      by_cases ho0 : o = 0#64; · subst ho0; exact absurd rfl hand
      · sym => fsteps
  · rw [ite_eq_right hskip] at hspec; have ⟨ho0, hsc_ne⟩ := not_or.mp hskip
    have hand0 := (isTaggedScalar_false_iff_and1_eq o).mp (Bool.eq_false_iff.mpr hsc_ne)
    rcases hspec with ⟨hdr, R, hm, hQ⟩; change (cell64 o hdr.toWord ⋆ R) m at hm
    have hlow := leanObjHdr_toWord_low32 hdr
    by_cases hrc0 : hdr.rc = 0#32
    · have hrc64 := (bv32_setWidth64_eq_zero_iff hdr.rc).mpr hrc0
      rw [show lkRcIsPersistent hdr.rc = true by simp [lkRcIsPersistent, hrc0]] at hQ; sym => fsteps
    · have hrc64 : hdr.rc.setWidth 64 ≠ 0#64 := fun hz =>
        hrc0 ((bv32_setWidth64_eq_zero_iff hdr.rc).mp hz)
      rw [show lkRcIsPersistent hdr.rc = false by
        simp [lkRcIsPersistent, beq_false_of_ne hrc0]] at hQ; sym => fsteps

/-- WP soundness proof for `lk_is_exclusive` against `lkIsExclusiveSpec`. -/
theorem lk_is_exclusive_wp (Γ : Env) :
    ∀ xs m Q X, lkIsExclusiveSpec xs m Q X → Func.wp Γ lk_is_exclusive.body xs m Q X := by
  dsimp [lk_is_exclusive]; rintro ⟨o, ⟨⟩⟩ m Q X hspec; unfold Func.wp lk_is_exclusive_body
  dsimp only [lkIsExclusiveSpec] at hspec
  by_cases hskip : o = 0#64 ∨ isTaggedScalar o = true
  · rw [ite_eq_left hskip] at hspec; rcases hskip with rfl | hsc; · sym => fsteps
    · have hand := (isTaggedScalar_iff_and1_ne o).mp hsc
      by_cases ho0 : o = 0#64; · subst ho0; exact absurd rfl hand
      · sym => fsteps
  · rw [ite_eq_right hskip] at hspec; have ⟨ho0, hsc_ne⟩ := not_or.mp hskip
    have hand0 := (isTaggedScalar_false_iff_and1_eq o).mp (Bool.eq_false_iff.mpr hsc_ne)
    rcases hspec with ⟨hdr, R, hm, hQ⟩; change (cell64 o hdr.toWord ⋆ R) m at hm
    have hlow := leanObjHdr_toWord_low32 hdr
    by_cases hrc1 : hdr.rc = 1#32
    · have hrc64 := (bv32_setWidth64_eq_one_iff hdr.rc).mpr hrc1
      rw [show lkRcIsExcl hdr.rc = true by simp [lkRcIsExcl, hrc1]] at hQ; sym => fsteps
    · have hrc64 : hdr.rc.setWidth 64 ≠ 1#64 := fun h1 =>
        hrc1 ((bv32_setWidth64_eq_one_iff hdr.rc).mp h1)
      rw [show lkRcIsExcl hdr.rc = false by simp [lkRcIsExcl, beq_false_of_ne hrc1]] at hQ
      sym => fsteps

/-- WP soundness proof for `lk_is_exclusive_obj` against `lkIsExclusiveObjSpec`
(`1#32` on scalars vs `0#32` in `lk_is_exclusive`). -/
theorem lk_is_exclusive_obj_wp (Γ : Env) :
    ∀ xs m Q X, lkIsExclusiveObjSpec xs m Q X → Func.wp Γ lk_is_exclusive_obj.body xs m Q X := by
  dsimp [lk_is_exclusive_obj]; rintro ⟨o, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_is_exclusive_obj_body; dsimp only [lkIsExclusiveObjSpec] at hspec
  by_cases hsc : isTaggedScalar o = true
  · have hand := (isTaggedScalar_iff_and1_ne o).mp hsc; rw [ite_eq_left hsc] at hspec; sym => fsteps
  · have hand0 := (isTaggedScalar_false_iff_and1_eq o).mp (Bool.eq_false_iff.mpr hsc)
    rw [ite_eq_right hsc] at hspec
    by_cases ho0 : o = 0#64
    · rw [ite_eq_left ho0] at hspec; subst ho0; sym => fsteps
    · rw [ite_eq_right ho0] at hspec; rcases hspec with ⟨hdr, R, hm, hQ⟩
      change (cell64 o hdr.toWord ⋆ R) m at hm; have hlow := leanObjHdr_toWord_low32 hdr
      by_cases hrc1 : hdr.rc = 1#32
      · have hrc64 := (bv32_setWidth64_eq_one_iff hdr.rc).mpr hrc1
        rw [show lkRcIsExcl hdr.rc = true by simp [lkRcIsExcl, hrc1]] at hQ; sym => fsteps
      · have hrc64 : hdr.rc.setWidth 64 ≠ 1#64 := fun h1 =>
          hrc1 ((bv32_setWidth64_eq_one_iff hdr.rc).mp h1)
        rw [show lkRcIsExcl hdr.rc = false by simp [lkRcIsExcl, beq_false_of_ne hrc1]] at hQ
        sym => fsteps

/-- WP soundness proof for `lk_is_shared` against `lkIsSharedSpec`. -/
theorem lk_is_shared_wp (Γ : Env) :
    ∀ xs m Q X, lkIsSharedSpec xs m Q X → Func.wp Γ lk_is_shared.body xs m Q X := by
  dsimp [lk_is_shared]; rintro ⟨o, ⟨⟩⟩ m Q X hspec; unfold Func.wp lk_is_shared_body
  dsimp only [lkIsSharedSpec] at hspec
  by_cases hskip : o = 0#64 ∨ isTaggedScalar o = true
  · rw [ite_eq_left hskip] at hspec; rcases hskip with rfl | hsc; · sym => fsteps
    · have hand := (isTaggedScalar_iff_and1_ne o).mp hsc
      by_cases ho0 : o = 0#64; · subst ho0; exact absurd rfl hand
      · sym => fsteps
  · rw [ite_eq_right hskip] at hspec; have ⟨ho0, hsc_ne⟩ := not_or.mp hskip
    have hand0 := (isTaggedScalar_false_iff_and1_eq o).mp (Bool.eq_false_iff.mpr hsc_ne)
    rcases hspec with ⟨hdr, R, hm, hQ⟩; change (cell64 o hdr.toWord ⋆ R) m at hm
    have hlow := leanObjHdr_toWord_low32 hdr; have htn := bv32_setWidth64_toNat hdr.rc
    by_cases hgt1 : 1 < hdr.rc.toNat
    · have hult1 : (1#64 : BitVec 64).ult (hdr.rc.setWidth 64) = true := by
        unfold BitVec.ult; rw [htn]; simp [hgt1]
      by_cases hlt31 : hdr.rc.toNat < 2 ^ 31
      · have hule : (hdr.rc.setWidth 64).ule 0x7FFFFFFF#64 = true := by
          unfold BitVec.ule; rw [htn]; simp; omega
        rw [show lkRcIsShared hdr.rc = true by unfold lkRcIsShared; simp [hgt1, hlt31]] at hQ
        sym => fsteps
      · have hule : (hdr.rc.setWidth 64).ule 0x7FFFFFFF#64 = false := by
          unfold BitVec.ule; rw [htn]; simp; omega
        rw [show lkRcIsShared hdr.rc = false by unfold lkRcIsShared; simp [hgt1, hlt31]] at hQ
        sym => fsteps
    · have hult1 : (1#64 : BitVec 64).ult (hdr.rc.setWidth 64) = false := by
        unfold BitVec.ult; rw [htn]; simp [hgt1]
      rw [show lkRcIsShared hdr.rc = false by unfold lkRcIsShared; simp [hgt1]] at hQ; sym => fsteps

/-- WP soundness proof for `lk_is_mt_or_sticky` against `lkIsMtOrStickySpec`. -/
theorem lk_is_mt_or_sticky_wp (Γ : Env) :
    ∀ xs m Q X, lkIsMtOrStickySpec xs m Q X → Func.wp Γ lk_is_mt_or_sticky.body xs m Q X := by
  dsimp [lk_is_mt_or_sticky]; rintro ⟨o, ⟨⟩⟩ m Q X hspec; unfold Func.wp lk_is_mt_or_sticky_body
  dsimp only [lkIsMtOrStickySpec] at hspec
  by_cases hskip : o = 0#64 ∨ isTaggedScalar o = true
  · rw [ite_eq_left hskip] at hspec; rcases hskip with rfl | hsc; · sym => fsteps
    · have hand := (isTaggedScalar_iff_and1_ne o).mp hsc
      by_cases ho0 : o = 0#64; · subst ho0; exact absurd rfl hand
      · sym => fsteps
  · rw [ite_eq_right hskip] at hspec; have ⟨ho0, hsc_ne⟩ := not_or.mp hskip
    have hand0 := (isTaggedScalar_false_iff_and1_eq o).mp (Bool.eq_false_iff.mpr hsc_ne)
    rcases hspec with ⟨hdr, R, hm, hQ⟩; change (cell64 o hdr.toWord ⋆ R) m at hm
    have hlow := leanObjHdr_toWord_low32 hdr; have htn := bv32_setWidth64_toNat hdr.rc
    by_cases hge : 2 ^ 31 ≤ hdr.rc.toNat
    · have hule : (0x80000000#64 : BitVec 64).ule (hdr.rc.setWidth 64) = true := by
        unfold BitVec.ule; rw [htn]; simp; omega
      rw [show lkRcIsMtOrSticky hdr.rc = true by unfold lkRcIsMtOrSticky; simp [hge]] at hQ
      sym => fsteps
    · have hule : (0x80000000#64 : BitVec 64).ule (hdr.rc.setWidth 64) = false := by
        unfold BitVec.ule; rw [htn]; simp; omega
      rw [show lkRcIsMtOrSticky hdr.rc = false by unfold lkRcIsMtOrSticky; simp [hge]] at hQ
      sym => fsteps

/-- WP soundness proof for `lk_set_non_heap_header` against `lkSetNonHeapHeaderSpec`. -/
theorem lk_set_non_heap_header_wp (Γ : Env) :
    ∀ xs m Q X, lkSetNonHeapHeaderSpec xs m Q X →
      Func.wp Γ lk_set_non_heap_header.body xs m Q X := by
  dsimp [lk_set_non_heap_header]; rintro ⟨o, sz, tag, other, ⟨⟩⟩ m Q X ⟨old, R, hm, hQ⟩
  unfold Func.wp lk_set_non_heap_header_body
  by_cases h0 : sz = 0#32
  · subst h0
    sym =>
      fsteps
      tactic =>
        rename_i hm1
        change (cell64 o
          (lkMkPersistHdr (0#32 : BitVec 32).toNat tag.toNat other.toNat).toWord ⋆ R) _
        rw [← lkMkPersistHdr_toWord_eq 1#64 0#32 tag other (by decide)]; exact hm1
  · have hsz_pos : sz.toNat ≠ 0 := fun hz => h0 (BitVec.eq_of_toNat_eq hz)
    by_cases hlt : sz.toNat < 65536
    · have hult : sz.ult 65536#32 = true := by simp [BitVec.ult, hlt]
      have hcs : sz.setWidth 64 = (BitVec.ofNat 16
          (if sz.toNat = 0 then 1
           else if sz.toNat < 65536 then sz.toNat else 65535)).setWidth 64 := by
        simp only [hsz_pos, hlt, ↓reduceIte]
        apply BitVec.eq_of_toNat_eq
        rw [bv32_setWidth64_toNat, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : sz.toNat < 2 ^ 16),
          Nat.mod_eq_of_lt (by omega : sz.toNat < 2 ^ 64)]
      sym =>
        fsteps
        tactic =>
          rename_i hm1
          change (cell64 o (lkMkPersistHdr sz.toNat tag.toNat other.toNat).toWord ⋆ R) _
          rw [← lkMkPersistHdr_toWord_eq (sz.setWidth 64) sz tag other hcs]; exact hm1
    · have hult : sz.ult 65536#32 = false := by simp [BitVec.ult, hlt]
      have hcs : (65535#64 : BitVec 64) = (BitVec.ofNat 16
          (if sz.toNat = 0 then 1
           else if sz.toNat < 65536 then sz.toNat else 65535)).setWidth 64 := by
        simp only [hsz_pos, hlt, ↓reduceIte]; decide
      sym =>
        fsteps
        tactic =>
          rename_i hm1
          change (cell64 o (lkMkPersistHdr sz.toNat tag.toNat other.toNat).toWord ⋆ R) _
          rw [← lkMkPersistHdr_toWord_eq 65535#64 sz tag other hcs]; exact hm1

/-! ## 4. Exact Upstream RC Operations WP Proofs (`lk_inc_n`, `lk_inc`, `lk_dec_ref_inline`) -/

/-- WP soundness proof for `lk_inc_n` against `lkIncNSpec` (all 5 upstream `lean.h` bands). -/
theorem lk_inc_n_wp (Γ : Env) :
    ∀ xs m Q X, lkIncNSpec xs m Q X → Func.wp Γ lk_inc_n.body xs m Q X := by
  dsimp [lk_inc_n]; rintro ⟨o, n, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_inc_n_body; dsimp only [lkIncNSpec] at hspec
  by_cases hskip : o = 0#64 ∨ isTaggedScalar o = true ∨ n = 0#64
  · rw [ite_eq_left hskip] at hspec; rcases hskip with rfl | hsc | rfl; · sym => fsteps
    · have hand := (isTaggedScalar_iff_and1_ne o).mp hsc
      by_cases ho0 : o = 0#64; · subst ho0; exact absurd rfl hand
      · sym => fsteps
    · by_cases ho0 : o = 0#64; · subst ho0; sym => fsteps
      · by_cases hsc : isTaggedScalar o = true
        · have hand := (isTaggedScalar_iff_and1_ne o).mp hsc; sym => fsteps
        · have hand0 := (isTaggedScalar_false_iff_and1_eq o).mp (Bool.eq_false_iff.mpr hsc)
          sym => fsteps
  · rw [ite_eq_right hskip] at hspec
    have ⟨ho0, hrest⟩ := not_or.mp hskip; have ⟨hsc_ne, hn0⟩ := not_or.mp hrest
    have hand0 := (isTaggedScalar_false_iff_and1_eq o).mp (Bool.eq_false_iff.mpr hsc_ne)
    have hn_pos : 0 < n.toNat := by
      have : n.toNat ≠ 0 := fun hz => hn0 (BitVec.eq_of_toNat_eq hz); omega
    rcases hspec with ⟨hdr, R, hm, hQ⟩; change (cell64 o hdr.toWord ⋆ R) m at hm
    have hlow := leanObjHdr_toWord_low32 hdr; have htn := bv32_setWidth64_toNat hdr.rc
    have hrc_tn : (hdr.toWord &&& 0xFFFFFFFF#64).toNat = hdr.rc.toNat := by rw [hlow, htn]
    by_cases hrc0 : hdr.rc = 0#32
    · have hrc64 : hdr.toWord &&& 0xFFFFFFFF#64 = 0#64 := by
        rw [hlow]; exact (bv32_setWidth64_eq_zero_iff hdr.rc).mpr hrc0
      sym => fsteps; tactic => rw [lkIncRcN_persistent_noop hdr n.toNat hrc0]; exact hm
    · have hrc64_ne : hdr.toWord &&& 0xFFFFFFFF#64 ≠ 0#64 := fun hz => by
        rw [hlow] at hz; exact hrc0 ((bv32_setWidth64_eq_zero_iff hdr.rc).mp hz)
      have hnot1 : ¬ (n.toNat = 0 ∨ hdr.rc = 0#32) := fun hc => hc.elim (by omega) hrc0
      by_cases hst : hdr.rc.toNat < 2 ^ 31
      · have hst' : (hdr.toWord &&& 0xFFFFFFFF#64).toNat ≤ (0x7FFFFFFF#64 : BitVec 64).toNat := by
          rw [hrc_tn]; change _ ≤ 0x7FFFFFFF; omega
        have hsub : (0x7FFFFFFF#64 - (hdr.toWord &&& 0xFFFFFFFF#64)).toNat =
            2 ^ 31 - 1 - hdr.rc.toNat := by
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hrc_tn]; change _ ≤ 0x7FFFFFFF; omega),
            hrc_tn]; change 0x7FFFFFFF - _ = _; omega
        let rcNew : BitVec 32 :=
          if hdr.rc.toNat + n.toNat < 2 ^ 31 then BitVec.ofNat 32 (hdr.rc.toNat + n.toNat)
          else lkRcStuckSt
        have hstep : lkIncRcN hdr n.toNat = { hdr with rc := rcNew } := by
          unfold lkIncRcN rcNew
          by_cases hfit : hdr.rc.toNat + n.toNat < 2 ^ 31 <;> simp [hnot1, hst, hfit]
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
              (fun v m1 => v = rcNew.setWidth 64 ∧ m1 = m) ?_ ?_
            · intro _J v m1 ⟨hv, rfl⟩; subst hv; dsimp only [Blocks.get]
              sym =>
                fsteps
                tactic =>
                  rename_i hm1; change (cell64 o (lkIncRcN hdr n.toNat).toWord ⋆ R) _
                  rw [hstep, ← leanObjHdr_withRc_toWord]; framecalc using hm1
            · intro J hJ
              by_cases hfit : hdr.rc.toNat + n.toNat < 2 ^ 31
              · have hule : n.ule (0x7FFFFFFF#64 - (hdr.toWord &&& 0xFFFFFFFF#64)) = true := by
                  unfold BitVec.ule; rw [hsub]; simp; omega
                have hadd : (hdr.toWord &&& 0xFFFFFFFF#64) + n = rcNew.setWidth 64 := by
                  simp only [rcNew, hfit, ↓reduceIte]; rw [hlow]; apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_add, htn, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega : hdr.rc.toNat + n.toNat < 2 ^ 32),
                    Nat.mod_eq_of_lt (by omega : hdr.rc.toNat + n.toNat < 2 ^ 64)]
                exact FC.Head.head_wp_zext_lit (by decide) rfl (FC.Head.head_wp_sub rfl rfl
                  (FC.Head.head_wp_cmp_ule rfl rfl
                    ⟨fun _ => FC.Head.head_wp_add rfl rfl (hJ _ m ⟨hadd, rfl⟩),
                     fun hf => absurd (hule.symm.trans hf) (by decide)⟩))
              · have hule : n.ule (0x7FFFFFFF#64 - (hdr.toWord &&& 0xFFFFFFFF#64)) = false := by
                  unfold BitVec.ule; rw [hsub]; simp; omega
                have hst_bv : (0x80010000#64 : BitVec 64) = rcNew.setWidth 64 := by
                  simp [rcNew, hfit]; rfl
                exact FC.Head.head_wp_zext_lit (by decide) rfl (FC.Head.head_wp_sub rfl rfl
                  (FC.Head.head_wp_cmp_ule rfl rfl
                    ⟨fun ht => absurd (ht.symm.trans hule) (by decide),
                     fun _ => hJ _ m ⟨hst_bv, rfl⟩⟩))
      · have hnotst' : ¬ ((hdr.toWord &&& 0xFFFFFFFF#64).toNat ≤
            (0x7FFFFFFF#64 : BitVec 64).toNat) := by rw [hrc_tn]; change ¬ (_ ≤ 0x7FFFFFFF); omega
        by_cases hsf : hdr.rc.toNat ≤ lkRcSticky.toNat
        · have hsf' : (hdr.toWord &&& 0xFFFFFFFF#64).toNat ≤
              (0x90000000#64 : BitVec 64).toNat := by
            rw [hrc_tn]; exact hsf
          sym => fsteps; tactic => rw [lkIncRcN_sticky_frozen hdr n.toNat (by omega) hsf]; exact hm
        · have hnsf' : ¬ ((hdr.toWord &&& 0xFFFFFFFF#64).toNat ≤
              (0x90000000#64 : BitVec 64).toNat) := by rw [hrc_tn]; exact hsf
          have hsk : lkRcSticky.toNat = 0x90000000 := rfl
          have hlt32 := hdr.rc.isLt
          have hsub : ((hdr.toWord &&& 0xFFFFFFFF#64) - 0x90000000#64).toNat =
              hdr.rc.toNat - lkRcSticky.toNat := by
            rw [BitVec.toNat_sub_of_le
              (by rw [BitVec.le_def, hrc_tn]; change 0x90000000 ≤ _; omega), hrc_tn]
            rfl
          let rcNew : BitVec 32 :=
            if n.toNat < hdr.rc.toNat - lkRcSticky.toNat then
              BitVec.ofNat 32 (hdr.rc.toNat - n.toNat)
            else lkRcSticky
          have hstep : lkIncRcN hdr n.toNat = { hdr with rc := rcNew } := by
            unfold lkIncRcN rcNew
            by_cases hfit : n.toNat < hdr.rc.toNat - lkRcSticky.toNat <;>
              simp [hnot1, hst, hsf, hfit]
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
                (fun v m1 => v = rcNew.setWidth 64 ∧ m1 = m) ?_ ?_
              · intro _J v m1 ⟨hv, rfl⟩; subst hv; dsimp only [Blocks.get]
                sym =>
                  fsteps
                  tactic =>
                    rename_i hm1; change (cell64 o (lkIncRcN hdr n.toNat).toWord ⋆ R) _
                    rw [hstep, ← leanObjHdr_withRc_toWord]; framecalc using hm1
              · intro J hJ
                by_cases hfit : n.toNat < hdr.rc.toNat - lkRcSticky.toNat
                · have hult : n.ult ((hdr.toWord &&& 0xFFFFFFFF#64) - 0x90000000#64) = true := by
                    unfold BitVec.ult; rw [hsub]; simp [hfit]
                  have hsub2 : (hdr.toWord &&& 0xFFFFFFFF#64) - n = rcNew.setWidth 64 := by
                    simp only [rcNew, hfit, ↓reduceIte]; rw [hlow]; apply BitVec.eq_of_toNat_eq
                    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, htn]; omega), htn,
                      BitVec.toNat_setWidth, BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt (by omega : hdr.rc.toNat - n.toNat < 2 ^ 32),
                      Nat.mod_eq_of_lt (by omega : hdr.rc.toNat - n.toNat < 2 ^ 64)]
                  exact FC.Head.head_wp_zext_lit (by decide) rfl (FC.Head.head_wp_sub rfl rfl
                    (FC.Head.head_wp_cmp_ult rfl rfl
                      ⟨fun _ => FC.Head.head_wp_sub rfl rfl (hJ _ m ⟨hsub2, rfl⟩),
                       fun hf => absurd (hult.symm.trans hf) (by decide)⟩))
                · have hult : n.ult ((hdr.toWord &&& 0xFFFFFFFF#64) - 0x90000000#64) = false := by
                    unfold BitVec.ult; rw [hsub]; simp [hfit]
                  have hsk_bv : (0x90000000#64 : BitVec 64) = rcNew.setWidth 64 := by
                    simp [rcNew, hfit]; rfl
                  exact FC.Head.head_wp_zext_lit (by decide) rfl (FC.Head.head_wp_sub rfl rfl
                    (FC.Head.head_wp_cmp_ult rfl rfl
                      ⟨fun ht => absurd (ht.symm.trans hult) (by decide),
                       fun _ => hJ _ m ⟨hsk_bv, rfl⟩⟩))

/-- WP soundness proof for `lk_inc` against `lkIncSpec`. -/
theorem lk_inc_wp (Γ : Env) (hIncN : Γ.Has "lk_inc_n" lkIncNSpec) :
    ∀ xs m Q X, lkIncSpec xs m Q X → Func.wp Γ lk_inc.body xs m Q X := by
  dsimp [lk_inc]; rintro ⟨o, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_inc_body; dsimp only [lkIncSpec] at hspec
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hIncN; dsimp only [vals, Arg.val, lkIncNSpec]
      by_cases hskip : o = 0#64 ∨ isTaggedScalar o = true
      · rw [ite_eq_left hskip] at hspec
        rw [ite_eq_left (by rcases hskip with h | h; exact Or.inl h; exact Or.inr (Or.inl h))]
        exact hspec
      · rw [ite_eq_right hskip] at hspec
        rw [ite_eq_right (by rintro (h | h | h); exact hskip (Or.inl h); exact hskip (Or.inr h)
                             exact absurd h (by decide))]
        simpa [show ((1 : BitVec 64) : BitVec 64).toNat = 1 from rfl] using hspec

/-- WP soundness proof for `lk_dec_ref_inline` against `lkDecRefInlineSpec` (`lkDecRc1`,
forbidding last-ref `1` and `0xFFFFFFFF`!). -/
theorem lk_dec_ref_inline_wp (Γ : Env) :
    ∀ xs m Q X, lkDecRefInlineSpec xs m Q X → Func.wp Γ lk_dec_ref_inline.body xs m Q X := by
  dsimp [lk_dec_ref_inline]; rintro ⟨o, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_dec_ref_inline_body; dsimp only [lkDecRefInlineSpec] at hspec
  by_cases hskip : o = 0#64 ∨ isTaggedScalar o = true
  · rw [ite_eq_left hskip] at hspec; rcases hskip with rfl | hsc; · sym => fsteps
    · have hand := (isTaggedScalar_iff_and1_ne o).mp hsc
      by_cases ho0 : o = 0#64; · subst ho0; exact absurd rfl hand
      · sym => fsteps
  · rw [ite_eq_right hskip] at hspec; have ⟨ho0, hsc_ne⟩ := not_or.mp hskip
    have hand0 := (isTaggedScalar_false_iff_and1_eq o).mp (Bool.eq_false_iff.mpr hsc_ne)
    rcases hspec with ⟨hdr, R, hnotlast, hm, hQ⟩; change (cell64 o hdr.toWord ⋆ R) m at hm
    have hlow := leanObjHdr_toWord_low32 hdr; have htn := bv32_setWidth64_toNat hdr.rc
    have hrc_tn : (hdr.toWord &&& 0xFFFFFFFF#64).toNat = hdr.rc.toNat := by rw [hlow, htn]
    have ⟨hne1, hneFF⟩ : hdr.rc ≠ 1#32 ∧ hdr.rc ≠ 0xFFFFFFFF#32 := by
      unfold lkRcIsLastRef lkRcLastMt at hnotlast
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnotlast; exact hnotlast
    have hlt32 := hdr.rc.isLt
    have hneFF_nat : hdr.rc.toNat ≠ 0xFFFFFFFF := fun h => hneFF (BitVec.eq_of_toNat_eq h)
    by_cases hgt1 : 1 < hdr.rc.toNat
    · have hgt1' : (1#64 : BitVec 64).toNat < (hdr.toWord &&& 0xFFFFFFFF#64).toNat := by
        rw [hrc_tn]; exact hgt1
      by_cases hst : hdr.rc.toNat < 2 ^ 31
      · have hst' : (hdr.toWord &&& 0xFFFFFFFF#64).toNat ≤ (0x7FFFFFFF#64 : BitVec 64).toNat := by
          rw [hrc_tn]; change _ ≤ 0x7FFFFFFF; omega
        have ⟨hstep, _, hsub⟩ := lkDecRc1_shared_eq hdr hgt1 hst
        sym =>
          fsteps
          tactic =>
            rename_i hm1; change (cell64 o (lkDecRc1 hdr).toWord ⋆ R) _
            rw [hstep, ← leanObjHdr_withRc_toWord, ← hsub]; framecalc using hm1
      · have hnotst' : ¬ ((hdr.toWord &&& 0xFFFFFFFF#64).toNat ≤
            (0x7FFFFFFF#64 : BitVec 64).toNat) := by rw [hrc_tn]; change ¬ (_ ≤ 0x7FFFFFFF); omega
        by_cases hmt : lkRcStickyDrop.toNat < hdr.rc.toNat
        · have hsd : lkRcStickyDrop.toNat = 0xA0000000 := rfl
          have hmt' : (0xA0000000#64 : BitVec 64).toNat <
              (hdr.toWord &&& 0xFFFFFFFF#64).toNat := by rw [hrc_tn]; exact hmt
          have hltFF' : (hdr.toWord &&& 0xFFFFFFFF#64).toNat <
              (0xFFFFFFFF#64 : BitVec 64).toNat := by rw [hrc_tn]; change _ < 0xFFFFFFFF; omega
          have ⟨hstep, _, hadd⟩ := lkDecRc1_activeMt_eq hdr hmt (by omega)
          sym =>
            fsteps
            tactic =>
              rename_i hm1; change (cell64 o (lkDecRc1 hdr).toWord ⋆ R) _
              rw [hstep, ← leanObjHdr_withRc_toWord, ← hadd]; framecalc using hm1
        · have hnmt' : ¬ ((0xA0000000#64 : BitVec 64).toNat <
              (hdr.toWord &&& 0xFFFFFFFF#64).toNat) := by rw [hrc_tn]; exact hmt
          sym => fsteps; tactic =>
            rw [lkDecRc1_stickyDrop_frozen hdr (by omega) (by omega)]; exact hm
    · have hrc0 : hdr.rc = 0#32 := by
        have hne1_nat : hdr.rc.toNat ≠ 1 := fun h => hne1 (BitVec.eq_of_toNat_eq h)
        exact BitVec.eq_of_toNat_eq (show hdr.rc.toNat = 0 by omega)
      have hle1' : ¬ ((1#64 : BitVec 64).toNat < (hdr.toWord &&& 0xFFFFFFFF#64).toNat) := by
        rw [hrc_tn]; exact hgt1
      have hnmt' : ¬ ((0xA0000000#64 : BitVec 64).toNat <
          (hdr.toWord &&& 0xFFFFFFFF#64).toNat) := by rw [hrc_tn, hrc0]; decide
      sym => fsteps; tactic => rw [lkDecRc1_persistent_noop hdr hrc0]; exact hm

end

/-! ## 5. Constructor Allocation & Accessor WP Proofs -/

private theorem region_to_hdr_array64 {p : BitVec 64} {n cap : Nat} {F : Mem 64 → Prop}
    {m : Mem 64} (hle : 8 + n * 8 ≤ cap) (hfit : cap ≤ 2 ^ 64) (hm : (region p cap ⋆ F) m) :
    ∃ (w0 : BitVec 64) (xs0 : List (BitVec 64)), xs0.length = n ∧
      (cell64 p w0 ⋆ array64 (p + 8#64) xs0 ⋆
       region (p + BitVec.ofNat 64 (8 + n * 8)) (cap - (8 + n * 8)) ⋆ F) m := by
  have hsp : region p cap = (region p 8 ⋆ region (p + 8#64) (8 * n) ⋆
      region (p + BitVec.ofNat 64 (8 + n * 8)) (cap - (8 + n * 8))) := by
    rw [region_split_at (a := 8) (by omega) hfit,
      region_split_at (p := p + 8#64) (a := 8 * n) (by omega) (by omega),
      show p + 8#64 + BitVec.ofNat 64 (8 * n) = p + BitVec.ofNat 64 (8 + n * 8) by
        rw [addr_off_add]; congr 2; omega,
      show cap - 8 - 8 * n = cap - (8 + n * 8) by omega]; ac_rfl
  rw [hsp] at hm
  obtain ⟨w0, hm1⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx)
    (sep_cast hm (by ac_rfl) : (region p 8 ⋆ (region (p + 8#64) (8 * n) ⋆
      region (p + BitVec.ofNat 64 (8 + n * 8)) (cap - (8 + n * 8)) ⋆ F)) m))
  change (cell64 p w0 ⋆ (region (p + 8#64) (8 * n) ⋆
    region (p + BitVec.ofNat 64 (8 + n * 8)) (cap - (8 + n * 8)) ⋆ F)) m at hm1
  have hm2 := sep_mono (P' := fun m' => ∃ xs, xs.length = n ∧ array64 (p + 8#64) xs m')
    (fun _ hx => region_to_array64 n (by omega) hx)
    (sep_cast hm1 (by ac_rfl) : (region (p + 8#64) (8 * n) ⋆ (cell64 p w0 ⋆
      region (p + BitVec.ofNat 64 (8 + n * 8)) (cap - (8 + n * 8)) ⋆ F)) m)
  obtain ⟨xs0, hm3⟩ := sep_ex_l.mp hm2; obtain ⟨hxl, hm4⟩ := sep_pure_l.mp hm3
  exact ⟨w0, xs0, hxl, sep_cast hm4 (by ac_rfl)⟩

public section

/-- WP soundness proof for `lk_alloc_ctor` against `lkAllocCtorSpec`. -/
theorem lk_alloc_ctor_wp (Γ : Env) (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec) :
    ∀ xs m Q X, lkAllocCtorSpec xs m Q X → Func.wp Γ lk_alloc_ctor.body xs m Q X := by
  dsimp [lk_alloc_ctor]; rintro ⟨rt, tag, numObjs, scalarSz, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_alloc_ctor_body; dsimp only [lkAllocCtorSpec] at hspec
  by_cases hbad : lkMaxCtorTag < tag.toNat ∨ lkMaxCtorNumObjs < numObjs.toNat ∨
      lkMaxCtorScalarsSize < scalarSz.toNat
  · rw [ite_eq_left hbad] at hspec
    unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize at hbad
    by_cases ht : 243 < tag.toNat; · sym => fsteps
    · by_cases hno : 255 < numObjs.toNat; · sym => fsteps
      · have hsc : 1023 < scalarSz.toNat := by omega
        sym => fsteps
  · rw [ite_eq_right hbad] at hspec; rcases hspec with ⟨regs, live, rm, R, hm, hQ⟩
    unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize at hbad
    have htag_le : tag.toNat ≤ 243 := by omega
    have hno_le : numObjs.toNat ≤ 255 := by omega
    have hsc_le : scalarSz.toNat ≤ 1023 := by omega
    let rawNat := lkCtorRawSize numObjs.toNat scalarSz.toNat
    let alNat := lkCtorAlignedSize numObjs.toNat scalarSz.toNat
    let rawBv : BitVec 64 :=
      (8 : BitVec 64) + (numObjs.setWidth 64 <<< (3 : BitVec 64)) + scalarSz.setWidth 64
    let alBv : BitVec 64 := (rawBv + (7 : BitVec 64)) &&& ~~~(7 : BitVec 64)
    have hraw_eq : rawBv = BitVec.ofNat 64 rawNat := by
      apply BitVec.eq_of_toNat_eq
      have h1 := bv32_setWidth64_toNat numObjs; have h2 := bv32_setWidth64_toNat scalarSz
      have hsh : (numObjs.setWidth 64 <<< (3 : BitVec 64)).toNat = numObjs.toNat * 8 := by
        change (numObjs.setWidth 64 <<< (3 : Nat)).toNat = _
        rw [BitVec.toNat_shiftLeft, h1, Nat.shiftLeft_eq,
          Nat.mod_eq_of_lt (by omega : numObjs.toNat * 2 ^ 3 < 2 ^ 64)]
      dsimp only [rawBv, rawNat, lkCtorRawSize]
      rw [BitVec.toNat_add, BitVec.toNat_add, show ((8 : BitVec 64) : BitVec 64).toNat = 8 from rfl,
        hsh, h2, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 8 + numObjs.toNat * 8 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 8 + numObjs.toNat * 8 + scalarSz.toNat < 2 ^ 64)]
    have hraw_tn : (BitVec.ofNat 64 rawNat).toNat = rawNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp only [rawNat, lkCtorRawSize]; omega)]
    have hal_eq : alBv = BitVec.ofNat 64 alNat := by
      dsimp only [alBv]
      rw [hraw_eq, show ~~~(7 : BitVec 64) = 0xFFFFFFFFFFFFFFF8#64 from BitVec.eq_of_toNat_eq rfl]
      simpa [hraw_tn, alNat, lkCtorAlignedSize] using bv64_align8_eq (BitVec.ofNat 64 rawNat)
        (by rw [hraw_tn]; dsimp only [rawNat, lkCtorRawSize]; omega)
    have hal_lt : alNat < 65536 := by
      dsimp only [alNat, lkCtorAlignedSize, lkCtorRawSize, lkAlign8]; omega
    have hal_tn : (BitVec.ofNat 64 alNat).toNat = alNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hraw_toNat : rawBv.toNat = rawNat := by rw [hraw_eq, hraw_tn]
    have hal_toNat : alBv.toNat = alNat := by rw [hal_eq, hal_tn]
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val]
        refine ⟨regs, live, lkRtMetaMem rt rm ⋆ R, sep_cast hm (by ac_rfl), fun p m1 hres => ?_⟩
        rcases hres with ⟨rfl, hoom, hm1⟩ |
            ⟨regs', cap, hgeom, hp_ne, hp_al, hal_le, hcap_ac, hcap16, hcap_al, hp_fit, hnone, hm1⟩
        · sym => fsteps; tactic =>
            left; exact ⟨rfl, (congrArg (MultiMayOom regs) hal_toNat).mp hoom,
            sep_cast hm1 (by ac_rfl)⟩
        · have hal_le' : alNat ≤ cap := (congrArg (· ≤ cap) hal_toNat).mp hal_le
          have hcap_ac' : cap = allocCap alNat :=
            (congrArg (fun k => cap = allocCap k) hal_toNat).mp hcap_ac
          have hal_ge8 : 8 ≤ alNat := by
            dsimp only [alNat, lkCtorAlignedSize, lkCtorRawSize, lkAlign8]; omega
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_group (fun _ m2 =>
                (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                region p (8 + numObjs.toNat * 8) ⋆
                lkCtorTailMem p numObjs.toNat scalarSz.toNat cap ⋆
                lkRtMetaMem rt rm ⋆ R) m2) ?_ ?_
              · intro _J _ m2 hm2
                refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
                  (fun v m3 => v = BitVec.ofNat 64 alNat ∧ m3 = m2) ?_ ?_
                · intro _J2 v m3 ⟨hv, rfl⟩; subst hv; dsimp only [Blocks.get]
                  obtain ⟨w0, xs0, hxs0_len, hm2_arr⟩ := region_to_hdr_array64
                    (Nat.le_refl _) (by omega)
                    (sep_cast hm2 (by ac_rfl) : (region p (8 + numObjs.toNat * 8) ⋆
                      (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                        lkCtorTailMem p numObjs.toNat scalarSz.toNat cap ⋆
                        lkRtMetaMem rt rm ⋆ R)) m3)
                  rw [Nat.sub_self, region_zero, sep_emp] at hm2_arr
                  clear hm2
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      rename_i m4 hm4
                      have hhdr_eq :=
                        lkMkCtorHdr_toWord_eq tag numObjs scalarSz htag_le hno_le hsc_le
                      dsimp only at hhdr_eq
                      have hm4_hdr : (array64 (p + 8#64) xs0 ⋆
                          (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                           LeanObjHdr.bytesRep.atPtr p
                             (lkMkCtorHdr tag.toNat numObjs.toNat scalarSz.toNat) ⋆
                           lkCtorTailMem p numObjs.toNat scalarSz.toNat cap ⋆
                           lkRtMetaMem rt rm ⋆ R)) m4 := by
                        change (array64 (p + 8#64) xs0 ⋆ (MultiHeapInv rt regs' _ ⋆
                          cell64 p (lkMkCtorHdr tag.toNat numObjs.toNat scalarSz.toNat).toWord ⋆
                          lkCtorTailMem p numObjs.toNat scalarSz.toNat cap ⋆
                          lkRtMetaMem rt rm ⋆ R)) m4
                        rw [← hhdr_eq]; framecalc using hm4
                      generalize hF_eq : (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                          LeanObjHdr.bytesRep.atPtr p
                            (lkMkCtorHdr tag.toNat numObjs.toNat scalarSz.toNat) ⋆
                          lkCtorTailMem p numObjs.toNat scalarSz.toNat cap ⋆
                          lkRtMetaMem rt rm ⋆ R) = F at hm4_hdr
                      have hno_tn := bv32_setWidth64_toNat numObjs
                      refine wp_while_record (ts := [i64]) (α := BitVec 64 × List (BitVec 64))
                        (fun s => (s.1, ())) (fun s => numObjs.toNat - s.1.toNat)
                        (fun s => s.1.toNat ≤ numObjs.toNat ∧ s.2.length = numObjs.toNat ∧
                          s.2.take s.1.toNat = List.replicate s.1.toNat 1#64)
                        (fun s => array64 (p + 8#64) s.2) F
                        (fun _L hL => hL (0#64, xs0) m4 ⟨Nat.zero_le _, hxs0_len, rfl⟩ hm4_hdr)
                        fun _L ⟨i, xs⟩ m5 ⟨hi_le, hxl, htk⟩ hm5 ih => ?_
                      dsimp only [Blocks.get] at hi_le hxl htk hm5 ⊢
                      by_cases hilt : i.toNat < numObjs.toNat
                      · have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                            Nat.mod_eq_of_lt (by omega)]
                        sym =>
                          fsteps_nogrp
                          tactic =>
                            rename_i hm6
                            exact ih (i + 1#64, xs.set i.toNat 1#64) _
                              (by dsimp only; rw [hi1]; omega)
                              ⟨by dsimp only; rw [hi1]; omega, by simp [hxl],
                               by dsimp only; rw [hi1]; exact list_take_set_replicate hxl hilt htk⟩
                              (by framecalc using hm6)
                      · have hxs_rep : xs = List.replicate numObjs.toNat 1#64 := by
                          rw [← List.take_length (l := xs), hxl,
                            ← (by omega : i.toNat = numObjs.toNat)]
                          exact htk
                        rw [hxs_rep, ← hF_eq] at hm5; unfold lkRtMetaMem at hm5
                        sym =>
                          fsteps
                          tactic =>
                            rename_i hm6; right
                            refine ⟨regs', cap, hgeom, hp_ne, hp_al,
                              isTaggedScalar_of_align16 hp_al, hal_le', hcap_ac', hcap16,
                              hcap_al, hp_fit, hnone, ?_⟩
                            unfold lkRtMetaMem; dsimp only; rw [BitVec.ofNat_toNat]; sep_ac hm6
                · intro J2 hJ2
                  have hult_cs : alBv.ult 65536#64 = true := by
                    unfold BitVec.ult; rw [hal_toNat]; simp [hal_lt]
                  exact FC.Head.head_wp_cmp_ult rfl rfl ⟨fun _ => hJ2 _ m2 ⟨hal_eq, rfl⟩,
                    fun hf => absurd (hult_cs.symm.trans hf) (by decide)⟩
              · intro J hJ
                by_cases hgt : rawNat < alNat
                · have hugt : rawBv.ult alBv = true := by
                    unfold BitVec.ult; rw [hraw_toNat, hal_toNat]; simp [hgt]
                  have hge_al : 8 + numObjs.toNat * 8 + 8 ≤ alNat := by
                    dsimp only [rawNat, alNat, lkCtorRawSize, lkCtorAlignedSize, lkAlign8] at hgt ⊢
                    omega
                  have hsplit4 : region p cap =
                      (region p (8 + numObjs.toNat * 8) ⋆
                       region (p + BitVec.ofNat 64 (8 + numObjs.toNat * 8))
                         (alNat - 8 - (8 + numObjs.toNat * 8)) ⋆
                       region (p + BitVec.ofNat 64 (alNat - 8)) 8 ⋆
                       region (p + BitVec.ofNat 64 alNat) (cap - alNat)) := by
                    rw [region_split_at (a := alNat) hal_le' (by omega),
                      region_split_at (p := p) (a := alNat - 8) (by omega) (by omega),
                      region_split_at (p := p) (a := 8 + numObjs.toNat * 8) (by omega) (by omega),
                      show alNat - (alNat - 8) = 8 by omega]
                  have htail_addr : p + BitVec.ofNat 64 alNat - 8#64 =
                      p + BitVec.ofNat 64 (alNat - 8) := by
                    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, ← BitVec.sub_eq_add_neg]; congr 1
                    apply BitVec.eq_of_toNat_eq
                    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hal_tn]; change 8 ≤ _; omega),
                      hal_tn, show (8#64 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt (by omega)]
                  have hm1_sp := hm1; rw [hsplit4, ← htail_addr] at hm1_sp
                  obtain ⟨wt, hm1_cell⟩ := sep_ex_l.mp (sep_mono
                    (fun _ hx => region_to_cell_bits (b := 8) hx)
                    (sep_cast hm1_sp (by ac_rfl) : (region (p + BitVec.ofNat 64 alNat - 8#64) 8 ⋆
                      (region p (8 + numObjs.toNat * 8) ⋆
                       region (p + BitVec.ofNat 64 (8 + numObjs.toNat * 8))
                         (alNat - 8 - (8 + numObjs.toNat * 8)) ⋆
                       region (p + BitVec.ofNat 64 alNat) (cap - alNat) ⋆
                       MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                       lkRtMetaMem rt rm ⋆ R)) m1))
                  refine FC.Head.head_wp_cmp_ugt rfl rfl
                    ⟨fun _ => FC.Head.head_wp_add rfl rfl (FC.Head.head_wp_sub rfl rfl ?_),
                     fun hf => absurd (hugt.symm.trans hf) (by decide)⟩
                  have hst := store_cell64 (v0 := wt) 0#64 hm1_cell
                  refine ⟨(congrArg (fun a => storeOk m1 i64 (p + a - 8#64))
                    hal_eq.symm).mp hst.1, ?_⟩
                  have hm2 : (cell64 (p + BitVec.ofNat 64 alNat - 8#64) 0#64 ⋆
                      (region p (8 + numObjs.toNat * 8) ⋆
                       region (p + BitVec.ofNat 64 (8 + numObjs.toNat * 8))
                         (alNat - 8 - (8 + numObjs.toNat * 8)) ⋆
                       region (p + BitVec.ofNat 64 alNat) (cap - alNat) ⋆
                       MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                       lkRtMetaMem rt rm ⋆ R)) (storeMem m1 i64 (p + alBv - 8#64) 0#64) := by
                    rw [hal_eq]; exact hst.2
                  rw [htail_addr] at hm2; apply hJ () _
                  unfold lkCtorTailMem; dsimp only; rw [ite_eq_left hgt]; sep_ac hm2
                · have hugt : rawBv.ult alBv = false := by
                    unfold BitVec.ult; rw [hraw_toNat, hal_toNat]; simp [hgt]
                  have hcap_ge : 8 + numObjs.toNat * 8 ≤ cap := by
                    dsimp only [alNat, lkCtorAlignedSize, lkCtorRawSize, lkAlign8] at hal_le'
                    omega
                  have hsp2 := region_split_at (p := p) (a := 8 + numObjs.toNat * 8)
                    hcap_ge (by omega)
                  exact FC.Head.head_wp_cmp_ugt rfl rfl
                    ⟨fun ht => absurd (ht.symm.trans hugt) (by decide),
                     fun _ => hJ () m1 (by
                       unfold lkCtorTailMem; dsimp only; rw [ite_eq_right hgt]
                       rw [hsp2] at hm1; sep_ac hm1)⟩

/-- WP soundness proof for `lk_alloc_ctor` against `lkAllocCtorRegionSpec` (derived directly from
`lk_alloc_ctor_wp` via `lkCtorTailMem_to_region`). -/
theorem lk_alloc_ctor_region_wp (Γ : Env) (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec) :
    ∀ xs m Q X, lkAllocCtorRegionSpec xs m Q X → Func.wp Γ lk_alloc_ctor.body xs m Q X := by
  rintro ⟨rt, tag, numObjs, scalarSz, ⟨⟩⟩ m Q X hspec
  apply lk_alloc_ctor_wp Γ hMalloc; dsimp only [lkAllocCtorSpec, lkAllocCtorRegionSpec] at hspec ⊢
  by_cases hbad : lkMaxCtorTag < tag.toNat ∨ lkMaxCtorNumObjs < numObjs.toNat ∨
      lkMaxCtorScalarsSize < scalarSz.toNat
  · rw [ite_eq_left hbad] at hspec ⊢; exact hspec
  · rw [ite_eq_right hbad] at hspec ⊢
    rcases hspec with ⟨regs, live, rm, R, hm, hQ⟩
    refine ⟨regs, live, rm, R, hm, fun p m' hres => hQ p m' ?_⟩
    rcases hres with hoom | ⟨regs', cap, hgeom, hp_ne, hp_al, hp_sc, hal_le, hcap_ac, h16, hmod,
        hp_fit, hnone, hm'⟩
    · exact Or.inl hoom
    · right
      refine ⟨regs', cap, hgeom, hp_ne, hp_al, hp_sc, hal_le, hcap_ac, h16, hmod, hp_fit, hnone, ?_⟩
      have hreg := sep_mono
        (P' := region (p + BitVec.ofNat 64 (8 + numObjs.toNat * 8)) (cap - (8 + numObjs.toNat * 8)))
        (fun _ hx => lkCtorTailMem_to_region hal_le (by omega) hx)
        (sep_cast hm' (by ac_rfl) : (lkCtorTailMem p numObjs.toNat scalarSz.toNat cap ⋆
          (MultiHeapInv rt regs' (live.insert p cap) ⋆
           lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
           LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr tag.toNat numObjs.toNat scalarSz.toNat) ⋆
           array64 (p + 8#64) (List.replicate numObjs.toNat 1#64) ⋆ R)) m')
      sep_ac hreg

/-- WP soundness proof for `lk_ctor_set_tag` against `lkCtorSetTagSpec`. -/
theorem lk_ctor_set_tag_wp (Γ : Env) :
    ∀ xs m Q X, lkCtorSetTagSpec xs m Q X → Func.wp Γ lk_ctor_set_tag.body xs m Q X := by
  dsimp [lk_ctor_set_tag]; rintro ⟨o, newTag, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_ctor_set_tag_body; dsimp only [lkCtorSetTagSpec] at hspec
  by_cases hbad : lkMaxCtorTag < newTag.toNat
  · rw [ite_eq_left hbad] at hspec; unfold lkMaxCtorTag at hbad; sym => fsteps
  · rw [ite_eq_right hbad] at hspec; unfold lkMaxCtorTag at hbad
    rcases hspec with ⟨hdr, R, hm, hQ⟩; change (cell64 o hdr.toWord ⋆ R) m at hm
    have htw : newTag.setWidth 64 = (BitVec.ofNat 8 newTag.toNat).setWidth 64 := by
      apply BitVec.eq_of_toNat_eq
      rw [bv32_setWidth64_toNat, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : newTag.toNat < 2 ^ 8),
        Nat.mod_eq_of_lt (by omega : newTag.toNat < 2 ^ 64)]
    have hwr : (hdr.toWord &&& 0x00FFFFFFFFFFFFFF#64) ||| (newTag.setWidth 64 <<< 56#64) =
        ({ hdr with tag := BitVec.ofNat 8 newTag.toNat } : LeanObjHdr).toWord := by
      change (hdr.toWord &&& 0x00FFFFFFFFFFFFFF#64) ||| (newTag.setWidth 64 <<< (56 : Nat)) = _
      rw [htw]; exact leanObjHdr_withTag_toWord hdr (BitVec.ofNat 8 newTag.toNat)
    sym =>
      fsteps
      tactic =>
        rename_i hm1
        change (cell64 o ({ hdr with tag := BitVec.ofNat 8 newTag.toNat } : LeanObjHdr).toWord ⋆
          R) _
        rw [← hwr]; framecalc using hm1

/-- WP soundness proof for `lk_ctor_get` against `lkCtorGetSpec`. -/
theorem lk_ctor_get_wp (Γ : Env) :
    ∀ xs m Q X, lkCtorGetSpec xs m Q X → Func.wp Γ lk_ctor_get.body xs m Q X := by
  dsimp [lk_ctor_get]; rintro ⟨o, i, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_ctor_get_body; sym => fsteps

/-- WP soundness proof for `lk_ctor_set` against `lkCtorSetSpec`. -/
theorem lk_ctor_set_wp (Γ : Env) :
    ∀ xs m Q X, lkCtorSetSpec xs m Q X → Func.wp Γ lk_ctor_set.body xs m Q X := by
  dsimp [lk_ctor_set]; rintro ⟨o, i, v, ⟨⟩⟩ m Q X ⟨old, R, hm, hQ⟩
  unfold Func.wp lk_ctor_set_body; sym => fsteps; tactic => rename_i hm1; framecalc using hm1

/-- WP soundness proof for `lk_ctor_get_uint8` against `lkCtorGetU8Spec`. -/
theorem lk_ctor_get_uint8_wp (Γ : Env) :
    ∀ xs m Q X, lkCtorGetU8Spec xs m Q X → Func.wp Γ lk_ctor_get_uint8.body xs m Q X := by
  dsimp [lk_ctor_get_uint8]; rintro ⟨o, off, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_ctor_get_uint8_body; sym => fsteps

/-- WP soundness proof for `lk_ctor_set_uint8` against `lkCtorSetU8Spec`. -/
theorem lk_ctor_set_uint8_wp (Γ : Env) :
    ∀ xs m Q X, lkCtorSetU8Spec xs m Q X → Func.wp Γ lk_ctor_set_uint8.body xs m Q X := by
  dsimp [lk_ctor_set_uint8]; rintro ⟨o, off, v, ⟨⟩⟩ m Q X ⟨old, R, hm, hQ⟩
  unfold Func.wp lk_ctor_set_uint8_body
  have hmask : (v &&& 255#32).setWidth 8 = v.setWidth 8 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_and,
      show (255#32 : BitVec 32).toNat = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
  sym => fsteps; tactic => rename_i hm1; rw [hmask] at hm1; framecalc using hm1

/-- WP soundness proof for `lk_ctor_get_uint64` against `lkCtorGetU64Spec`. -/
theorem lk_ctor_get_uint64_wp (Γ : Env) :
    ∀ xs m Q X, lkCtorGetU64Spec xs m Q X → Func.wp Γ lk_ctor_get_uint64.body xs m Q X := by
  dsimp [lk_ctor_get_uint64]; rintro ⟨o, off, ⟨⟩⟩ m Q X ⟨v, R, hm, hQ⟩
  unfold Func.wp lk_ctor_get_uint64_body; sym => fsteps

/-- WP soundness proof for `lk_ctor_set_uint64` against `lkCtorSetU64Spec`. -/
theorem lk_ctor_set_uint64_wp (Γ : Env) :
    ∀ xs m Q X, lkCtorSetU64Spec xs m Q X → Func.wp Γ lk_ctor_set_uint64.body xs m Q X := by
  dsimp [lk_ctor_set_uint64]; rintro ⟨o, off, v, ⟨⟩⟩ m Q X ⟨old, R, hm, hQ⟩
  unfold Func.wp lk_ctor_set_uint64_body; sym => fsteps; tactic => rename_i hm1; framecalc using hm1

/-- WP soundness proof for `lk_sarray_elem_size` against `lkSArrayElemSizeSpec`. -/
theorem lk_sarray_elem_size_wp (Γ : Env) :
    ∀ xs m Q X, lkSArrayElemSizeSpec xs m Q X → Func.wp Γ lk_sarray_elem_size.body xs m Q X := by
  dsimp [lk_sarray_elem_size]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨hdr, R, hm, hQ⟩
  unfold Func.wp lk_sarray_elem_size_body; change (cell64 o hdr.toWord ⋆ R) m at hm
  have hmask : (((hdr.toWord >>> (48 : BitVec 64)) &&& (255 : BitVec 64)) &&&
      (127 : BitVec 64)).setWidth 32 = (hdr.other &&& 0x7F#8).setWidth 32 := by
    change (((hdr.toWord >>> (48 : Nat)) &&& 255#64) &&& 127#64).setWidth 32 = _
    rw [leanObjHdr_toWord_other hdr]; apply BitVec.eq_of_toNat_eq; have := hdr.other.isLt
    simp only [BitVec.toNat_setWidth, BitVec.toNat_and,
      show (127#64 : BitVec 64).toNat = 127 from rfl,
      show (0x7F#8 : BitVec 8).toNat = 127 from rfl,
      Nat.mod_eq_of_lt (by omega : hdr.other.toNat < 2 ^ 64)]
  sym => fsteps; tactic => exact hmask ▸ hQ

/-- WP soundness proof for `lk_string_size` against `lkStringSizeSpec`. -/
theorem lk_string_size_wp (Γ : Env) :
    ∀ xs m Q X, lkStringSizeSpec xs m Q X → Func.wp Γ lk_string_size.body xs m Q X := by
  dsimp [lk_string_size]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨sz, R, hm, hQ⟩
  unfold Func.wp lk_string_size_body; sym => fsteps

/-- WP soundness proof for `lk_string_len` against `lkStringLenSpec`. -/
theorem lk_string_len_wp (Γ : Env) :
    ∀ xs m Q X, lkStringLenSpec xs m Q X → Func.wp Γ lk_string_len.body xs m Q X := by
  dsimp [lk_string_len]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨len, R, hm, hQ⟩
  unfold Func.wp lk_string_len_body; sym => fsteps

/-- WP soundness proof for `lk_string_byte_at` against `lkStringByteAtSpec`. -/
theorem lk_string_byte_at_wp (Γ : Env) :
    ∀ xs m Q X, lkStringByteAtSpec xs m Q X → Func.wp Γ lk_string_byte_at.body xs m Q X := by
  dsimp [lk_string_byte_at]; rintro ⟨o, i, ⟨⟩⟩ m Q X ⟨b, R, hm, hQ⟩
  unfold Func.wp lk_string_byte_at_body; sym => fsteps

/-! ## 5. Growable `del_stack` Buffer Helpers & `lk_del_push` WP Proof -/

theorem lkDelStackMem_to_bytes {rm : LkRtMeta} {Q dsRest : List (BitVec 64)}
    {dsCapBytes : Nat} {m : Mem 64} (hcap : 0 < rm.delCap)
    (hlen : Q.length + dsRest.length = rm.delCap) (hle : rm.delCap * 8 ≤ dsCapBytes)
    (hfit : dsCapBytes ≤ 2 ^ 64) (hm : lkDelStackMem rm Q dsRest dsCapBytes m) :
    ∃ bs : List UInt8, bs.length = dsCapBytes ∧
      bs.take (8 * (Q ++ dsRest).length) = bytes64 (Q ++ dsRest) ∧
      bs.take (8 * Q.length) = bytes64 Q ∧ bytes rm.delStack bs m := by
  unfold lkDelStackMem at hm; rw [ite_eq_right (by omega : rm.delCap ≠ 0)] at hm
  obtain ⟨m1, m2, rfl, hd, h1, ⟨bsTail, htailLen, rfl⟩⟩ := sep_iff.mp hm
  have h1_eq : m1 = (bytesOf (t := i64) (Q ++ dsRest)).At rm.delStack := by
    rw [array64_eq_array] at h1
    exact array_eq_bytesOf (t := i64) _ _
      (by show 8 * (Q ++ dsRest).length ≤ 2 ^ 64; simp; omega) h1
  have hbof : bytesOf (t := i64) (Q ++ dsRest) = bytes64 (Q ++ dsRest) := by
    induction (Q ++ dsRest) with | nil => rfl | cons _ _ ih =>
      unfold bytesOf bytes64 at ih ⊢; simp only [List.flatMap_cons]; rw [ih]; rfl
  rw [hbof] at h1_eq; subst h1_eq
  have hlen1 : (bytes64 (Q ++ dsRest)).length = rm.delCap * 8 := by
    rw [bytes64_length, List.length_append]; omega
  have hjoin :=
    (congrFun (eq_append_At rm.delStack (bytes64 (Q ++ dsRest)) bsTail (by omega)) _).mpr
    (by rw [hlen1]; exact sep_iff.mpr ⟨_, _, rfl, hd, rfl, rfl⟩)
  refine ⟨bytes64 (Q ++ dsRest) ++ bsTail, by simp [hlen1, htailLen]; omega, ?_, ?_, hjoin⟩
  · exact List.take_left' (bytes64_length (Q ++ dsRest))
  · rw [show bytes64 (Q ++ dsRest) = bytes64 Q ++ bytes64 dsRest by
        simp [bytes64, List.flatMap_append],
      List.append_assoc, List.take_left' (bytes64_length Q)]

theorem bytes_to_lkDelStackMem {np : BitVec 64} {Q : List (BitVec 64)}
    {newCap newCapBytes : Nat} {bs : List UInt8} {m : Mem 64}
    (hqle : Q.length ≤ newCap) (hle : newCap * 8 ≤ newCapBytes) (hfit : newCapBytes ≤ 2 ^ 64)
    (hbs : bs.length = newCapBytes) (hpref : bs.take (8 * Q.length) = bytes64 Q)
    (hm : bytes np bs m) :
    ∃ dsRest' : List (BitVec 64), Q.length + dsRest'.length = newCap ∧
      (array64 np (Q ++ dsRest') ⋆
       region (np + BitVec.ofNat 64 (newCap * 8)) (newCapBytes - newCap * 8)) m := by
  have heq : m = bs.At np := hm.symm; subst heq
  let b1 := bs.take (8 * Q.length)
  let b2 := (bs.drop (8 * Q.length)).take (8 * (newCap - Q.length))
  let b3 := bs.drop (newCap * 8)
  have hb1_len : b1.length = 8 * Q.length := by rw [show b1 = bytes64 Q from hpref, bytes64_length]
  have hb2_len : b2.length = 8 * (newCap - Q.length) := by simp [b2, List.length_take, hbs]; omega
  have hb3_len : b3.length = newCapBytes - newCap * 8 := by simp [b3, hbs]
  have hsplit : bs = b1 ++ (b2 ++ b3) := by
    have hdrop : bs.drop (8 * Q.length) = b2 ++ b3 := by
      have := (List.take_append_drop (8 * (newCap - Q.length)) (bs.drop (8 * Q.length))).symm
      rw [List.drop_drop, show 8 * Q.length + 8 * (newCap - Q.length) = newCap * 8 by omega] at this
      exact this
    rw [← hdrop, List.take_append_drop]
  have hm1 : (Eq (b1.At np) ⋆ Eq ((b2 ++ b3).At (np + BitVec.ofNat 64 b1.length))) (bs.At np) := by
    have hsp := eq_append_At np b1 (b2 ++ b3) (by simp [hb1_len, hb2_len, hb3_len]; omega)
    rw [← hsplit] at hsp; exact (congrFun hsp (bs.At np)).mp rfl
  have hm2 : (Eq (b1.At np) ⋆ Eq (b2.At (np + BitVec.ofNat 64 (8 * Q.length))) ⋆
      Eq (b3.At (np + BitVec.ofNat 64 (newCap * 8)))) (bs.At np) := by
    rw [hb1_len] at hm1
    have hsp2 := eq_append_At (np + BitVec.ofNat 64 (8 * Q.length)) b2 b3
      (by simp [hb2_len, hb3_len]; omega)
    rw [show np + BitVec.ofNat 64 (8 * Q.length) + BitVec.ofNat 64 b2.length =
        np + BitVec.ofNat 64 (newCap * 8) by rw [hb2_len, addr_off_add]; congr 2; omega] at hsp2
    rw [hsp2] at hm1; exact sep_cast hm1 (by ac_rfl)
  have harrQ : array64 np Q (b1.At np) := by
    rw [show b1 = bytes64 Q from hpref]; exact array64_bytes np Q (by omega)
  obtain ⟨dsRest', hdsLen, hdsArr⟩ := region_to_array64 (newCap - Q.length) (by omega)
    (⟨b2, hb2_len, rfl⟩ : region (np + BitVec.ofNat 64 (8 * Q.length)) (8 * (newCap - Q.length)) _)
  refine ⟨dsRest', by omega, ?_⟩; rw [array64_append]
  exact sep_cast (sep_mono2 (sep_mono2 (fun _ h => h ▸ harrQ) (fun _ h => h ▸ hdsArr))
    (fun _ h => h ▸ (⟨b3, hb3_len, rfl⟩ : region _ _ _)) _ hm2) (by ac_rfl)

/-- Generalized `c0_mheap_realloc` adapter for growing `rt->del_stack` from `rm.delCap` to any
`newCap` with `rm.delCap < newCap ≤ 0x10000000`, preserving `Q` and propagating `MultiMayOom`
and disjointness of the newly allocated buffer. -/
theorem c0MheapRealloc_delStack {rt : BitVec 64} {regs : List RegionEntry}
    {live : AllocMap} {rm : LkRtMeta} {Q dsRest : List (BitVec 64)} {dsCapBytes newCap : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} {Qpost : Post [i64]} {X : XPost}
    (hQle : Q.length ≤ rm.delCap) (hnc_gt : rm.delCap < newCap) (hnc_le : newCap ≤ 0x10000000)
    (hcap0 : rm.delCap = 0 → rm.delStack = 0#64 ∧ dsRest = [] ∧ dsCapBytes = 0)
    (hcapPos : 0 < rm.delCap → rm.delStack ≠ 0#64 ∧ live rm.delStack = some dsCapBytes ∧
      rm.delCap * 8 ≤ dsCapBytes ∧ dsCapBytes ≤ 2 ^ 64 ∧ Q.length + dsRest.length = rm.delCap)
    (hm : (MultiHeapInv rt regs live ⋆ lkDelStackMem rm Q dsRest dsCapBytes ⋆ F) m)
    (hK : ∀ np m2,
      ((np = 0#64 ∧ MultiMayOom regs (newCap * 8) ∧
        (MultiHeapInv rt regs live ⋆ lkDelStackMem rm Q dsRest dsCapBytes ⋆ F) m2) ∨
       (np ≠ 0#64 ∧ ∃ regs' newCapBytes dsR',
        SameRegionsGeom regs regs' ∧ np.toNat % 16 = 0 ∧
        newCap * 8 ≤ newCapBytes ∧ newCapBytes ≤ 2 ^ 64 ∧ Q.length + dsR'.length = newCap ∧
        (if rm.delCap = 0 then live np = none else (AllocMap.erase live rm.delStack) np = none) ∧
        let live' := if rm.delCap = 0 then AllocMap.insert live np newCapBytes
                     else AllocMap.insert (AllocMap.erase live rm.delStack) np newCapBytes
        (MultiHeapInv rt regs' live' ⋆ array64 np (Q ++ dsR') ⋆
         region (np + BitVec.ofNat 64 (newCap * 8)) (newCapBytes - newCap * 8) ⋆ F) m2)) →
      Qpost (np, ()) m2) :
    c0MheapReallocSpec (rt, rm.delStack, BitVec.ofNat 64 newCap <<< (3 : BitVec 64), ())
      m Qpost X := by
  have hnc_bytes : (BitVec.ofNat 64 newCap <<< (3 : BitVec 64)).toNat = newCap * 8 := by
    change (BitVec.ofNat 64 newCap <<< (3 : Nat)).toNat = _
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  dsimp only [c0MheapReallocSpec]
  by_cases hcz : rm.delCap = 0
  · have ⟨hds0, _, _⟩ := hcap0 hcz; have hq0 : Q = [] := List.length_eq_zero_iff.mp (by omega)
    rw [ite_eq_left hds0]; dsimp only [c0MheapMallocSpec]
    unfold lkDelStackMem at hm; rw [ite_eq_left hcz, sep_emp] at hm
    refine ⟨regs, live, F, sep_cast hm (by ac_rfl), fun np m2 hres => hK np m2 ?_⟩
    rcases hres with ⟨rfl, hoom, hm2⟩ |
        ⟨regs', newCapBytes, hgeom, hnp_ne, hnp_al, hsz_le, _, _, _, hnp_fit, hlive_none, hm2⟩
    · left
      have hoom' : MultiMayOom regs (newCap * 8) := by
        simpa only [show (BitVec.ofNat 64 newCap <<< (3 : BitVec 64)).toNat = newCap * 8 from
          hnc_bytes] using hoom
      refine ⟨rfl, hoom', ?_⟩; unfold lkDelStackMem; rw [ite_eq_left hcz, sep_emp]; sep_ac hm2
    · have hsz_le' : newCap * 8 ≤ newCapBytes :=
        (congrArg (· ≤ newCapBytes) (by
          change (BitVec.ofNat 64 newCap <<< (3 : BitVec 64)).toNat = newCap * 8
          exact hnc_bytes)).mp hsz_le
      have hsp : region np newCapBytes = (region np (8 * newCap) ⋆
          region (np + BitVec.ofNat 64 (newCap * 8)) (newCapBytes - newCap * 8)) := by
        simpa [Nat.mul_comm] using region_split_at (p := np) (a := newCap * 8) hsz_le' (by omega)
      rw [hsp] at hm2
      have hm2_a := sep_mono (P' := fun m' => ∃ xs, xs.length = newCap ∧ array64 np xs m')
        (fun _ hx => region_to_array64 newCap (by omega) hx)
        (sep_cast hm2 (by ac_rfl) : (region np (8 * newCap) ⋆
          (region (np + BitVec.ofNat 64 (newCap * 8)) (newCapBytes - newCap * 8) ⋆
           MultiHeapInv rt regs' (AllocMap.insert live np newCapBytes) ⋆ F)) m2)
      obtain ⟨xs, hm2_a'⟩ := sep_ex_l.mp hm2_a; obtain ⟨hxs_len, hm2_arr⟩ := sep_pure_l.mp hm2_a'
      right; refine ⟨hnp_ne, regs', newCapBytes, xs, hgeom, hnp_al, hsz_le', by omega,
        by simp [hq0, hxs_len], by simp only [hcz, ↓reduceIte]; exact hlive_none, ?_⟩
      simp only [hcz, ↓reduceIte, hq0, List.nil_append]; sep_ac hm2_arr
  · have ⟨hds_ne, hds_live, hds_le, hds_fit, hds_sum⟩ := hcapPos (by omega)
    have hm_b := sep_mono (P' := fun m' => ∃ bs, bs.length = dsCapBytes ∧
        bs.take (8 * (Q ++ dsRest).length) = bytes64 (Q ++ dsRest) ∧
        bs.take (8 * Q.length) = bytes64 Q ∧ bytes rm.delStack bs m')
      (fun _ hx => lkDelStackMem_to_bytes (by omega) hds_sum hds_le hds_fit hx)
      (sep_cast hm (by ac_rfl) :
        (lkDelStackMem rm Q dsRest dsCapBytes ⋆ (MultiHeapInv rt regs live ⋆ F)) m)
    obtain ⟨bs, hm_b1⟩ := sep_ex_l.mp hm_b; obtain ⟨hbs_len, hm_b2⟩ := sep_pure_l.mp hm_b1
    obtain ⟨hbs_full, hm_b3⟩ := sep_pure_l.mp hm_b2
    obtain ⟨hbs_pref, hm_bytes⟩ := sep_pure_l.mp hm_b3; rw [ite_eq_right hds_ne]
    refine ⟨regs, live, F, dsCapBytes, bs, hds_live, hbs_len, sep_cast hm_bytes (by ac_rfl), ?_⟩
    rw [ite_eq_right (by
      intro hz
      have h1 : (BitVec.ofNat 64 newCap <<< (3 : BitVec 64)).toNat = 0 := congrArg BitVec.toNat hz
      rw [hnc_bytes] at h1; omega)]
    intro np m2 hres; apply hK np m2
    rcases hres with ⟨rfl, hoom, hm2⟩ |
        ⟨regs', newCapBytes, bs', hgeom, hnp_ne, hnp_al, hsz_le, _, _, _,
          hnp_fit, hlive_none, hbs'_len, hbs'_pref, hm2⟩
    · have hoom' : MultiMayOom regs (newCap * 8) := by
        simpa only [show (BitVec.ofNat 64 newCap <<< (3 : BitVec 64)).toNat = newCap * 8 from
          hnc_bytes] using hoom
      have hm2_ds := sep_mono
        (P' := fun m' => ∃ dsR, (Q ++ dsRest).length + dsR.length = rm.delCap ∧
          (array64 rm.delStack ((Q ++ dsRest) ++ dsR) ⋆
           region (rm.delStack + BitVec.ofNat 64 (rm.delCap * 8)) (dsCapBytes - rm.delCap * 8)) m')
        (fun _ hx => bytes_to_lkDelStackMem (Q := Q ++ dsRest) (by simp; omega) hds_le hds_fit
          hbs_len hbs_full hx)
        (sep_cast hm2 (by ac_rfl) : (bytes rm.delStack bs ⋆ (MultiHeapInv rt regs live ⋆ F)) m2)
      obtain ⟨dsR, hm2_ds1⟩ := sep_ex_l.mp hm2_ds
      obtain ⟨hdsR_len, hm2_arr⟩ := sep_pure_l.mp hm2_ds1
      have hdsR0 : dsR = [] := List.length_eq_zero_iff.mp (by simp at hdsR_len; omega)
      subst hdsR0; simp only [List.append_nil] at hm2_arr
      left; refine ⟨rfl, hoom', ?_⟩; unfold lkDelStackMem; rw [ite_eq_right hcz]; sep_ac hm2_arr
    · have hsz_le' : newCap * 8 ≤ newCapBytes := (congrArg (· ≤ newCapBytes) hnc_bytes).mp hsz_le
      have hpref_q : bs'.take (8 * Q.length) = bytes64 Q := by
        have ht := congrArg (List.take (8 * Q.length)) hbs'_pref
        rw [List.take_take, List.take_take] at ht
        have hmin_eq : min (8 * Q.length) (min dsCapBytes
            (BitVec.ofNat 64 newCap <<< (3 : BitVec 64)).toNat) = 8 * Q.length :=
          Nat.min_eq_left (by rw [hnc_bytes]; omega)
        rw [(congrArg (fun k => bs'.take k = bs.take k) hmin_eq).mp ht, hbs_pref]
      have hm2_ds := sep_mono (P' := fun m' => ∃ dsR', Q.length + dsR'.length = newCap ∧
          (array64 np (Q ++ dsR') ⋆
           region (np + BitVec.ofNat 64 (newCap * 8)) (newCapBytes - newCap * 8)) m')
        (fun _ hx => bytes_to_lkDelStackMem (by omega) hsz_le'
          (by omega) hbs'_len hpref_q hx)
        (sep_cast hm2 (by ac_rfl) : (bytes np bs' ⋆
          (MultiHeapInv rt regs'
            (AllocMap.insert (AllocMap.erase live rm.delStack) np newCapBytes) ⋆
           F)) m2)
      obtain ⟨dsR', hm2_ds1⟩ := sep_ex_l.mp hm2_ds
      obtain ⟨hdsR'_len, hm2_arr⟩ := sep_pure_l.mp hm2_ds1
      right; refine ⟨hnp_ne, regs', newCapBytes, dsR', hgeom, hnp_al, hsz_le', by omega,
        hdsR'_len, by simp only [hcz, ↓reduceIte]; exact hlive_none, ?_⟩
      simp only [hcz, ↓reduceIte]; sep_ac hm2_arr

/-- WP soundness proof for `lk_del_push` against `lkDelPushSpec`. -/
theorem lk_del_push_wp (Γ : Env) (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec) :
    ∀ xs m Qpost X, lkDelPushSpec xs m Qpost X → Func.wp Γ lk_del_push.body xs m Qpost X := by
  dsimp [lk_del_push]; rintro ⟨rt, o, ⟨⟩⟩ m Qpost X
    ⟨regs, live, rm, Q, dsRest, dsCapBytes, R, hdelLen, hdelLe, hcap0, hcapPos, hm, hPost⟩
  have hcap_lt64 : rm.delCap < 2 ^ 64 := by
    by_cases h0 : rm.delCap = 0; · omega
    · have ⟨_, _, _, _, _⟩ := hcapPos (by omega); omega
  have hlen_tn : (BitVec.ofNat 64 rm.delLen).toNat = Q.length := by
    rw [hdelLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcap_tn : (BitVec.ofNat 64 rm.delCap).toNat = rm.delCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt64]
  unfold Func.wp lk_del_push_body; unfold lkRtMetaMem at hm
  sym => fsteps_nogrp; ftactic =>
    refine wp_join_group (fun _ m1 =>
      ∃ (regs1 : List RegionEntry) (live1 : AllocMap) (rm1 : LkRtMeta)
        (dsRest1 : List (BitVec 64)) (dsCapBytes1 : Nat),
        rm1.delLen = Q.length ∧ Q.length < rm1.delCap ∧ rm1.delCap * 8 ≤ dsCapBytes1 ∧
        dsCapBytes1 ≤ 2 ^ 64 ∧ Q.length + dsRest1.length = rm1.delCap ∧
        (MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt rm1 ⋆
         lkDelStackMem rm1 Q dsRest1 dsCapBytes1 ⋆ R) m1 ∧
        ∀ m2, (MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt { rm1 with delLen := Q.length + 1 } ⋆
          lkDelStackMem { rm1 with delLen := Q.length + 1 } (Q ++ [o]) dsRest1.tail
            dsCapBytes1 ⋆ R) m2 → Qpost (1#64, ()) m2) ?_ ?_
    · intro _J _ m1 ⟨regs1, live1, rm1, dsRest1, dsCapBytes1, hlen1, hlt1, hle1, hfit1,
          hsum1, hm1, hQ1⟩
      cases hds : dsRest1 with
      | nil => simp [hds] at hsum1; omega
      | cons d dsTail =>
          rw [hds] at hm1 hsum1; unfold lkDelStackMem at hm1
          rw [ite_eq_right (by omega : rm1.delCap ≠ 0)] at hm1; unfold lkRtMetaMem at hm1
          have hq_idx : Q.length < (Q ++ d :: dsTail).length := by simp
          have hmul : (BitVec.ofNat 64 rm.delLen * 8#64).toNat / 8 = Q.length := by
            rw [BitVec.toNat_mul, hlen_tn, show (8#64 : BitVec 64).toNat = 8 from rfl,
              Nat.mod_eq_of_lt (by omega), Nat.mul_div_cancel _ (by decide)]
          have hq_add1 : BitVec.ofNat 64 rm.delLen + 1#64 = BitVec.ofNat 64 (Q.length + 1) := by
            rw [hdelLen, BitVec.ofNat_add]
          sym => fsteps; tactic =>
            rename_i m2 hm2; unfold lkRtMetaMem lkDelStackMem; dsimp only
            rw [ite_eq_right (by omega : rm1.delCap ≠ 0), hds, List.tail_cons,
              ← list_set_append_cons Q d o dsTail, ← hq_add1]
            have hhm2 : (array64 rm1.delStack ((Q ++ d :: dsTail).set Q.length o) ⋆
                cell64 (rt + 1560#64) (BitVec.ofNat 64 rm.delLen + 1#64) ⋆
                cell64 (rt + 1552#64) rm1.delStack ⋆
                cell64 (rt + 1568#64) (BitVec.ofNat 64 rm1.delCap) ⋆
                cell64 (rt + 1576#64) (BitVec.ofNat 64 rm1.liveObjs) ⋆
                cell64 (rt + 1584#64) (BitVec.ofNat 64 rm1.liveMpzLimbs) ⋆
                cell64 (rt + 1592#64) (BitVec.ofNat 64 rm1.oomDrops) ⋆
                MultiHeapInv rt regs1 live1 ⋆
                region (rm1.delStack + BitVec.ofNat 64 (rm1.delCap * 8))
                  (dsCapBytes1 - rm1.delCap * 8) ⋆ R) m2 := by framecalc using hm2
            sep_ac hhm2
    · intro J hJ; by_cases hlt : Q.length < rm.delCap
      · rw [ite_eq_left hlt] at hPost
        have hne_bv : BitVec.ofNat 64 rm.delLen ≠ BitVec.ofNat 64 rm.delCap := fun heq => by
          have := congrArg BitVec.toNat heq; rw [hlen_tn, hcap_tn] at this; omega
        have ⟨_, _, hle, hfit, hsum⟩ := hcapPos (by omega)
        sym => fsteps_nogrp; tactic =>
          exact ⟨regs, live, rm, dsRest, dsCapBytes, hdelLen, hlt, hle, hfit, hsum,
            by unfold lkRtMetaMem; sep_ac hm, hPost⟩
      · rw [ite_eq_right hlt] at hPost
        have heq_len : Q.length = rm.delCap := by omega
        have heq_bv : BitVec.ofNat 64 rm.delLen = BitVec.ofNat 64 rm.delCap := by
          rw [hdelLen, heq_len]
        sym => fsteps_nogrp; ftactic =>
          let newCapNat := if rm.delCap = 0 then 16 else rm.delCap * 2
          refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
            (fun v m1 => v = BitVec.ofNat 64 newCapNat ∧ m1 = m) ?_ ?_
          · intro _J2 v m1 ⟨hv, rfl⟩; subst hv
            refine wp_join_group (fun _ m' => 0x08000000 < rm.delCap ∧ m' = m1) ?_ ?_
            · intro _J3 _ m' ⟨hbig, hm'⟩; subst hm'; dsimp only [Blocks.get]
              sym => fsteps; tactic =>
                rename_i hm2; left; refine ⟨rfl, Or.inl hbig, ?_⟩
                unfold lkRtMetaMem; dsimp only; rw [BitVec.ofNat_toNat]; sep_ac hm2
            · intro J3 hJ3; by_cases hbig : 0x08000000 < rm.delCap
              · have hnc_eq : newCapNat = rm.delCap * 2 := by
                  simp [newCapNat, show rm.delCap ≠ 0 by omega]
                have hbad : (BitVec.ofNat 64 newCapNat).ult (BitVec.ofNat 64 rm.delCap) = true ∨
                    (0x10000000#64 : BitVec 64).ult (BitVec.ofNat 64 newCapNat) = true := by
                  by_cases hwrap : newCapNat < 2 ^ 64
                  · right; have htn : (BitVec.ofNat 64 newCapNat).toNat = newCapNat := by
                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwrap]
                    unfold BitVec.ult; rw [htn]
                    simp only [show (0x10000000#64 : BitVec 64).toNat = 0x10000000 from rfl,
                      decide_eq_true_eq]; omega
                  · left; unfold BitVec.ult; rw [hcap_tn, BitVec.toNat_ofNat, hnc_eq,
                      show (rm.delCap * 2) % 2 ^ 64 = rm.delCap * 2 - 2 ^ 64 by omega]
                    simp only [decide_eq_true_eq]; omega
                refine FC.Head.head_wp_cmp_ult rfl rfl ?_
                rcases hbad with h1 | h2
                · exact ⟨fun _ => hJ3 () m1 ⟨hbig, rfl⟩,
                    fun hf => absurd (h1.symm.trans hf) (by decide)⟩
                · by_cases h1 : (BitVec.ofNat 64 newCapNat).ult (BitVec.ofNat 64 rm.delCap) = true
                  · exact ⟨fun _ => hJ3 () m1 ⟨hbig, rfl⟩,
                      fun hf => absurd (h1.symm.trans hf) (by decide)⟩
                  · exact ⟨fun ht => absurd (ht.symm.trans (Bool.eq_false_iff.mpr h1)) (by decide),
                      fun _ => FC.Head.head_wp_cmp_ugt rfl rfl
                        ⟨fun _ => hJ3 () m1 ⟨hbig, rfl⟩,
                         fun hf => absurd (h2.symm.trans hf) (by decide)⟩⟩
              · have hnc_le : newCapNat ≤ 0x10000000 := by dsimp only [newCapNat]; split <;> omega
                have hnc_gt : rm.delCap < newCapNat := by dsimp only [newCapNat]; split <;> omega
                have hnc_tn : (BitVec.ofNat 64 newCapNat).toNat = newCapNat := by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                have hg1 : (BitVec.ofNat 64 newCapNat).ult (BitVec.ofNat 64 rm.delCap) = false := by
                  unfold BitVec.ult; rw [hnc_tn, hcap_tn]; simp; omega
                have hg2 : (0x10000000#64 : BitVec 64).ult (BitVec.ofNat 64 newCapNat) = false := by
                  unfold BitVec.ult; rw [hnc_tn]; simp; omega
                refine FC.Head.head_wp_cmp_ult rfl rfl
                  ⟨fun ht => absurd (ht.symm.trans hg1) (by decide), fun _ =>
                   FC.Head.head_wp_cmp_ugt rfl rfl
                     ⟨fun ht => absurd (ht.symm.trans hg2) (by decide), fun _ => ?_⟩⟩
                sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hRealloc; dsimp only [vals, Arg.val]
                  exact c0MheapRealloc_delStack (F := lkRtMetaMem rt rm ⋆ R) (by omega) hnc_gt
                    hnc_le hcap0 hcapPos (by unfold lkRtMetaMem; sep_ac hm) fun np m2 hres => by
                    dsimp only; clear hm
                    rcases hres with ⟨rfl, hoom, hm2⟩ | ⟨hnp_ne, regs', newCapBytes, dsR', hgeom,
                        hnp_al, hsz_le', hnp_fit, hdsR'_len, _, hm2⟩
                    · unfold lkRtMetaMem at hm2
                      sym => fsteps; tactic =>
                        rename_i hm3; left; refine ⟨rfl, Or.inr hoom, ?_⟩
                        unfold lkRtMetaMem; dsimp only; rw [BitVec.ofNat_toNat]; sep_ac hm3
                    · dsimp only at hm2; unfold lkRtMetaMem at hm2
                      sym => fsteps; tactic =>
                        rename_i hm3
                        let live1 := if rm.delCap = 0 then AllocMap.insert live np newCapBytes
                          else AllocMap.insert (AllocMap.erase live rm.delStack) np newCapBytes
                        let rm1 := { rm with delStack := np, delCap := newCapNat }
                        refine ⟨regs', live1, rm1, dsR', newCapBytes, hdelLen,
                          by dsimp only [rm1, newCapNat]; split <;> omega, hsz_le', hnp_fit,
                          hdsR'_len, ?_, fun m4 hm4 => ?_⟩
                        · unfold lkRtMetaMem lkDelStackMem
                          rw [ite_eq_right (by dsimp only [rm1, newCapNat]; split <;> omega)]
                          sep_ac hm3
                        · apply hPost 1#64 m4; right
                          refine ⟨rfl, regs', np, newCapNat, newCapBytes, dsR'.tail, hgeom,
                            rfl, hnp_ne, hnp_al, hsz_le', hnp_fit,
                            by cases dsR' with
                               | nil => simp at hdsR'_len; dsimp only [newCapNat] at hdsR'_len
                                        split at hdsR'_len <;> omega
                               | cons _ _ => simp at hdsR'_len ⊢; omega,
                            by simpa using hm4⟩
          · intro J2 hJ2; by_cases hcz : rm.delCap = 0
            · have hbv0 : BitVec.ofNat 64 rm.delCap = 0#64 := by rw [hcz]
              have hnc16 : newCapNat = 16 := by simp [newCapNat, hcz]
              sym => fsteps; tactic => exact ⟨by rw [hnc16]; rfl, rfl⟩
            · have hbv_ne : BitVec.ofNat 64 rm.delCap ≠ 0#64 := fun hz => by
                have := congrArg BitVec.toNat hz; rw [hcap_tn] at this; exact hcz this
              have hnc2 : BitVec.ofNat 64 rm.delCap <<< (1 : BitVec 64) =
                  BitVec.ofNat 64 newCapNat := by
                apply BitVec.eq_of_toNat_eq
                change (BitVec.ofNat 64 rm.delCap <<< (1 : Nat)).toNat = _
                rw [BitVec.toNat_shiftLeft, hcap_tn, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
                simp [newCapNat, hcz]
              sym => fsteps; tactic => exact ⟨hnc2, rfl⟩

/-! ## 6. Shared Heap-Map, Persistent-Zone & Payload-Region Helpers -/

theorem or5_congr {a1 a2 b1 b2 c1 c2 d1 d2 e1 e2 : Prop}
    (ha : a1 ↔ a2) (hb : b1 ↔ b2) (hc : c1 ↔ c2) (hd : d1 ↔ d2) (he : e1 ↔ e2) :
    (a1 ∨ b1 ∨ c1 ∨ d1 ∨ e1) ↔ (a2 ∨ b2 ∨ c2 ∨ d2 ∨ e2) :=
  or_congr ha (or_congr hb (or_congr hc (or_congr hd he)))

theorem or5_congr_ab {a1 b1 a2 b2 c d e1 e2 : Prop}
    (hab : (a1 ∨ b1) ↔ (a2 ∨ b2)) (he : e1 ↔ e2) :
    (a1 ∨ b1 ∨ c ∨ d ∨ e1) ↔ (a2 ∨ b2 ∨ c ∨ d ∨ e2) := by
  have h := or_congr hab (or_congr (Iff.rfl (a := c)) (or_congr (Iff.rfl (a := d)) he))
  simpa only [or_assoc] using h

theorem lkHeapMap_insert_self (H : LkHeapMap) (p : BitVec 64) (o : LkHeapObj) :
    (H.insert p o) p = some o := by simp [LkHeapMap.insert]

theorem lkHeapMap_insert_ne (H : LkHeapMap) {p q : BitVec 64} (h : q ≠ p)
    (o : LkHeapObj) : (H.insert p o) q = H q := by simp [LkHeapMap.insert, h]

theorem lkHeapMap_erase_self (H : LkHeapMap) (p : BitVec 64) :
    (H.erase p) p = none := by simp [LkHeapMap.erase]

theorem lkHeapMap_erase_ne (H : LkHeapMap) {p q : BitVec 64} (h : q ≠ p) :
    (H.erase p) q = H q := by simp [LkHeapMap.erase, h]

theorem lkHeapMap_insert_self_eq {H : LkHeapMap} {p : BitVec 64} {o : LkHeapObj}
    (hp : H p = some o) : H.insert p o = H := by
  funext q; by_cases hq : q = p <;> simp [LkHeapMap.insert, hq, hp]

theorem ne_of_mem_erase_nodup {α : Type} [BEq α] [LawfulBEq α]
    {xs : List α} {p q : α} (hnd : xs.Nodup) (hm : q ∈ xs.erase p) : q ≠ p :=
  fun heq => List.Nodup.not_mem_erase hnd (heq ▸ hm)

theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b) :
    ∀ {xs : List α}, xs.Nodup → (xs.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
      rw [List.nodup_cons] at hnd
      refine List.nodup_cons.mpr ⟨fun hmem => ?_, nodup_map_inj hinj hnd.2⟩
      obtain ⟨y, hy, heq⟩ := List.mem_map.mp hmem
      exact hnd.1 (hinj y x heq ▸ hy)

theorem nodup_lt_len : ∀ (n : Nat) (xs : List Nat),
    xs.Nodup → (∀ x ∈ xs, x < n) → xs.length ≤ n
  | 0, [], _, _ => Nat.le_refl 0
  | 0, x :: _, _, h => absurd (h x List.mem_cons_self) (by omega)
  | n + 1, xs, hnd, hlt => by
      by_cases hn : n ∈ xs
      · have ih := nodup_lt_len n (xs.erase n) (List.Nodup.erase n hnd) (fun x hx => by
          have h1 := hlt x (List.mem_of_mem_erase hx)
          have h2 := ne_of_mem_erase_nodup hnd hx; omega)
        rw [List.length_erase_of_mem hn] at ih
        have := List.length_pos_of_mem hn; omega
      · have ih := nodup_lt_len n xs hnd (fun x hx => by
          have h1 := hlt x hx; have h2 : x ≠ n := fun heq => hn (heq ▸ hx); omega)
        omega

theorem lkHeapObjsMem_congr {H1 H2 : LkHeapMap} :
    ∀ (ps : List (BitVec 64)), (∀ q ∈ ps, H1 q = H2 q) →
      lkHeapObjsMem H1 ps = lkHeapObjsMem H2 ps
  | [], _ => rfl
  | q :: qs, h => by
      simp only [lkHeapObjsMem, h q List.mem_cons_self,
        lkHeapObjsMem_congr qs (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem lkHeapObjsMem_split_mem (H : LkHeapMap) {p : BitVec 64} {o : LkHeapObj} :
    ∀ {ps : List (BitVec 64)}, ps.Nodup → p ∈ ps → H p = some o →
      lkHeapObjsMem H ps = (o.atPtr p ⋆ lkHeapObjsMem H (ps.erase p))
  | [], _, hmem, _ => nomatch hmem
  | q :: qs, hnd, hmem, hH => by
      rw [List.nodup_cons] at hnd; by_cases hqp : q = p
      · subst hqp; simp only [lkHeapObjsMem, hH, List.erase_cons_head]
      · have hpqs := (List.mem_cons.mp hmem).resolve_left (Ne.symm hqp)
        rw [show (q :: qs).erase p = q :: qs.erase p by simp [beq_false_of_ne hqp]]
        simp only [lkHeapObjsMem, lkHeapObjsMem_split_mem H hnd.2 hpqs hH]
        funext m; exact propext ⟨fun h => sep_cast h (by ac_rfl), fun h => sep_cast h (by ac_rfl)⟩

theorem lkHeapObjsMem_append_singleton (H : LkHeapMap) (ps : List (BitVec 64))
    (p : BitVec 64) {o : LkHeapObj} (hp : H p = some o) :
    lkHeapObjsMem H (ps ++ [p]) = (lkHeapObjsMem H ps ⋆ o.atPtr p) := by
  induction ps with
  | nil => simp only [List.nil_append, lkHeapObjsMem, hp]; funext m; rw [sep_emp, emp_sep]
  | cons q qs ih =>
      simp only [List.cons_append, lkHeapObjsMem, ih]
      funext m; exact propext ⟨fun h => sep_cast h (by ac_rfl), fun h => sep_cast h (by ac_rfl)⟩

theorem lkPersistObjsMem_split_mem (P : LkPersistMap) {p : BitVec 64} {o : LkPersistObj} :
    ∀ {ps : List (BitVec 64)}, ps.Nodup → p ∈ ps → P p = some o →
      lkPersistObjsMem P ps = (o.atPtr p ⋆ lkPersistObjsMem P (ps.erase p))
  | [], _, hmem, _ => nomatch hmem
  | q :: qs, hnd, hmem, hP => by
      rw [List.nodup_cons] at hnd; by_cases hqp : q = p
      · subst hqp; simp only [lkPersistObjsMem, hP, List.erase_cons_head]
      · have hpqs := (List.mem_cons.mp hmem).resolve_left (Ne.symm hqp)
        rw [show (q :: qs).erase p = q :: qs.erase p by simp [beq_false_of_ne hqp]]
        simp only [lkPersistObjsMem, lkPersistObjsMem_split_mem P hnd.2 hpqs hP]
        funext m; exact propext ⟨fun h => sep_cast h (by ac_rfl), fun h => sep_cast h (by ac_rfl)⟩

theorem lkPersistMem_open {H_persist : LkPersistMap} {p : BitVec 64} {po : LkPersistObj}
    {F : Mem 64 → Prop} {m : Mem 64} (hPp : H_persist p = some po)
    (hm : (LkPersistMem H_persist ⋆ F) m) :
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧ po.hdr.rc = 0#32 ∧
    ∃ G : Mem 64 → Prop, (LeanObjHdr.bytesRep.atPtr p po.hdr ⋆ G) m ∧
      ∀ m', (LeanObjHdr.bytesRep.atPtr p po.hdr ⋆ G) m' → (LkPersistMem H_persist ⋆ F) m' := by
  obtain ⟨mP, mR, hu, hd, ⟨pAddrs, hpnd, hpdom, hpwf, hmP⟩, hR⟩ := sep_iff.mp hm
  have hp_mem := (hpdom p).mp ⟨po, hPp⟩; have ⟨h1, h2, h3⟩ := hpwf p po hPp
  rw [lkPersistObjsMem_split_mem H_persist hpnd hp_mem hPp] at hmP; unfold LkPersistObj.atPtr at hmP
  let mpzM : Mem 64 → Prop :=
    match po.mpzLimbs with | none => emp | some (mpD, limbs) => array64 mpD limbs
  change ((LeanObjHdr.bytesRep.atPtr p po.hdr ⋆ bytes (p + 8#64) po.payBytes ⋆ mpzM) ⋆
    lkPersistObjsMem H_persist (pAddrs.erase p)) mP at hmP
  refine ⟨h1, h2, h3,
    bytes (p + 8#64) po.payBytes ⋆ mpzM ⋆ lkPersistObjsMem H_persist (pAddrs.erase p) ⋆ F,
    sep_cast (sep_iff.mpr ⟨mP, mR, hu, hd, hmP, hR⟩) (by ac_rfl), fun m' hm' => ?_⟩
  obtain ⟨mP', mR', hu', hd', hmP', hR'⟩ :=
    sep_iff.mp (show (lkPersistObjsMem H_persist pAddrs ⋆ F) m' by
    rw [lkPersistObjsMem_split_mem H_persist hpnd hp_mem hPp]; unfold LkPersistObj.atPtr
    change (((LeanObjHdr.bytesRep.atPtr p po.hdr ⋆ bytes (p + 8#64) po.payBytes ⋆ mpzM) ⋆
      lkPersistObjsMem H_persist (pAddrs.erase p)) ⋆ F) m'
    exact sep_cast hm' (by ac_rfl))
  exact sep_iff.mpr ⟨mP', mR', hu', hd', ⟨pAddrs, hpnd, hpdom, hpwf, hmP'⟩, hR'⟩

theorem lkRtMetaMem_load_delCap {rt : BitVec 64} {rm : LkRtMeta} {F : Mem 64 → Prop}
    {m : Mem 64} (hm : (lkRtMetaMem rt rm ⋆ F) m) :
    loadVal m i64 (rt + 1568#64) = some (BitVec.ofNat 64 rm.delCap) := by
  unfold lkRtMetaMem at hm
  exact loadVal_cell64 (sep_cast hm (by ac_rfl) :
    (cell64 (rt + 1568#64) (BitVec.ofNat 64 rm.delCap) ⋆ (cell64 (rt + 1552#64) rm.delStack ⋆
     cell64 (rt + 1560#64) (BitVec.ofNat 64 rm.delLen) ⋆
     cell64 (rt + 1576#64) (BitVec.ofNat 64 rm.liveObjs) ⋆
     cell64 (rt + 1584#64) (BitVec.ofNat 64 rm.liveMpzLimbs) ⋆
     cell64 (rt + 1592#64) (BitVec.ofNat 64 rm.oomDrops) ⋆ F)) m)

theorem allocHeapInv_live_ge16 {h base : BitVec 64} {cap : Nat} {live : AllocMap}
    {m : Mem 64} {p : BitVec 64} {c : Nat}
    (hm : AllocHeapInv h base cap live m) (hl : live p = some c) : 16 ≤ c := by
  rcases hm with ⟨st, hwf, rfl, _⟩; unfold HeapState.liveAt at hl
  split at hl
  · dsimp only at hl; split at hl
    · rename_i pm hpm; have hbwf := hwf.1.2.1.1 _ (List.getElem?_eq_some_iff.mp hpm).1
      rw [show st.pages.getD ((p.toNat - st.dataBase.toNat) >>> pageShift) default = pm by
        rw [List.getD_eq_getElem?_getD, hpm]; rfl] at hbwf
      split at hl
      · rename_i hlg; simp only [Option.some.injEq] at hl
        have := (hbwf.2.2.1 hlg.1).1; unfold pageSize at hl; omega
      · split at hl
        · rename_i hsl; split at hl
          · simp only [Option.some.injEq] at hl; rw [← hl]
            exact (by decide : ∀ k : Fin 23, 16 ≤ slabStride k.val) ⟨_, (hbwf.2.2.2 hsl).1⟩
          · nomatch hl
        · nomatch hl
    · nomatch hl
  · nomatch hl

theorem regionsMem_multiLive_ge16 :
    ∀ {regs : List RegionEntry} {m : Mem 64} {p : BitVec 64} {c : Nat},
      regionsMem regs m → multiLive regs p = some c → 16 ≤ c
  | [], _, _, _, _, hl => by simp [multiLive, AllocMap.empty] at hl
  | r :: rs, _, p, c, hm, hl => by
      rcases sep_iff.mp hm with ⟨_, _, _, _, hm1, hm2⟩; simp only [multiLive] at hl
      cases hr : r.live p with
      | some c' =>
          rw [hr] at hl; simp only [Option.some.injEq] at hl; subst hl
          exact allocHeapInv_live_ge16 hm1 hr
      | none => rw [hr] at hl; exact regionsMem_multiLive_ge16 hm2 hl

theorem multiHeapInv_live_ge16 {rt : BitVec 64} {regs : List RegionEntry}
    {live : AllocMap} {m : Mem 64} {p : BitVec 64} {c : Nat}
    (hm : MultiHeapInv rt regs live m) (hl : live p = some c) : 16 ≤ c := by
  rcases hm with ⟨st, _, rfl, rfl, hmem⟩; unfold mheapMem at hmem
  rcases sep_iff.mp (sep_cast hmem (by ac_rfl) : (regionsMem st.regs ⋆
      (cell64 rt (BitVec.ofNat 64 st.regs.length) ⋆ cell64 (rt + 8#64) (BitVec.ofNat 64 st.active) ⋆
       array64 (rt + 16#64) st.heaps ⋆ array64 (rt + 528#64) st.bases ⋆
       array64 (rt + 1040#64) st.ends)) m) with ⟨_, _, _, _, hm1, _⟩
  exact regionsMem_multiLive_ge16 hm1 hl

theorem sep_disjoint_mem_ne {P Q : Mem 64 → Prop} {a b : BitVec 64} {m : Mem 64}
    (h : (P ⋆ Q) m) (ha : ∀ m1, P m1 → a ∈ m1) (hb : ∀ m2, Q m2 → b ∈ m2) : a ≠ b := by
  rintro rfl; obtain ⟨m1, m2, _, hd, h1, h2⟩ := sep_iff.mp h
  have hmem : a ∈ m1.inter m2 := by rw [inter_eq, mem_inter_iff]; exact ⟨ha m1 h1, hb m2 h2⟩
  rw [hd] at hmem; exact absurd hmem (by simp)

theorem sep_mem_of_left {P Q : Mem 64 → Prop} {a : BitVec 64} {m : Mem 64}
    (h : (P ⋆ Q) m) (ha : ∀ m1, P m1 → a ∈ m1) : a ∈ m := by
  obtain ⟨m1, _, rfl, _, h1, _⟩ := sep_iff.mp h
  rw [union_eq, mem_union_iff]; exact Or.inl (ha m1 h1)

theorem bytes_mem_base {a : BitVec 64} {bs : List UInt8} {m : Mem 64}
    (hpos : 0 < bs.length) (hm : bytes a bs m) : a ∈ m := by
  rw [hm.symm, mem_At_iff]; exact ⟨0, hpos, by simp⟩

theorem cell64_mem_base {a v : BitVec 64} {m : Mem 64} (hm : cell64 a v m) : a ∈ m :=
  bytes_mem_base (by simp [Int.toBytes_length]) hm

theorem region_mem_base {a : BitVec 64} {n : Nat} {m : Mem 64}
    (hpos : 0 < n) (hm : region a n m) : a ∈ m := by
  obtain ⟨bs, hlen, rfl⟩ := hm; exact bytes_mem_base (by omega) rfl

theorem array64_mem_base {a : BitVec 64} {xs : List (BitVec 64)} {m : Mem 64}
    (hpos : 0 < xs.length) (hm : array64 a xs m) : a ∈ m := by
  cases xs with
  | nil => simp at hpos
  | cons _ _ => exact sep_mem_of_left hm (fun _ => cell64_mem_base)

theorem lkHeapObj_mem_mpzBuf {p mpD : BitVec 64} {o : LkHeapObj} {lcap : Nat} {m : Mem 64}
    (hb : o.pay.mpzBuf? = some (mpD, lcap)) (hpos : 0 < lcap) (hm : o.atPtr p m) : mpD ∈ m := by
  cases hp : o.pay with
  | mpz mpAlloc mpSize mpD' limbs limbCap =>
      simp only [hp, LkObjPayload.mpzBuf?] at hb; split at hb; · nomatch hb
      · rename_i hne; simp only [Option.some.injEq, Prod.mk.injEq] at hb
        rcases hb with ⟨h1, h2⟩; subst h1; subst h2
        unfold LkHeapObj.atPtr LkObjPayload.atPtr at hm
        rw [hp] at hm; dsimp only at hm; rw [ite_eq_right hne] at hm
        exact sep_mem_of_left (sep_cast hm (by ac_rfl) : ((array64 mpD' limbs ⋆
            region (mpD' + BitVec.ofNat 64 (limbs.length * 8)) (limbCap - limbs.length * 8)) ⋆
            (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ cell (t := i32) (p + 8#64) mpAlloc ⋆
             cell (t := i32) (p + 12#64) mpSize ⋆ cell64 (p + 16#64) mpD' ⋆
             region (p + 24#64) (o.cap - 24))) m) fun _ h2 => by
          by_cases hl : 0 < limbs.length
          · exact sep_mem_of_left h2 (fun _ => array64_mem_base hl)
          · have hl0 : limbs.length = 0 := by omega
            exact sep_mem_of_left (sep_cast h2 (sep_comm _ _)) fun _ hr => by
              rw [show mpD' + BitVec.ofNat 64 (limbs.length * 8) = mpD' by simp [hl0], hl0] at hr
              exact region_mem_base (by omega) hr
  | _ => simp [hp, LkObjPayload.mpzBuf?] at hb

theorem lkHeapObjsMem_mem_of_mem {H : LkHeapMap} {ps : List (BitVec 64)}
    {p : BitVec 64} {o : LkHeapObj} {m : Mem 64}
    (hnd : ps.Nodup) (hmem : p ∈ ps) (hH : H p = some o) (hm : lkHeapObjsMem H ps m) : p ∈ m := by
  rw [lkHeapObjsMem_split_mem H hnd hmem hH] at hm
  exact sep_mem_of_left hm (fun _ h => sep_mem_of_left h (fun _ => cell64_mem_base))

theorem lkHeapObjsMem_mem_mpzBuf_of_mem {H : LkHeapMap} {ps : List (BitVec 64)}
    {p mpD : BitVec 64} {o : LkHeapObj} {lcap : Nat} {m : Mem 64}
    (hnd : ps.Nodup) (hmem : p ∈ ps) (hH : H p = some o)
    (hb : o.pay.mpzBuf? = some (mpD, lcap)) (hpos : 0 < lcap)
    (hm : lkHeapObjsMem H ps m) : mpD ∈ m := by
  rw [lkHeapObjsMem_split_mem H hnd hmem hH] at hm
  exact sep_mem_of_left hm (fun _ => lkHeapObj_mem_mpzBuf hb hpos)

theorem lkDelStackMem_mem_base {rm : LkRtMeta} {Q dsRest : List (BitVec 64)}
    {dsCapBytes : Nat} {m : Mem 64} (hcap : 0 < rm.delCap)
    (hlen : Q.length + dsRest.length = rm.delCap)
    (hm : lkDelStackMem rm Q dsRest dsCapBytes m) : rm.delStack ∈ m := by
  unfold lkDelStackMem at hm; rw [ite_eq_right (by omega : rm.delCap ≠ 0)] at hm
  exact sep_mem_of_left hm (fun _ => array64_mem_base (by simp; omega))

theorem mpz_body_to_region {p mpD : BitVec 64} {mpAlloc mpSize : BitVec 32} {cap : Nat}
    {m : Mem 64} (hge : 24 ≤ cap) (hfit : cap ≤ 2 ^ 64)
    (hm : (cell (t := i32) (p + 8#64) mpAlloc ⋆ cell (t := i32) (p + 12#64) mpSize ⋆
           cell64 (p + 16#64) mpD ⋆ region (p + 24#64) (cap - 24)) m) :
    region (p + 8#64) (cap - 8) m := by
  have h1 : (region (p + 8#64) 4 ⋆ region (p + 12#64) 4 ⋆ region (p + 16#64) 8 ⋆
      region (p + 24#64) (cap - 24)) m :=
    sep_mono2 (sep_mono2 (sep_mono2 (fun _ => cell_to_region_bits (t := i32))
      (fun _ => cell_to_region_bits (t := i32))) (fun _ => cell64_to_region8)) (fun _ h => h) m hm
  rw [region_merge_off (n := 8) (addr_off_add p 8 4) rfl (by decide),
    region_merge_off (n := 16) (addr_off_add p 8 8) rfl (by decide),
    region_merge_off (n := cap - 8) (addr_off_add p 8 16) (by omega) (by omega)] at h1; exact h1

theorem lkObjPayload_to_region {p : BitVec 64} {hdr : LeanObjHdr} {cap : Nat}
    {pay : LkObjPayload} {m : Mem 64} (hwf : pay.Wf hdr cap) (hnoMpz : pay.mpzBuf? = none)
    (hm : pay.atPtr p cap m) : region (p + 8#64) (cap - 8) m := by
  cases pay with
  | ctor objs scalars =>
      rcases hwf with ⟨_, _, _, hle, hfit⟩; unfold LkObjPayload.atPtr at hm; dsimp only at hm
      have h1 := sep_mono2 (sep_mono2 (fun _ => array64_to_region (by omega))
        (fun _ => bytes_to_region)) (fun _ h => h) m hm
      rw [region_merge_off (n := 8 * objs.length + scalars.length)
            (by rw [addr_off_add]; congr 2; omega) rfl (by omega),
          region_merge_off (n := cap - 8) (by rw [addr_off_add]; congr 2; omega)
            (by omega) (by omega)] at h1; exact h1
  | closure _ _ _ _ objs =>
      rcases hwf with ⟨_, _, _, hle, hfit⟩; unfold LkObjPayload.atPtr at hm; dsimp only at hm
      have h1 := sep_mono2 (sep_mono2 (sep_mono2 (sep_mono2 (sep_mono2
        (fun _ => cell64_to_region8) (fun _ => cell_to_region_bits (t := i16)))
        (fun _ => cell_to_region_bits (t := i16))) (fun _ => cell_to_region_bits (t := i32)))
        (fun _ => array64_to_region (by omega))) (fun _ h => h) m hm
      rw [region_merge_off (n := 10) (addr_off_add p 8 8) rfl (by decide),
          region_merge_off (n := 12) (addr_off_add p 8 10) rfl (by decide),
          region_merge_off (n := 16) (addr_off_add p 8 12) rfl (by decide),
          region_merge_off (n := 16 + 8 * objs.length) (addr_off_add p 8 16) rfl (by omega),
          region_merge_off (n := cap - 8) (by rw [addr_off_add]; congr 2; omega)
            (by omega) (by omega)] at h1; exact h1
  | array _ elems =>
      rcases hwf with ⟨_, _, hle, hfit⟩; unfold LkObjPayload.atPtr at hm; dsimp only at hm
      have h1 := sep_mono2 (sep_mono2 (sep_mono2 (fun _ => cell64_to_region8)
        (fun _ => cell64_to_region8)) (fun _ => array64_to_region (by omega))) (fun _ h => h) m hm
      rw [region_merge_off (n := 16) (addr_off_add p 8 8) rfl (by decide),
          region_merge_off (n := 16 + 8 * elems.length) (addr_off_add p 8 16) rfl (by omega),
          region_merge_off (n := cap - 8) (by rw [addr_off_add]; congr 2; omega)
            (by omega) (by omega)] at h1; exact h1
  | sarray _ _ data =>
      rcases hwf with ⟨_, _, _, _, hle, hfit⟩; unfold LkObjPayload.atPtr at hm; dsimp only at hm
      have h1 := sep_mono2 (sep_mono2 (sep_mono2 (fun _ => cell64_to_region8)
        (fun _ => cell64_to_region8)) (fun _ => bytes_to_region)) (fun _ h => h) m hm
      rw [region_merge_off (n := 16) (addr_off_add p 8 8) rfl (by decide),
          region_merge_off (n := 16 + data.length) (addr_off_add p 8 16) rfl (by omega),
          region_merge_off (n := cap - 8) (by rw [addr_off_add]; congr 2; omega)
            (by omega) (by omega)] at h1; exact h1
  | string _ _ _ data =>
      rcases hwf with ⟨_, _, _, _, hle, hfit⟩; unfold LkObjPayload.atPtr at hm; dsimp only at hm
      have h1 := sep_mono2 (sep_mono2 (sep_mono2 (sep_mono2 (fun _ => cell64_to_region8)
        (fun _ => cell64_to_region8)) (fun _ => cell64_to_region8))
        (fun _ => bytes_to_region)) (fun _ h => h) m hm
      rw [region_merge_off (n := 16) (addr_off_add p 8 8) rfl (by decide),
          region_merge_off (n := 24) (addr_off_add p 8 16) rfl (by decide),
          region_merge_off (n := 24 + data.length) (addr_off_add p 8 24) rfl (by omega),
          region_merge_off (n := cap - 8) (by rw [addr_off_add]; congr 2; omega)
            (by omega) (by omega)] at h1; exact h1
  | mpz _ _ mpD _ _ =>
      rcases hwf with ⟨_, hge, hfit, _, _⟩; simp only [LkObjPayload.mpzBuf?] at hnoMpz
      split at hnoMpz
      · rename_i h0; unfold LkObjPayload.atPtr at hm; dsimp only at hm
        rw [ite_eq_left h0, sep_emp] at hm; exact mpz_body_to_region hge hfit hm
      · nomatch hnoMpz
  | thunk _ _ | task _ _ | external _ _ =>
      rcases hwf with ⟨_, hge, hfit⟩; unfold LkObjPayload.atPtr at hm
      have h1 := sep_mono2 (sep_mono2 (fun _ => cell64_to_region8)
        (fun _ => cell64_to_region8)) (fun _ h => h) m hm
      rw [region_merge_off (n := 16) (addr_off_add p 8 8) rfl (by decide),
          region_merge_off (n := cap - 8) (addr_off_add p 8 16) (by omega) (by omega)] at h1
      exact h1
  | ref _ | promise _ =>
      rcases hwf with ⟨_, hge, hfit⟩; unfold LkObjPayload.atPtr at hm
      have h1 := sep_mono2 (fun _ => cell64_to_region8) (fun _ h => h) m hm
      rw [region_merge_off (n := cap - 8) (addr_off_add p 8 8) (by omega) (by omega)] at h1
      exact h1

end

end LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
