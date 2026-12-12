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
    unfold lkDecRc1; simp [show 1 < hdr.rc.toNat ∧ hdr.rc.toNat < 2 ^ 31 by omega]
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

private theorem lkMkPersistHdr_toWord_eq (sz tag other : BitVec 32) :
    (((sz.setWidth 64 &&& 0xFFFF#64) <<< (32 : Nat)) |||
      ((other &&& 255#32).setWidth 64 <<< (48 : Nat)) |||
      ((tag &&& 255#32).setWidth 64 <<< (56 : Nat))) =
      (lkMkPersistHdr sz.toNat tag.toNat other.toNat).toWord := by
  have hcs : sz.setWidth 64 &&& 0xFFFF#64 = (BitVec.ofNat 16 sz.toNat).setWidth 64 := by
    apply BitVec.eq_of_toNat_eq; have := sz.isLt
    rw [BitVec.toNat_and, bv32_setWidth64_toNat,
      show (0xFFFF#64 : BitVec 64).toNat = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : sz.toNat % 2 ^ 16 < 2 ^ 64)]
  have h8 : ∀ x : BitVec 32,
      (x &&& 255#32).setWidth 64 = (BitVec.ofNat 8 x.toNat).setWidth 64 := fun x => by
    apply BitVec.eq_of_toNat_eq; have := x.isLt
    rw [bv32_setWidth64_toNat, BitVec.toNat_and,
      show (255#32 : BitVec 32).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : x.toNat % 2 ^ 8 < 2 ^ 64)]
  unfold LeanObjHdr.toWord lkMkPersistHdr; dsimp only
  rw [hcs, h8 other, h8 tag, show (0#32 : BitVec 32).setWidth 64 = 0#64 from rfl, BitVec.zero_or]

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
  sym =>
    fsteps
    tactic =>
      rename_i hm1; change (cell64 o (lkMkPersistHdr sz.toNat tag.toNat other.toNat).toWord ⋆ R) _
      rw [← lkMkPersistHdr_toWord_eq sz tag other]; exact hm1

/-! ## 4. Exact Upstream RC Operations WP Proofs (`lk_inc_n`, `lk_inc`, `lk_dec_ref_inline`) -/

/-- WP soundness proof for `lk_inc_n` against `lkIncNSpec`. -/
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
      by_cases hge : 2 ^ 31 ≤ hdr.rc.toNat
      · have hge' : (2147483648#64 : BitVec 64).toNat ≤
            (hdr.toWord &&& 0xFFFFFFFF#64).toNat := by rw [hrc_tn]; exact hge
        sym => fsteps; tactic => rw [lkIncRcN_stuck_frozen hdr n.toNat hge]; exact hm
      · have hlt' : ¬ ((2147483648#64 : BitVec 64).toNat ≤
            (hdr.toWord &&& 0xFFFFFFFF#64).toNat) := by rw [hrc_tn]; exact hge
        have hsub : (0x7FFFFFFF#64 - (hdr.toWord &&& 0xFFFFFFFF#64)).toNat =
            2 ^ 31 - 1 - hdr.rc.toNat := by
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hrc_tn]; change _ ≤ 0x7FFFFFFF; omega),
            hrc_tn]; change 0x7FFFFFFF - _ = _; omega
        have hnot1 : ¬ (n.toNat = 0 ∨ hdr.rc = 0#32 ∨ 2 ^ 31 ≤ hdr.rc.toNat) := by
          rintro (h0 | hz | h31); exact absurd h0 (by omega); exact hrc0 hz; omega
        let rcNew : BitVec 32 :=
          if hdr.rc.toNat + n.toNat < 2 ^ 31 then BitVec.ofNat 32 (hdr.rc.toNat + n.toNat)
          else lkRcStuckSt
        have hstep : lkIncRcN hdr n.toNat = { hdr with rc := rcNew } := by
          unfold lkIncRcN rcNew
          by_cases hfit : hdr.rc.toNat + n.toNat < 2 ^ 31 <;> simp [hnot1, hfit]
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
                exact FC.Head.head_wp_sub rfl rfl (FC.Head.head_wp_cmp_ule rfl rfl
                  ⟨fun _ => FC.Head.head_wp_add rfl rfl (hJ _ m ⟨hadd, rfl⟩),
                   fun hf => absurd (hule.symm.trans hf) (by decide)⟩)
              · have hule : n.ule (0x7FFFFFFF#64 - (hdr.toWord &&& 0xFFFFFFFF#64)) = false := by
                  unfold BitVec.ule; rw [hsub]; simp; omega
                have hst : (0x80010000#64 : BitVec 64) = rcNew.setWidth 64 := by
                  simp [rcNew, hfit]; rfl
                exact FC.Head.head_wp_sub rfl rfl (FC.Head.head_wp_cmp_ule rfl rfl
                  ⟨fun ht => absurd (ht.symm.trans hule) (by decide), fun _ => hJ _ m ⟨hst, rfl⟩⟩)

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

/-- WP soundness proof for `lk_dec_ref_inline` against `lkDecRefInlineSpec` (`lkDecRc1`). -/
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
    rcases hspec with ⟨hdr, R, hm, hQ⟩; change (cell64 o hdr.toWord ⋆ R) m at hm
    have hlow := leanObjHdr_toWord_low32 hdr; have htn := bv32_setWidth64_toNat hdr.rc
    have hrc_tn : (hdr.toWord &&& 0xFFFFFFFF#64).toNat = hdr.rc.toNat := by rw [hlow, htn]
    by_cases hle1 : hdr.rc.toNat ≤ 1
    · have hle1' : (hdr.toWord &&& 0xFFFFFFFF#64).toNat ≤ (1#64 : BitVec 64).toNat := by
        rw [hrc_tn]; exact hle1
      have hnoop : lkDecRc1 hdr = hdr := by
        unfold lkDecRc1; simp [show ¬ (1 < hdr.rc.toNat) by omega]
      sym => fsteps; tactic => rw [hnoop]; exact hm
    · have hgt1' : ¬ ((hdr.toWord &&& 0xFFFFFFFF#64).toNat ≤ (1#64 : BitVec 64).toNat) := by
        rw [hrc_tn]; exact hle1
      by_cases hge : 2 ^ 31 ≤ hdr.rc.toNat
      · have hge' : (2147483648#64 : BitVec 64).toNat ≤
            (hdr.toWord &&& 0xFFFFFFFF#64).toNat := by rw [hrc_tn]; exact hge
        sym => fsteps; tactic => rw [lkDecRc1_stuck_frozen hdr hge]; exact hm
      · have hlt' : ¬ ((2147483648#64 : BitVec 64).toNat ≤
            (hdr.toWord &&& 0xFFFFFFFF#64).toNat) := by rw [hrc_tn]; exact hge
        have ⟨hstep, _, hsub⟩ := lkDecRc1_shared_eq hdr (by omega) (by omega)
        sym =>
          fsteps
          tactic =>
            rename_i hm1; change (cell64 o (lkDecRc1 hdr).toWord ⋆ R) _
            rw [hstep, ← leanObjHdr_withRc_toWord, ← hsub]; framecalc using hm1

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
                region p cap ⋆ lkRtMetaMem rt rm ⋆ R) m2) ?_ ?_
              · intro _J _ m2 hm2
                refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
                  (fun v m3 => v = BitVec.ofNat 64 alNat ∧ m3 = m2) ?_ ?_
                · intro _J2 v m3 ⟨hv, rfl⟩; subst hv; dsimp only [Blocks.get]
                  have hcap_ge : 8 + numObjs.toNat * 8 ≤ cap := by
                    dsimp only [alNat, lkCtorAlignedSize, lkCtorRawSize, lkAlign8] at hal_le'; omega
                  obtain ⟨w0, xs0, hxs0_len, hm2_arr⟩ := region_to_hdr_array64 hcap_ge (by omega)
                    (sep_cast hm2 (by ac_rfl) : (region p cap ⋆
                      (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                        lkRtMetaMem rt rm ⋆ R)) m3)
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
                           region (p + BitVec.ofNat 64 (8 + numObjs.toNat * 8))
                             (cap - (8 + numObjs.toNat * 8)) ⋆ lkRtMetaMem rt rm ⋆ R)) m4 := by
                        change (array64 (p + 8#64) xs0 ⋆ (MultiHeapInv rt regs' _ ⋆
                          cell64 p (lkMkCtorHdr tag.toNat numObjs.toNat scalarSz.toNat).toWord ⋆
                          region _ _ ⋆ lkRtMetaMem rt rm ⋆ R)) m4
                        rw [← hhdr_eq]; framecalc using hm4
                      generalize hF_eq : (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                          LeanObjHdr.bytesRep.atPtr p
                            (lkMkCtorHdr tag.toNat numObjs.toNat scalarSz.toNat) ⋆
                          region (p + BitVec.ofNat 64 (8 + numObjs.toNat * 8))
                            (cap - (8 + numObjs.toNat * 8)) ⋆ lkRtMetaMem rt rm ⋆ R) = F at hm4_hdr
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
                  have hsplit3 : region p cap = (region p (alNat - 8) ⋆
                      region (p + BitVec.ofNat 64 (alNat - 8)) 8 ⋆
                      region (p + BitVec.ofNat 64 alNat) (cap - alNat)) := by
                    rw [region_split_at (a := alNat) hal_le' (by omega),
                      region_split_at (p := p) (a := alNat - 8) (by omega) (by omega),
                      show alNat - (alNat - 8) = 8 by omega]
                  have htail_addr : p + BitVec.ofNat 64 alNat - 8#64 =
                      p + BitVec.ofNat 64 (alNat - 8) := by
                    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, ← BitVec.sub_eq_add_neg]; congr 1
                    apply BitVec.eq_of_toNat_eq
                    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hal_tn]; change 8 ≤ _; omega),
                      hal_tn, show (8#64 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt (by omega)]
                  have hm1_sp := hm1; rw [hsplit3, ← htail_addr] at hm1_sp
                  obtain ⟨wt, hm1_cell⟩ := sep_ex_l.mp (sep_mono
                    (fun _ hx => region_to_cell_bits (b := 8) hx)
                    (sep_cast hm1_sp (by ac_rfl) : (region (p + BitVec.ofNat 64 alNat - 8#64) 8 ⋆
                      (region p (alNat - 8) ⋆ region (p + BitVec.ofNat 64 alNat) (cap - alNat) ⋆
                       MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                       lkRtMetaMem rt rm ⋆ R)) m1))
                  refine FC.Head.head_wp_cmp_ugt rfl rfl
                    ⟨fun _ => FC.Head.head_wp_add rfl rfl (FC.Head.head_wp_sub rfl rfl ?_),
                     fun hf => absurd (hugt.symm.trans hf) (by decide)⟩
                  have hst := store_cell64 (v0 := wt) 0#64 hm1_cell
                  refine ⟨(congrArg (fun a => storeOk m1 i64 (p + a - 8#64))
                    hal_eq.symm).mp hst.1, ?_⟩
                  have hm2 : (cell64 (p + BitVec.ofNat 64 alNat - 8#64) 0#64 ⋆
                      (region p (alNat - 8) ⋆ region (p + BitVec.ofNat 64 alNat) (cap - alNat) ⋆
                       MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                       lkRtMetaMem rt rm ⋆ R)) (storeMem m1 i64 (p + alBv - 8#64) 0#64) := by
                    rw [hal_eq]; exact hst.2
                  have hm2_r8 := sep_mono (P' := region (p + BitVec.ofNat 64 alNat - 8#64) 8)
                    (fun _ => cell64_to_region8) hm2
                  rw [htail_addr] at hm2_r8; apply hJ () _; rw [hsplit3]; sep_ac hm2_r8
                · have hugt : rawBv.ult alBv = false := by
                    unfold BitVec.ult; rw [hraw_toNat, hal_toNat]; simp [hgt]
                  exact FC.Head.head_wp_cmp_ugt rfl rfl
                    ⟨fun ht => absurd (ht.symm.trans hugt) (by decide),
                     fun _ => hJ () m1 (sep_cast hm1 (by ac_rfl))⟩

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


end

end LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
