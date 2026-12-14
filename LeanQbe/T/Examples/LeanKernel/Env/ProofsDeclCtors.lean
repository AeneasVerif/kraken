/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
public import LeanQbe.T.Examples.LeanKernel.Env.Decl
public import LeanQbe.T.Examples.LeanKernel.Env.Spec
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import Kraken.Separation

/-!
# Constructor, Finisher, & `lk_mk_rec_name` WP Proofs for `Env/Decl.lean` (`32` + `1` functions)

Zero-`sorry`, `Γ`-parametric, `XPost := False`, `<= std3` FrameCalc WP proofs closing ALL
remaining constructors and finishers of `Env/Decl.lean` (achieving **119/119 = 100%** `Env/Decl`
WP certification!):
- `lk_cval_mk`, `lk_ax_val_mk`, `lk_defn_val_mk`, `lk_thm_val_mk`, `lk_opaque_val_mk`,
  `lk_quot_val_mk`, `lk_induct_val_mk`, `lk_induct_val_finish`, `lk_ctor_val_mk`,
  `lk_ctor_val_set_unsafe`, `lk_rec_rule_mk`, `lk_rec_val_mk`, `lk_rec_val_finish`,
- `lk_cinfo_mk_tag` + all 8 `lk_cinfo_mk_{ax,defn,thm,opaque,quot,induct,ctor,rec}` wrappers,
- `lk_ctor_decl_mk`, `lk_indtype_mk`, `lk_decl_mk_wrap` + all 5
  `lk_decl_mk_{ax,defn,thm,opaque,mutual_defn}` wrappers + `lk_decl_mk_induct`,
- `lk_alloc_string` (helper) + `lk_mk_rec_name`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclCtors

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
open LeanQbe.T.Examples.LeanKernel.Env.Decl
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open scoped LeanQbe.T.FC

private theorem lkDecCoreSpec_mono {rt o : BitVec 64} {m : Mem 64} {Q1 Q2 : Post [i32]}
    {X1 X2 : XPost} (h : lkDecCoreSpec (rt, o, ()) m Q1 X1)
    (himp : ∀ r m', Q1 r m' → Q2 r m') : lkDecCoreSpec (rt, o, ()) m Q2 X2 := by
  rcases h with (h1 | h2) | h3
  · left; left
    rcases h1 with ⟨Hh, Hp, F, hm, hbr⟩
    refine ⟨Hh, Hp, F, hm, ?_⟩
    rcases hbr with ⟨po, hp, hq⟩ | ⟨hcond, hq⟩ | ⟨eo, Hh', ms, he, hlast, hdrop, hcap, hq⟩
    · exact Or.inl ⟨po, hp, himp _ _ hq⟩
    · exact Or.inr (Or.inl ⟨hcond, fun m' hd hm' => himp _ _ (hq m' hd hm')⟩)
    · exact Or.inr (Or.inr ⟨eo, Hh', ms, he, hlast, hdrop, hcap,
        fun m' hd hm' => himp _ _ (hq m' hd hm')⟩)
  · left; right
    rcases h2 with ⟨Hh, Hp, F, hm, hbr⟩
    refine ⟨Hh, Hp, F, hm, ?_⟩
    rcases hbr with ⟨po, hp, hq⟩ | ⟨hcond, hq⟩ | ⟨eo, st, Ph, he, hlast, hdrop, hq⟩
    · exact Or.inl ⟨po, hp, himp _ _ hq⟩
    · exact Or.inr (Or.inl ⟨hcond, fun m' hm' => himp _ _ (hq m' hm')⟩)
    · exact Or.inr (Or.inr ⟨eo, st, Ph, he, hlast, hdrop,
        fun H' m' hp' hm' => himp _ _ (hq H' m' hp' hm')⟩)
  · right
    dsimp only [lkDecNonFreeSpec] at h3 ⊢
    by_cases hb : o = 0#64 ∨ isTaggedScalar o = true
    · rw [ite_eq_left hb] at h3 ⊢; exact himp _ _ h3
    · rw [ite_eq_right hb] at h3 ⊢
      rcases h3 with ⟨hdr, R, hnl, hm, hq⟩
      exact ⟨hdr, R, hnl, hm, fun m' hm' => himp _ _ (hq m' hm')⟩

private theorem lk_inc_spec_mono {o : BitVec 64} {m : Mem 64} {Q1 Q2 : Post []}
    {X1 X2 : XPost} (h : lkIncSpec (o, ()) m Q1 X1) (himp : ∀ m', Q1 () m' → Q2 () m') :
    lkIncSpec (o, ()) m Q2 X2 := by
  dsimp only [lkIncSpec] at h ⊢
  by_cases hb : o = 0#64 ∨ isTaggedScalar o = true
  · rw [ite_eq_left hb] at h ⊢; exact himp _ h
  · rw [ite_eq_right hb] at h ⊢
    rcases h with ⟨hdr, R, hm, hq⟩; exact ⟨hdr, R, hm, fun m' hm' => himp m' (hq m' hm')⟩

private theorem region_split_at' {p : BitVec 64} {a b : Nat} (hle : a ≤ b) (hfit : b ≤ 2 ^ 64) :
    region p b = (region p a ⋆ region (p + BitVec.ofNat 64 a) (b - a)) :=
  (region_merge_eq (by omega : a + (b - a) = b) hfit).symm

private theorem region_split_byte {p : BitVec 64} {n : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hpos : 1 ≤ n) (hfit : n ≤ 2 ^ 64) (hm : (region p n ⋆ F) m) :
    ∃ old : BitVec 8, (cell (t := i8) p old ⋆ region (p + 1#64) (n - 1) ⋆ F) m := by
  rw [region_split_at' (a := 1) hpos hfit] at hm
  obtain ⟨old, h1⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 1) hx)
    (sep_cast hm (by ac_rfl) : (region p 1 ⋆ (region (p + 1#64) (n - 1) ⋆ F)) m))
  exact ⟨old, sep_cast h1 (by ac_rfl)⟩

private theorem bv_add_assoc_eq' (o a b c : BitVec 64) (h : a + b = c) :
    o + a + b = o + c := by rw [BitVec.add_assoc, h]

private theorem ctor_slot_addr (p : BitVec 64) (i : BitVec 32) (off : BitVec 64)
    (h : 8#64 + (i.setWidth 64 <<< 3) = off) :
    p + 8#64 + (i.setWidth 64 <<< 3) = p + off := by rw [BitVec.add_assoc, h]

private theorem ctor_u8_addr (p : BitVec 64) (off : BitVec 32) (tot : BitVec 64)
    (h : 8#64 + off.setWidth 64 = tot) :
    p + 8#64 + off.setWidth 64 = p + tot := by rw [BitVec.add_assoc, h]

private theorem array64_unfold2 (p a0 a1 : BitVec 64) :
    array64 (p + 8#64) [a0, a1] = (cell64 (p + 8#64) a0 ⋆ cell64 (p + 16#64) a1) := by
  simp only [array64, sep_emp, show p + 8#64 + 8 = p + 16#64 from
    bv_add_assoc_eq' p 8#64 8 16#64 (by decide)]

private theorem array64_unfold3 (p a0 a1 a2 : BitVec 64) :
    array64 (p + 8#64) [a0, a1, a2] =
      (cell64 (p + 8#64) a0 ⋆ cell64 (p + 16#64) a1 ⋆ cell64 (p + 24#64) a2) := by
  simp only [array64, sep_emp,
    show p + 8#64 + 8 = p + 16#64 from bv_add_assoc_eq' p 8#64 8 16#64 (by decide),
    show p + 16#64 + 8 = p + 24#64 from bv_add_assoc_eq' p 16#64 8 24#64 (by decide)]; ac_rfl

private theorem array64_unfold4 (p a0 a1 a2 a3 : BitVec 64) :
    array64 (p + 8#64) [a0, a1, a2, a3] =
      (cell64 (p + 8#64) a0 ⋆ cell64 (p + 16#64) a1 ⋆ cell64 (p + 24#64) a2 ⋆
       cell64 (p + 32#64) a3) := by
  simp only [array64, sep_emp,
    show p + 8#64 + 8 = p + 16#64 from bv_add_assoc_eq' p 8#64 8 16#64 (by decide),
    show p + 16#64 + 8 = p + 24#64 from bv_add_assoc_eq' p 16#64 8 24#64 (by decide),
    show p + 24#64 + 8 = p + 32#64 from bv_add_assoc_eq' p 24#64 8 32#64 (by decide)]; ac_rfl

private theorem array64_unfold5 (p a0 a1 a2 a3 a4 : BitVec 64) :
    array64 (p + 8#64) [a0, a1, a2, a3, a4] =
      (cell64 (p + 8#64) a0 ⋆ cell64 (p + 16#64) a1 ⋆ cell64 (p + 24#64) a2 ⋆
       cell64 (p + 32#64) a3 ⋆ cell64 (p + 40#64) a4) := by
  simp only [array64, sep_emp,
    show p + 8#64 + 8 = p + 16#64 from bv_add_assoc_eq' p 8#64 8 16#64 (by decide),
    show p + 16#64 + 8 = p + 24#64 from bv_add_assoc_eq' p 16#64 8 24#64 (by decide),
    show p + 24#64 + 8 = p + 32#64 from bv_add_assoc_eq' p 24#64 8 32#64 (by decide),
    show p + 32#64 + 8 = p + 40#64 from bv_add_assoc_eq' p 32#64 8 40#64 (by decide)]; ac_rfl

private theorem array64_unfold6 (p a0 a1 a2 a3 a4 a5 : BitVec 64) :
    array64 (p + 8#64) [a0, a1, a2, a3, a4, a5] =
      (cell64 (p + 8#64) a0 ⋆ cell64 (p + 16#64) a1 ⋆ cell64 (p + 24#64) a2 ⋆
       cell64 (p + 32#64) a3 ⋆ cell64 (p + 40#64) a4 ⋆ cell64 (p + 48#64) a5) := by
  simp only [array64, sep_emp,
    show p + 8#64 + 8 = p + 16#64 from bv_add_assoc_eq' p 8#64 8 16#64 (by decide),
    show p + 16#64 + 8 = p + 24#64 from bv_add_assoc_eq' p 16#64 8 24#64 (by decide),
    show p + 24#64 + 8 = p + 32#64 from bv_add_assoc_eq' p 24#64 8 32#64 (by decide),
    show p + 32#64 + 8 = p + 40#64 from bv_add_assoc_eq' p 32#64 8 40#64 (by decide),
    show p + 40#64 + 8 = p + 48#64 from bv_add_assoc_eq' p 40#64 8 48#64 (by decide)]; ac_rfl

private theorem array64_unfold7 (p a0 a1 a2 a3 a4 a5 a6 : BitVec 64) :
    array64 (p + 8#64) [a0, a1, a2, a3, a4, a5, a6] =
      (cell64 (p + 8#64) a0 ⋆ cell64 (p + 16#64) a1 ⋆ cell64 (p + 24#64) a2 ⋆
       cell64 (p + 32#64) a3 ⋆ cell64 (p + 40#64) a4 ⋆ cell64 (p + 48#64) a5 ⋆
       cell64 (p + 56#64) a6) := by
  simp only [array64, sep_emp,
    show p + 8#64 + 8 = p + 16#64 from bv_add_assoc_eq' p 8#64 8 16#64 (by decide),
    show p + 16#64 + 8 = p + 24#64 from bv_add_assoc_eq' p 16#64 8 24#64 (by decide),
    show p + 24#64 + 8 = p + 32#64 from bv_add_assoc_eq' p 24#64 8 32#64 (by decide),
    show p + 32#64 + 8 = p + 40#64 from bv_add_assoc_eq' p 32#64 8 40#64 (by decide),
    show p + 40#64 + 8 = p + 48#64 from bv_add_assoc_eq' p 40#64 8 48#64 (by decide),
    show p + 48#64 + 8 = p + 56#64 from bv_add_assoc_eq' p 48#64 8 56#64 (by decide)]; ac_rfl

private theorem array8_unfold2 (p : BitVec 64) (a0 a1 : BitVec 8) :
    array (t := i8) p [a0, a1] = (cell (t := i8) p a0 ⋆ cell (t := i8) (p + 1#64) a1) := by
  simp only [array, sep_emp]; rfl

private theorem array8_unfold5 (p : BitVec 64) (a0 a1 a2 a3 a4 : BitVec 8) :
    array (t := i8) p [a0, a1, a2, a3, a4] =
      (cell (t := i8) p a0 ⋆ cell (t := i8) (p + 1#64) a1 ⋆ cell (t := i8) (p + 2#64) a2 ⋆
       cell (t := i8) (p + 3#64) a3 ⋆ cell (t := i8) (p + 4#64) a4) := by
  simp only [array, sep_emp, show BitVec.ofNat 64 i8.bytes = 1#64 from rfl]
  rw [bv_add_assoc_eq' p 1#64 1#64 2#64 (by decide),
    bv_add_assoc_eq' p 2#64 1#64 3#64 (by decide),
    bv_add_assoc_eq' p 3#64 1#64 4#64 (by decide)]; ac_rfl

private theorem array8_unfold7 (p : BitVec 64) (a0 a1 a2 a3 a4 a5 a6 : BitVec 8) :
    array (t := i8) p [a0, a1, a2, a3, a4, a5, a6] =
      (cell (t := i8) p a0 ⋆ cell (t := i8) (p + 1#64) a1 ⋆ cell (t := i8) (p + 2#64) a2 ⋆
       cell (t := i8) (p + 3#64) a3 ⋆ cell (t := i8) (p + 4#64) a4 ⋆
       cell (t := i8) (p + 5#64) a5 ⋆ cell (t := i8) (p + 6#64) a6) := by
  simp only [array, sep_emp, show BitVec.ofNat 64 i8.bytes = 1#64 from rfl]
  rw [bv_add_assoc_eq' p 1#64 1#64 2#64 (by decide),
    bv_add_assoc_eq' p 2#64 1#64 3#64 (by decide),
    bv_add_assoc_eq' p 3#64 1#64 4#64 (by decide),
    bv_add_assoc_eq' p 4#64 1#64 5#64 (by decide),
    bv_add_assoc_eq' p 5#64 1#64 6#64 (by decide)]; ac_rfl

private theorem bv64_add_sub1 (a b c d : BitVec 64) (h : b + c - 1#64 = d) :
    a + b + c - 1#64 = a + d := by
  rw [← h]; simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]

private theorem cell_i8_eq_bytes_const (p : BitVec 64) (b : BitVec 8) (u : UInt8)
    (h : Int.toBytes 1 b.toInt = [u]) :
    cell (t := i8) p b = bytes p [u] := by
  unfold cell bytes; change Eq ((Int.toBytes 1 b.toInt).At p) = _; rw [h]

public section

/-! ## 1. Uniform Constructor Post-State & OOM Decrement Chain -/

/-- Chained `lk_dec` rollback on OOM across a list of consumed arguments. -/
@[expose] def lkDecChainSpec (rt : BitVec 64) : List (BitVec 64) → Mem 64 → (Mem 64 → Prop) → Prop
  | [], m, Q => Q m
  | x :: xs, m, Q =>
    lkDecCoreSpec (rt, x, ()) m (fun _ m' => lkDecChainSpec rt xs m' Q) (fun _ _ _ _ => False)

/-- Uniform post-state for a newly allocated `C0MultiHeap` constructor object `p` with
`objs : List (BitVec 64)` and `scBytes : List (BitVec 8)`. -/
@[expose] def lkCtorAllocPost (rt : BitVec 64) (regs : List RegionEntry) (live : AllocMap)
    (rm : LkRtMeta) (tag : Nat) (objs : List (BitVec 64)) (scBytes : List (BitVec 8))
    (R : Mem 64 → Prop) (p : BitVec 64) (m' : Mem 64) : Prop :=
  let al := lkCtorAlignedSize objs.length scBytes.length
  let scOff := 8 + objs.length * 8
  ∃ (regs' : List RegionEntry) (cap : Nat),
    SameRegionsGeom regs regs' ∧
    p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false ∧
    al ≤ cap ∧ cap = allocCap al ∧ live p = none ∧
    (MultiHeapInv rt regs' (live.insert p cap) ⋆
     lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
     LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr tag objs.length scBytes.length) ⋆
     array64 (p + 8#64) objs ⋆
     array (t := i8) (p + BitVec.ofNat 64 scOff) scBytes ⋆
     region (p + BitVec.ofNat 64 (scOff + scBytes.length)) (cap - (scOff + scBytes.length)) ⋆
     R) m'

/-- Helper bundling the common `lk_alloc_ctor` OOM-rollback + success postcondition shape. -/
@[expose] def lkMkCtorSpecCore (rt : BitVec 64) (tag : Nat) (objs : List (BitVec 64))
    (scBytes : List (BitVec 8)) (oomDrops : List (BitVec 64))
    (m : Mem 64) (Q : Post [i64]) : Prop :=
  let al := lkCtorAlignedSize objs.length scBytes.length
  ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (R : Mem 64 → Prop),
    (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m ∧
    (∀ m1, MultiMayOom regs al →
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m1 →
      lkDecChainSpec rt oomDrops m1 (fun m2 => Q (0#64, ()) m2)) ∧
    (∀ p m', lkCtorAllocPost rt regs live rm tag objs scBytes R p m' → Q (p, ()) m')

/-! ## 2. `*Val` & `RecursorRule` Constructors & Finishers (`13` functions) -/

@[expose] def lkCvalMkSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, nm, lps, ty, ()) m Q _ =>
    lkMkCtorSpecCore rt 0 [nm, lps, ty] [] [nm, lps, ty] m Q

theorem lk_cval_mk_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec) :
    ∀ xs m Q X, lkCvalMkSpec xs m Q X → Func.wp Γ lk_cval_mk.body xs m Q X := by
  dsimp [lk_cval_mk]; rintro ⟨rt, nm, lps, ty, ⟨⟩⟩ m Q X ⟨regs, live, rm, R, hm, hOom, hQ⟩
  unfold Func.wp lk_cval_mk_body
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
  rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
  refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
  rcases hres with ⟨rfl, hoom, hm1⟩ |
      ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, _, _, hp_fit, hnone, hm1⟩
  · sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
      refine lkDecCoreSpec_mono (hOom m1 hoom hm1) fun _ m2 hd2 => ?_
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine lkDecCoreSpec_mono hd2 fun _ m3 hd3 => ?_
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
          refine lkDecCoreSpec_mono hd3 fun _ m4 hq => ?_
          dsimp only [lkDecChainSpec] at hq; clear hQ; sym => fsteps
  · let rm' : LkRtMeta := { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
    change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 3 0) ⋆ array64 (p + 8#64) [1#64, 1#64, 1#64] ⋆
      region (p + 32#64) (cap - 32) ⋆ R) m1 at hm1
    rw [array64_unfold3] at hm1
    let FK := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 3 0) ⋆ region (p + 32#64) (cap - 32) ⋆ R
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
      refine ⟨1#64, _, by rw [ctor_slot_addr p 0 8#64 (by decide)]; framecalc using hm1,
        fun m2 hm2 => ?_⟩
      rw [ctor_slot_addr p 0 8#64 (by decide)] at hm2
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
        refine ⟨1#64, _, by rw [ctor_slot_addr p 1 16#64 (by decide)]; framecalc using hm2,
          fun m3 hm3 => ?_⟩
        rw [ctor_slot_addr p 1 16#64 (by decide)] at hm3
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
          refine ⟨1#64, _, by rw [ctor_slot_addr p 2 24#64 (by decide)]; framecalc using hm3,
            fun m4 hm4 => ?_⟩
          rw [ctor_slot_addr p 2 24#64 (by decide)] at hm4
          sym => fsteps; tactic =>
            refine ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hnone, ?_⟩
            dsimp only [List.length, array, sep_emp, FK] at hm4 ⊢
            rw [array64_unfold3]; framecalc using hm4

@[expose] def lkAxValMkSpec : Spec [i64, i64, i32] [i64] :=
  fun (rt, cval, isu, ()) m Q _ =>
    lkMkCtorSpecCore rt 0 [cval] [if isu ≠ 0#32 then 1#8 else 0#8] [cval] m Q

theorem lk_ax_val_mk_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU8 : Γ.Has "lk_ctor_set_uint8" lkCtorSetU8Spec) :
    ∀ xs m Q X, lkAxValMkSpec xs m Q X → Func.wp Γ lk_ax_val_mk.body xs m Q X := by
  dsimp [lk_ax_val_mk]; rintro ⟨rt, cv, isu, ⟨⟩⟩ m Q X ⟨regs, live, rm, R, hm, hOom, hQ⟩
  unfold Func.wp lk_ax_val_mk_body
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
  rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
  refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
  rcases hres with ⟨rfl, hoom, hm1⟩ |
      ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, _, _, hp_fit, hnone, hm1⟩
  · sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
      refine lkDecCoreSpec_mono (hOom m1 hoom hm1) fun _ m2 hq => ?_
      dsimp only [lkDecChainSpec] at hq; clear hQ; sym => fsteps
  · let rm' : LkRtMeta := { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
    have hcap24 : 24 ≤ cap := hal_le
    change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 1 1) ⋆ array64 (p + 8#64) [1#64] ⋆
      region (p + 16#64) (cap - 16) ⋆ R) m1 at hm1
    simp only [array64, sep_emp] at hm1
    obtain ⟨old0, hm1b⟩ := region_split_byte (m := m1) (p := p + 16#64) (n := cap - 16)
      (F := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
        LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 1 1) ⋆ cell64 (p + 8#64) 1#64 ⋆ R)
      (by omega) (by omega) (by framecalc using hm1)
    rw [bv_add_assoc_eq' p 16#64 1#64 17#64 (by decide),
      show cap - 16 - 1 = cap - 17 by omega] at hm1b
    let FK := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 1 1) ⋆ region (p + 17#64) (cap - 17) ⋆ R
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
      refine ⟨1#64, _, by rw [ctor_slot_addr p 0 8#64 (by decide)]; framecalc using hm1b,
        fun m2 hm2 => ?_⟩
      rw [ctor_slot_addr p 0 8#64 (by decide)] at hm2
      by_cases hisu : isu = 0#32
      · subst hisu; simp only [not_true_eq_false, ↓reduceIte] at hQ
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
          refine ⟨old0, _, by rw [ctor_u8_addr p 8 16#64 (by decide)]; framecalc using hm2,
            fun m3 hm3 => ?_⟩
          rw [ctor_u8_addr p 8 16#64 (by decide)] at hm3
          sym => fsteps; tactic =>
            refine ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hnone, ?_⟩
            dsimp only [List.length, array, array64, sep_emp, FK] at hm3 ⊢; framecalc using hm3
      · rw [ite_eq_left hisu] at hQ
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
          refine ⟨old0, _, by rw [ctor_u8_addr p 8 16#64 (by decide)]; framecalc using hm2,
            fun m3 hm3 => ?_⟩
          rw [ctor_u8_addr p 8 16#64 (by decide)] at hm3
          sym => fsteps; tactic =>
            refine ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hnone, ?_⟩
            dsimp only [List.length, array, array64, sep_emp, FK] at hm3 ⊢; framecalc using hm3

@[expose] def lkDefnValMkSpec : Spec [i64, i64, i64, i64, i32, i64] [i64] :=
  fun (rt, cval, val, hints, safety, all, ()) m Q _ =>
    let sb : BitVec 8 := if safety.toNat ≤ 2 then safety.setWidth 8 else 0#8
    lkMkCtorSpecCore rt 0 [cval, val, hints, all] [sb] [cval, val, hints, all] m Q

theorem lk_defn_val_mk_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU8 : Γ.Has "lk_ctor_set_uint8" lkCtorSetU8Spec) :
    ∀ xs m Q X, lkDefnValMkSpec xs m Q X → Func.wp Γ lk_defn_val_mk.body xs m Q X := by
  dsimp [lk_defn_val_mk]
  rintro ⟨rt, cv, val, hints, safety, all, ⟨⟩⟩ m Q X ⟨regs, live, rm, R, hm, hOom, hQ⟩
  unfold Func.wp lk_defn_val_mk_body
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
  rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
  refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
  rcases hres with ⟨rfl, hoom, hm1⟩ |
      ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, _, _, hp_fit, hnone, hm1⟩
  · sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
      refine lkDecCoreSpec_mono (hOom m1 hoom hm1) fun _ m2 hd2 => ?_
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine lkDecCoreSpec_mono hd2 fun _ m3 hd3 => ?_
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
          refine lkDecCoreSpec_mono hd3 fun _ m4 hd4 => ?_
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
            refine lkDecCoreSpec_mono hd4 fun _ m5 hq => ?_
            dsimp only [lkDecChainSpec] at hq; clear hQ; sym => fsteps
  · let rm' : LkRtMeta := { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
    have hcap48 : 48 ≤ cap := hal_le
    change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 4 1) ⋆
      array64 (p + 8#64) [1#64, 1#64, 1#64, 1#64] ⋆
      region (p + 40#64) (cap - 40) ⋆ R) m1 at hm1
    rw [array64_unfold4] at hm1
    obtain ⟨old0, hm1b⟩ := region_split_byte (m := m1) (p := p + 40#64) (n := cap - 40)
      (F := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
        LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 4 1) ⋆
        cell64 (p + 8#64) 1#64 ⋆ cell64 (p + 16#64) 1#64 ⋆ cell64 (p + 24#64) 1#64 ⋆
        cell64 (p + 32#64) 1#64 ⋆ R)
      (by omega) (by omega) (by framecalc using hm1)
    rw [bv_add_assoc_eq' p 40#64 1#64 41#64 (by decide),
      show cap - 40 - 1 = cap - 41 by omega] at hm1b
    let FK := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 4 1) ⋆ region (p + 41#64) (cap - 41) ⋆ R
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
      refine ⟨1#64, _, by rw [ctor_slot_addr p 0 8#64 (by decide)]; framecalc using hm1b,
        fun m2 hm2 => ?_⟩
      rw [ctor_slot_addr p 0 8#64 (by decide)] at hm2
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
        refine ⟨1#64, _, by rw [ctor_slot_addr p 1 16#64 (by decide)]; framecalc using hm2,
          fun m3 hm3 => ?_⟩
        rw [ctor_slot_addr p 1 16#64 (by decide)] at hm3
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
          refine ⟨1#64, _, by rw [ctor_slot_addr p 2 24#64 (by decide)]; framecalc using hm3,
            fun m4 hm4 => ?_⟩
          rw [ctor_slot_addr p 2 24#64 (by decide)] at hm4
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
            refine ⟨1#64, _, by rw [ctor_slot_addr p 3 32#64 (by decide)]; framecalc using hm4,
              fun m5 hm5 => ?_⟩
            rw [ctor_slot_addr p 3 32#64 (by decide)] at hm5
            by_cases hs : safety.toNat ≤ 2
            · have hule : safety.ule 2#32 = true := by simp [BitVec.ule, hs]
              rw [ite_eq_left hs] at hQ
              sym => fsteps; ftactic =>
                apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
                refine ⟨old0, _, by rw [ctor_u8_addr p 32 40#64 (by decide)]; framecalc using hm5,
                  fun m6 hm6 => ?_⟩
                rw [ctor_u8_addr p 32 40#64 (by decide)] at hm6
                sym => fsteps; tactic =>
                  refine ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hnone, ?_⟩
                  dsimp only [List.length, array, sep_emp, FK] at hm6 ⊢
                  rw [array64_unfold4]; framecalc using hm6
            · have hule : safety.ule 2#32 = false := by simp [BitVec.ule, hs]
              rw [ite_eq_right hs] at hQ
              sym => fsteps; ftactic =>
                apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
                refine ⟨old0, _, by rw [ctor_u8_addr p 32 40#64 (by decide)]; framecalc using hm5,
                  fun m6 hm6 => ?_⟩
                rw [ctor_u8_addr p 32 40#64 (by decide)] at hm6
                sym => fsteps; tactic =>
                  refine ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hnone, ?_⟩
                  dsimp only [List.length, array, sep_emp, FK] at hm6 ⊢
                  rw [array64_unfold4]; framecalc using hm6

@[expose] def lkThmValMkSpec : Spec [i64, i64, i64, i64] [i64] := lkCvalMkSpec

theorem lk_thm_val_mk_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec) :
    ∀ xs m Q X, lkThmValMkSpec xs m Q X → Func.wp Γ lk_thm_val_mk.body xs m Q X := by
  dsimp [lk_thm_val_mk]; rintro ⟨rt, cv, val, all, ⟨⟩⟩ m Q X ⟨regs, live, rm, R, hm, hOom, hQ⟩
  unfold Func.wp lk_thm_val_mk_body
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
  rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
  refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
  rcases hres with ⟨rfl, hoom, hm1⟩ |
      ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, _, _, hp_fit, hnone, hm1⟩
  · sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
      refine lkDecCoreSpec_mono (hOom m1 hoom hm1) fun _ m2 hd2 => ?_
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine lkDecCoreSpec_mono hd2 fun _ m3 hd3 => ?_
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
          refine lkDecCoreSpec_mono hd3 fun _ m4 hq => ?_
          dsimp only [lkDecChainSpec] at hq; clear hQ; sym => fsteps
  · let rm' : LkRtMeta := { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
    change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 3 0) ⋆ array64 (p + 8#64) [1#64, 1#64, 1#64] ⋆
      region (p + 32#64) (cap - 32) ⋆ R) m1 at hm1
    rw [array64_unfold3] at hm1
    let FK := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 3 0) ⋆ region (p + 32#64) (cap - 32) ⋆ R
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
      refine ⟨1#64, _, by rw [ctor_slot_addr p 0 8#64 (by decide)]; framecalc using hm1,
        fun m2 hm2 => ?_⟩
      rw [ctor_slot_addr p 0 8#64 (by decide)] at hm2
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
        refine ⟨1#64, _, by rw [ctor_slot_addr p 1 16#64 (by decide)]; framecalc using hm2,
          fun m3 hm3 => ?_⟩
        rw [ctor_slot_addr p 1 16#64 (by decide)] at hm3
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
          refine ⟨1#64, _, by rw [ctor_slot_addr p 2 24#64 (by decide)]; framecalc using hm3,
            fun m4 hm4 => ?_⟩
          rw [ctor_slot_addr p 2 24#64 (by decide)] at hm4
          sym => fsteps; tactic =>
            refine ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hnone, ?_⟩
            dsimp only [List.length, array, sep_emp, FK] at hm4 ⊢
            rw [array64_unfold3]; framecalc using hm4

@[expose] def lkOpaqueValMkSpec : Spec [i64, i64, i64, i64, i32] [i64] :=
  fun (rt, cval, val, all, isu, ()) m Q _ =>
    lkMkCtorSpecCore rt 0 [cval, val, all] [if isu ≠ 0#32 then 1#8 else 0#8] [cval, val, all] m Q

theorem lk_opaque_val_mk_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU8 : Γ.Has "lk_ctor_set_uint8" lkCtorSetU8Spec) :
    ∀ xs m Q X, lkOpaqueValMkSpec xs m Q X → Func.wp Γ lk_opaque_val_mk.body xs m Q X := by
  dsimp [lk_opaque_val_mk]
  rintro ⟨rt, cv, val, all, isu, ⟨⟩⟩ m Q X ⟨regs, live, rm, R, hm, hOom, hQ⟩
  unfold Func.wp lk_opaque_val_mk_body
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
  rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
  refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
  rcases hres with ⟨rfl, hoom, hm1⟩ |
      ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, _, _, hp_fit, hnone, hm1⟩
  · sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
      refine lkDecCoreSpec_mono (hOom m1 hoom hm1) fun _ m2 hd2 => ?_
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine lkDecCoreSpec_mono hd2 fun _ m3 hd3 => ?_
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
          refine lkDecCoreSpec_mono hd3 fun _ m4 hq => ?_
          dsimp only [lkDecChainSpec] at hq; clear hQ; sym => fsteps
  · let rm' : LkRtMeta := { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
    have hcap40 : 40 ≤ cap := hal_le
    change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 3 1) ⋆ array64 (p + 8#64) [1#64, 1#64, 1#64] ⋆
      region (p + 32#64) (cap - 32) ⋆ R) m1 at hm1
    rw [array64_unfold3] at hm1
    obtain ⟨old0, hm1b⟩ := region_split_byte (m := m1) (p := p + 32#64) (n := cap - 32)
      (F := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
        LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 3 1) ⋆
        cell64 (p + 8#64) 1#64 ⋆ cell64 (p + 16#64) 1#64 ⋆ cell64 (p + 24#64) 1#64 ⋆ R)
      (by omega) (by omega) (by framecalc using hm1)
    rw [bv_add_assoc_eq' p 32#64 1#64 33#64 (by decide),
      show cap - 32 - 1 = cap - 33 by omega] at hm1b
    let FK := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 3 1) ⋆ region (p + 33#64) (cap - 33) ⋆ R
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
      refine ⟨1#64, _, by rw [ctor_slot_addr p 0 8#64 (by decide)]; framecalc using hm1b,
        fun m2 hm2 => ?_⟩
      rw [ctor_slot_addr p 0 8#64 (by decide)] at hm2
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
        refine ⟨1#64, _, by rw [ctor_slot_addr p 1 16#64 (by decide)]; framecalc using hm2,
          fun m3 hm3 => ?_⟩
        rw [ctor_slot_addr p 1 16#64 (by decide)] at hm3
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
          refine ⟨1#64, _, by rw [ctor_slot_addr p 2 24#64 (by decide)]; framecalc using hm3,
            fun m4 hm4 => ?_⟩
          rw [ctor_slot_addr p 2 24#64 (by decide)] at hm4
          by_cases hisu : isu = 0#32
          · subst hisu; simp only [not_true_eq_false, ↓reduceIte] at hQ
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
              refine ⟨old0, _, by rw [ctor_u8_addr p 24 32#64 (by decide)]; framecalc using hm4,
                fun m5 hm5 => ?_⟩
              rw [ctor_u8_addr p 24 32#64 (by decide)] at hm5
              sym => fsteps; tactic =>
                refine ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hnone, ?_⟩
                dsimp only [List.length, array, sep_emp, FK] at hm5 ⊢
                rw [array64_unfold3]; framecalc using hm5
          · rw [ite_eq_left hisu] at hQ
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
              refine ⟨old0, _, by rw [ctor_u8_addr p 24 32#64 (by decide)]; framecalc using hm4,
                fun m5 hm5 => ?_⟩
              rw [ctor_u8_addr p 24 32#64 (by decide)] at hm5
              sym => fsteps; tactic =>
                refine ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hnone, ?_⟩
                dsimp only [List.length, array, sep_emp, FK] at hm5 ⊢
                rw [array64_unfold3]; framecalc using hm5

@[expose] def lkQuotValMkSpec : Spec [i64, i64, i32] [i64] :=
  fun (rt, cval, kind, ()) m Q _ =>
    let kb : BitVec 8 := if kind.toNat ≤ 3 then kind.setWidth 8 else 0#8
    lkMkCtorSpecCore rt 0 [cval] [kb] [cval] m Q

theorem lk_quot_val_mk_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU8 : Γ.Has "lk_ctor_set_uint8" lkCtorSetU8Spec) :
    ∀ xs m Q X, lkQuotValMkSpec xs m Q X → Func.wp Γ lk_quot_val_mk.body xs m Q X := by
  dsimp [lk_quot_val_mk]; rintro ⟨rt, cv, kind, ⟨⟩⟩ m Q X ⟨regs, live, rm, R, hm, hOom, hQ⟩
  unfold Func.wp lk_quot_val_mk_body
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
  rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
  refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
  rcases hres with ⟨rfl, hoom, hm1⟩ |
      ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, _, _, hp_fit, hnone, hm1⟩
  · sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
      refine lkDecCoreSpec_mono (hOom m1 hoom hm1) fun _ m2 hq => ?_
      dsimp only [lkDecChainSpec] at hq; clear hQ; sym => fsteps
  · let rm' : LkRtMeta := { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
    have hcap24 : 24 ≤ cap := hal_le
    change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 1 1) ⋆ array64 (p + 8#64) [1#64] ⋆
      region (p + 16#64) (cap - 16) ⋆ R) m1 at hm1
    simp only [array64, sep_emp] at hm1
    obtain ⟨old0, hm1b⟩ := region_split_byte (m := m1) (p := p + 16#64) (n := cap - 16)
      (F := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
        LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 1 1) ⋆ cell64 (p + 8#64) 1#64 ⋆ R)
      (by omega) (by omega) (by framecalc using hm1)
    rw [bv_add_assoc_eq' p 16#64 1#64 17#64 (by decide),
      show cap - 16 - 1 = cap - 17 by omega] at hm1b
    let FK := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 1 1) ⋆ region (p + 17#64) (cap - 17) ⋆ R
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
      refine ⟨1#64, _, by rw [ctor_slot_addr p 0 8#64 (by decide)]; framecalc using hm1b,
        fun m2 hm2 => ?_⟩
      rw [ctor_slot_addr p 0 8#64 (by decide)] at hm2
      by_cases hk : kind.toNat ≤ 3
      · have hule : kind.ule 3#32 = true := by simp [BitVec.ule, hk]
        rw [ite_eq_left hk] at hQ
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
          refine ⟨old0, _, by rw [ctor_u8_addr p 8 16#64 (by decide)]; framecalc using hm2,
            fun m3 hm3 => ?_⟩
          rw [ctor_u8_addr p 8 16#64 (by decide)] at hm3
          sym => fsteps; tactic =>
            refine ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hnone, ?_⟩
            dsimp only [List.length, array, array64, sep_emp, FK] at hm3 ⊢; framecalc using hm3
      · have hule : kind.ule 3#32 = false := by simp [BitVec.ule, hk]
        rw [ite_eq_right hk] at hQ
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
          refine ⟨old0, _, by rw [ctor_u8_addr p 8 16#64 (by decide)]; framecalc using hm2,
            fun m3 hm3 => ?_⟩
          rw [ctor_u8_addr p 8 16#64 (by decide)] at hm3
          sym => fsteps; tactic =>
            refine ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hnone, ?_⟩
            dsimp only [List.length, array, array64, sep_emp, FK] at hm3 ⊢; framecalc using hm3

@[expose] def lkInductValMkSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (rt, cv, np, ni, all, ctors, ()) m Q _ =>
    lkMkCtorSpecCore rt 0 [cv, np, ni, all, ctors, 1#64] [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]
      [cv, np, ni, all, ctors] m Q

theorem lk_induct_val_mk_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU8 : Γ.Has "lk_ctor_set_uint8" lkCtorSetU8Spec) :
    ∀ xs m Q X, lkInductValMkSpec xs m Q X → Func.wp Γ lk_induct_val_mk.body xs m Q X := by
  dsimp [lk_induct_val_mk]
  rintro ⟨rt, cv, np, ni, all, ctors, ⟨⟩⟩ m Q X ⟨regs, live, rm, R, hm, hOom, hQ⟩
  unfold Func.wp lk_induct_val_mk_body
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
  rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
  refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
  rcases hres with ⟨rfl, hoom, hm1⟩ |
      ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, _, _, hp_fit, hnone, hm1⟩
  · sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
      refine lkDecCoreSpec_mono (hOom m1 hoom hm1) fun _ m2 hd2 => ?_
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine lkDecCoreSpec_mono hd2 fun _ m3 hd3 => ?_
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
          refine lkDecCoreSpec_mono hd3 fun _ m4 hd4 => ?_
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
            refine lkDecCoreSpec_mono hd4 fun _ m5 hd5 => ?_
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
              refine lkDecCoreSpec_mono hd5 fun _ m6 hq => ?_
              dsimp only [lkDecChainSpec] at hq; clear hQ; sym => fsteps
  · let rm' : LkRtMeta := { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
    have hcap64 : 64 ≤ cap := hal_le
    change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 6 7) ⋆
      array64 (p + 8#64) [1#64, 1#64, 1#64, 1#64, 1#64, 1#64] ⋆
      region (p + 56#64) (cap - 56) ⋆ R) m1 at hm1
    rw [array64_unfold6] at hm1
    let FB := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 6 7) ⋆
      cell64 (p + 8#64) 1#64 ⋆ cell64 (p + 16#64) 1#64 ⋆ cell64 (p + 24#64) 1#64 ⋆
      cell64 (p + 32#64) 1#64 ⋆ cell64 (p + 40#64) 1#64 ⋆ cell64 (p + 48#64) 1#64 ⋆ R
    obtain ⟨o0, hb0⟩ := region_split_byte (m := m1) (p := p + 56#64) (n := cap - 56) (F := FB)
      (by omega) (by omega) (by dsimp only [FB]; framecalc using hm1)
    rw [bv_add_assoc_eq' p 56#64 1#64 57#64 (by decide),
      show cap - 56 - 1 = cap - 57 by omega] at hb0
    obtain ⟨o1, hb1⟩ := region_split_byte (m := m1) (p := p + 57#64) (n := cap - 57)
      (F := cell (t := i8) (p + 56#64) o0 ⋆ FB) (by omega) (by omega) (by framecalc using hb0)
    rw [bv_add_assoc_eq' p 57#64 1#64 58#64 (by decide),
      show cap - 57 - 1 = cap - 58 by omega] at hb1
    obtain ⟨o2, hb2⟩ := region_split_byte (m := m1) (p := p + 58#64) (n := cap - 58)
      (F := cell (t := i8) (p + 56#64) o0 ⋆ cell (t := i8) (p + 57#64) o1 ⋆ FB)
      (by omega) (by omega) (by framecalc using hb1)
    rw [bv_add_assoc_eq' p 58#64 1#64 59#64 (by decide),
      show cap - 58 - 1 = cap - 59 by omega] at hb2
    obtain ⟨o3, hb3⟩ := region_split_byte (m := m1) (p := p + 59#64) (n := cap - 59)
      (F := cell (t := i8) (p + 56#64) o0 ⋆ cell (t := i8) (p + 57#64) o1 ⋆
        cell (t := i8) (p + 58#64) o2 ⋆ FB)
      (by omega) (by omega) (by framecalc using hb2)
    rw [bv_add_assoc_eq' p 59#64 1#64 60#64 (by decide),
      show cap - 59 - 1 = cap - 60 by omega] at hb3
    obtain ⟨o4, hb4⟩ := region_split_byte (m := m1) (p := p + 60#64) (n := cap - 60)
      (F := cell (t := i8) (p + 56#64) o0 ⋆ cell (t := i8) (p + 57#64) o1 ⋆
        cell (t := i8) (p + 58#64) o2 ⋆ cell (t := i8) (p + 59#64) o3 ⋆ FB)
      (by omega) (by omega) (by framecalc using hb3)
    rw [bv_add_assoc_eq' p 60#64 1#64 61#64 (by decide),
      show cap - 60 - 1 = cap - 61 by omega] at hb4
    obtain ⟨o5, hb5⟩ := region_split_byte (m := m1) (p := p + 61#64) (n := cap - 61)
      (F := cell (t := i8) (p + 56#64) o0 ⋆ cell (t := i8) (p + 57#64) o1 ⋆
        cell (t := i8) (p + 58#64) o2 ⋆ cell (t := i8) (p + 59#64) o3 ⋆
        cell (t := i8) (p + 60#64) o4 ⋆ FB)
      (by omega) (by omega) (by framecalc using hb4)
    rw [bv_add_assoc_eq' p 61#64 1#64 62#64 (by decide),
      show cap - 61 - 1 = cap - 62 by omega] at hb5
    obtain ⟨o6, hb6⟩ := region_split_byte (m := m1) (p := p + 62#64) (n := cap - 62)
      (F := cell (t := i8) (p + 56#64) o0 ⋆ cell (t := i8) (p + 57#64) o1 ⋆
        cell (t := i8) (p + 58#64) o2 ⋆ cell (t := i8) (p + 59#64) o3 ⋆
        cell (t := i8) (p + 60#64) o4 ⋆ cell (t := i8) (p + 61#64) o5 ⋆ FB)
      (by omega) (by omega) (by framecalc using hb5)
    rw [bv_add_assoc_eq' p 62#64 1#64 63#64 (by decide),
      show cap - 62 - 1 = cap - 63 by omega] at hb6
    dsimp only [FB] at hb6
    let FK := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 6 7) ⋆ region (p + 63#64) (cap - 63) ⋆ R
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
      refine ⟨1#64, _, by rw [ctor_slot_addr p 0 8#64 (by decide)]; framecalc using hb6,
        fun m2 hm2 => ?_⟩
      rw [ctor_slot_addr p 0 8#64 (by decide)] at hm2
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
        refine ⟨1#64, _, by rw [ctor_slot_addr p 1 16#64 (by decide)]; framecalc using hm2,
          fun m3 hm3 => ?_⟩
        rw [ctor_slot_addr p 1 16#64 (by decide)] at hm3
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
          refine ⟨1#64, _, by rw [ctor_slot_addr p 2 24#64 (by decide)]; framecalc using hm3,
            fun m4 hm4 => ?_⟩
          rw [ctor_slot_addr p 2 24#64 (by decide)] at hm4
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
            refine ⟨1#64, _, by rw [ctor_slot_addr p 3 32#64 (by decide)]; framecalc using hm4,
              fun m5 hm5 => ?_⟩
            rw [ctor_slot_addr p 3 32#64 (by decide)] at hm5
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
              refine ⟨1#64, _, by rw [ctor_slot_addr p 4 40#64 (by decide)]; framecalc using hm5,
                fun m6 hm6 => ?_⟩
              rw [ctor_slot_addr p 4 40#64 (by decide)] at hm6
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
                refine ⟨1#64, _, by rw [ctor_slot_addr p 5 48#64 (by decide)]; framecalc using hm6,
                  fun m7 hm7 => ?_⟩
                rw [ctor_slot_addr p 5 48#64 (by decide)] at hm7
                sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
                  refine ⟨o0, _, by rw [ctor_u8_addr p 48 56#64 (by decide)]; framecalc using hm7,
                    fun m8 hm8 => ?_⟩
                  rw [ctor_u8_addr p 48 56#64 (by decide)] at hm8
                  sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
                    refine ⟨o1, _, by rw [ctor_u8_addr p 49 57#64 (by decide)]; framecalc using hm8,
                      fun m9 hm9 => ?_⟩
                    rw [ctor_u8_addr p 49 57#64 (by decide)] at hm9
                    sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; apply hSetU8
                      dsimp only [vals, Arg.val, lkCtorSetU8Spec]
                      refine ⟨o2, _,
                        by rw [ctor_u8_addr p 50 58#64 (by decide)]; framecalc using hm9,
                        fun m10 hm10 => ?_⟩
                      rw [ctor_u8_addr p 50 58#64 (by decide)] at hm10
                      sym => fsteps_nogrp; ftactic =>
                        apply wp_call_of_spec; apply hSetU8
                        dsimp only [vals, Arg.val, lkCtorSetU8Spec]
                        refine ⟨o3, _,
                          by rw [ctor_u8_addr p 51 59#64 (by decide)]; framecalc using hm10,
                          fun m11 hm11 => ?_⟩
                        rw [ctor_u8_addr p 51 59#64 (by decide)] at hm11
                        sym => fsteps_nogrp; ftactic =>
                          apply wp_call_of_spec; apply hSetU8
                          dsimp only [vals, Arg.val, lkCtorSetU8Spec]
                          refine ⟨o4, _,
                            by rw [ctor_u8_addr p 52 60#64 (by decide)]; framecalc using hm11,
                            fun m12 hm12 => ?_⟩
                          rw [ctor_u8_addr p 52 60#64 (by decide)] at hm12
                          sym => fsteps_nogrp; ftactic =>
                            apply wp_call_of_spec; apply hSetU8
                            dsimp only [vals, Arg.val, lkCtorSetU8Spec]
                            refine ⟨o5, _,
                              by rw [ctor_u8_addr p 53 61#64 (by decide)]; framecalc using hm12,
                              fun m13 hm13 => ?_⟩
                            rw [ctor_u8_addr p 53 61#64 (by decide)] at hm13
                            sym => fsteps_nogrp; ftactic =>
                              apply wp_call_of_spec; apply hSetU8
                              dsimp only [vals, Arg.val, lkCtorSetU8Spec]
                              refine ⟨o6, _,
                                by rw [ctor_u8_addr p 54 62#64 (by decide)]; framecalc using hm13,
                                fun m14 hm14 => ?_⟩
                              rw [ctor_u8_addr p 54 62#64 (by decide)] at hm14
                              sym => fsteps; tactic =>
                                refine ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac,
                                  hnone, ?_⟩
                                dsimp only [List.length, FK] at hm14 ⊢
                                rw [array64_unfold6, array8_unfold7,
                                  bv_add_assoc_eq' p 56#64 1#64 57#64 (by decide),
                                  bv_add_assoc_eq' p 56#64 2#64 58#64 (by decide),
                                  bv_add_assoc_eq' p 56#64 3#64 59#64 (by decide),
                                  bv_add_assoc_eq' p 56#64 4#64 60#64 (by decide),
                                  bv_add_assoc_eq' p 56#64 5#64 61#64 (by decide),
                                  bv_add_assoc_eq' p 56#64 6#64 62#64 (by decide)]
                                framecalc using hm14

@[expose] def lkInductValFinishSpec : Spec [i64, i64, i64, i32] [i64] :=
  fun (rt, o, nnested, flags, ()) m Q _ =>
    if o = 0#64 then
      lkDecCoreSpec (rt, nnested, ()) m (fun _ m' => Q (0#64, ()) m') (fun _ _ _ _ => False)
    else
      ∃ (oldN : BitVec 64) (b0 b1 b2 b3 b4 b5 b6 : BitVec 8) (R : Mem 64 → Prop),
        (cell64 (o + 48#64) oldN ⋆ cell (t := i8) (o + 56#64) b0 ⋆
          cell (t := i8) (o + 57#64) b1 ⋆ cell (t := i8) (o + 58#64) b2 ⋆
          cell (t := i8) (o + 59#64) b3 ⋆ cell (t := i8) (o + 60#64) b4 ⋆
          cell (t := i8) (o + 61#64) b5 ⋆ cell (t := i8) (o + 62#64) b6 ⋆ R) m ∧
        ∀ m',
          (cell64 (o + 48#64) nnested ⋆
            cell (t := i8) (o + 56#64) ((flags &&& 1#32).setWidth 8) ⋆
            cell (t := i8) (o + 57#64) (((flags >>> 1#32) &&& 1#32).setWidth 8) ⋆
            cell (t := i8) (o + 58#64) (((flags >>> 2#32) &&& 1#32).setWidth 8) ⋆
            cell (t := i8) (o + 59#64) (((flags >>> 3#32) &&& 1#32).setWidth 8) ⋆
            cell (t := i8) (o + 60#64) (((flags >>> 4#32) &&& 1#32).setWidth 8) ⋆
            cell (t := i8) (o + 61#64) (((flags >>> 5#32) &&& 1#32).setWidth 8) ⋆
            cell (t := i8) (o + 62#64) (((flags >>> 6#32) &&& 1#32).setWidth 8) ⋆ R) m' →
          Q (o, ()) m'

theorem lk_induct_val_finish_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU8 : Γ.Has "lk_ctor_set_uint8" lkCtorSetU8Spec) :
    ∀ xs m Q X, lkInductValFinishSpec xs m Q X → Func.wp Γ lk_induct_val_finish.body xs m Q X := by
  dsimp [lk_induct_val_finish]; rintro ⟨rt, o, nn, flags, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_induct_val_finish_body; dsimp only [lkInductValFinishSpec] at hspec
  by_cases ho : o = 0#64
  · rw [ite_eq_left ho] at hspec; subst ho
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
      refine lkDecCoreSpec_mono hspec fun _ m' hq => ?_; sym => fsteps
  · rw [ite_eq_right ho] at hspec; rcases hspec with ⟨oldN, b0, b1, b2, b3, b4, b5, b6, R, hm, hQ⟩
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
      refine ⟨oldN, _, by rw [ctor_slot_addr o 5 48#64 (by decide)]; framecalc using hm,
        fun m1 hm1 => ?_⟩
      rw [ctor_slot_addr o 5 48#64 (by decide)] at hm1
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
        refine ⟨b0, _, by rw [ctor_u8_addr o 48 56#64 (by decide)]; framecalc using hm1,
          fun m2 hm2 => ?_⟩
        rw [ctor_u8_addr o 48 56#64 (by decide)] at hm2
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
          refine ⟨b1, _, by rw [ctor_u8_addr o 49 57#64 (by decide)]; framecalc using hm2,
            fun m3 hm3 => ?_⟩
          rw [ctor_u8_addr o 49 57#64 (by decide)] at hm3
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
            refine ⟨b2, _, by rw [ctor_u8_addr o 50 58#64 (by decide)]; framecalc using hm3,
              fun m4 hm4 => ?_⟩
            rw [ctor_u8_addr o 50 58#64 (by decide)] at hm4
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
              refine ⟨b3, _, by rw [ctor_u8_addr o 51 59#64 (by decide)]; framecalc using hm4,
                fun m5 hm5 => ?_⟩
              rw [ctor_u8_addr o 51 59#64 (by decide)] at hm5
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
                refine ⟨b4, _, by rw [ctor_u8_addr o 52 60#64 (by decide)]; framecalc using hm5,
                  fun m6 hm6 => ?_⟩
                rw [ctor_u8_addr o 52 60#64 (by decide)] at hm6
                sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
                  refine ⟨b5, _, by rw [ctor_u8_addr o 53 61#64 (by decide)]; framecalc using hm6,
                    fun m7 hm7 => ?_⟩
                  rw [ctor_u8_addr o 53 61#64 (by decide)] at hm7
                  sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
                    refine ⟨b6, _, by rw [ctor_u8_addr o 54 62#64 (by decide)]; framecalc using hm7,
                      fun m8 hm8 => ?_⟩
                    rw [ctor_u8_addr o 54 62#64 (by decide)] at hm8
                    sym => fsteps; tactic => framecalc using hm8

@[expose] def lkCtorValMkSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (rt, cv, ind, cidx, np, nf, ()) m Q _ =>
    lkMkCtorSpecCore rt 0 [cv, ind, cidx, np, nf] [0#8] [cv, ind, cidx, np, nf] m Q

theorem lk_ctor_val_mk_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU8 : Γ.Has "lk_ctor_set_uint8" lkCtorSetU8Spec) :
    ∀ xs m Q X, lkCtorValMkSpec xs m Q X → Func.wp Γ lk_ctor_val_mk.body xs m Q X := by
  dsimp [lk_ctor_val_mk]
  rintro ⟨rt, cv, ind, cidx, np, nf, ⟨⟩⟩ m Q X ⟨regs, live, rm, R, hm, hOom, hQ⟩
  unfold Func.wp lk_ctor_val_mk_body
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
  rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
  refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
  rcases hres with ⟨rfl, hoom, hm1⟩ |
      ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, _, _, hp_fit, hnone, hm1⟩
  · sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
      refine lkDecCoreSpec_mono (hOom m1 hoom hm1) fun _ m2 hd2 => ?_
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine lkDecCoreSpec_mono hd2 fun _ m3 hd3 => ?_
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
          refine lkDecCoreSpec_mono hd3 fun _ m4 hd4 => ?_
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
            refine lkDecCoreSpec_mono hd4 fun _ m5 hd5 => ?_
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
              refine lkDecCoreSpec_mono hd5 fun _ m6 hq => ?_
              dsimp only [lkDecChainSpec] at hq; clear hQ; sym => fsteps
  · let rm' : LkRtMeta := { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
    have hcap56 : 56 ≤ cap := hal_le
    change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 5 1) ⋆
      array64 (p + 8#64) [1#64, 1#64, 1#64, 1#64, 1#64] ⋆
      region (p + 48#64) (cap - 48) ⋆ R) m1 at hm1
    rw [array64_unfold5] at hm1
    obtain ⟨old0, hm1b⟩ := region_split_byte (m := m1) (p := p + 48#64) (n := cap - 48)
      (F := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
        LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 5 1) ⋆
        cell64 (p + 8#64) 1#64 ⋆ cell64 (p + 16#64) 1#64 ⋆ cell64 (p + 24#64) 1#64 ⋆
        cell64 (p + 32#64) 1#64 ⋆ cell64 (p + 40#64) 1#64 ⋆ R)
      (by omega) (by omega) (by framecalc using hm1)
    rw [bv_add_assoc_eq' p 48#64 1#64 49#64 (by decide),
      show cap - 48 - 1 = cap - 49 by omega] at hm1b
    let FK := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 5 1) ⋆ region (p + 49#64) (cap - 49) ⋆ R
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
      refine ⟨1#64, _, by rw [ctor_slot_addr p 0 8#64 (by decide)]; framecalc using hm1b,
        fun m2 hm2 => ?_⟩
      rw [ctor_slot_addr p 0 8#64 (by decide)] at hm2
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
        refine ⟨1#64, _, by rw [ctor_slot_addr p 1 16#64 (by decide)]; framecalc using hm2,
          fun m3 hm3 => ?_⟩
        rw [ctor_slot_addr p 1 16#64 (by decide)] at hm3
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
          refine ⟨1#64, _, by rw [ctor_slot_addr p 2 24#64 (by decide)]; framecalc using hm3,
            fun m4 hm4 => ?_⟩
          rw [ctor_slot_addr p 2 24#64 (by decide)] at hm4
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
            refine ⟨1#64, _, by rw [ctor_slot_addr p 3 32#64 (by decide)]; framecalc using hm4,
              fun m5 hm5 => ?_⟩
            rw [ctor_slot_addr p 3 32#64 (by decide)] at hm5
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
              refine ⟨1#64, _, by rw [ctor_slot_addr p 4 40#64 (by decide)]; framecalc using hm5,
                fun m6 hm6 => ?_⟩
              rw [ctor_slot_addr p 4 40#64 (by decide)] at hm6
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
                refine ⟨old0, _, by rw [ctor_u8_addr p 40 48#64 (by decide)]; framecalc using hm6,
                  fun m7 hm7 => ?_⟩
                rw [ctor_u8_addr p 40 48#64 (by decide)] at hm7
                sym => fsteps; tactic =>
                  refine ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hnone, ?_⟩
                  dsimp only [List.length, array, sep_emp, FK] at hm7 ⊢
                  rw [array64_unfold5]; framecalc using hm7

@[expose] def lkCtorValSetUnsafeSpec : Spec [i64, i32] [i64] :=
  fun (o, isu, ()) m Q _ =>
    if o = 0#64 then Q (0#64, ()) m
    else
      ∃ (old : BitVec 8) (R : Mem 64 → Prop),
        (cell (t := i8) (o + 48#64) old ⋆ R) m ∧
        ∀ m', (cell (t := i8) (o + 48#64) (if isu ≠ 0#32 then 1#8 else 0#8) ⋆ R) m' →
          Q (o, ()) m'

theorem lk_ctor_val_set_unsafe_wp (Γ : Env)
    (hSetU8 : Γ.Has "lk_ctor_set_uint8" lkCtorSetU8Spec) :
    ∀ xs m Q X, lkCtorValSetUnsafeSpec xs m Q X →
      Func.wp Γ lk_ctor_val_set_unsafe.body xs m Q X := by
  dsimp [lk_ctor_val_set_unsafe]; rintro ⟨o, isu, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_ctor_val_set_unsafe_body; dsimp only [lkCtorValSetUnsafeSpec] at hspec
  by_cases ho : o = 0#64
  · rw [ite_eq_left ho] at hspec; subst ho; sym => fsteps
  · rw [ite_eq_right ho] at hspec; rcases hspec with ⟨old, R, hm, hQ⟩
    by_cases hi : isu = 0#32
    · subst hi; simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hQ
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
        refine ⟨old, R, by rw [ctor_u8_addr o 40 48#64 (by decide)]; exact hm, fun m1 hm1 => ?_⟩
        rw [ctor_u8_addr o 40 48#64 (by decide)] at hm1
        have hq := hQ m1 hm1; clear hQ; sym => fsteps
    · rw [ite_eq_left hi] at hQ
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
        refine ⟨old, R, by rw [ctor_u8_addr o 40 48#64 (by decide)]; exact hm, fun m1 hm1 => ?_⟩
        rw [ctor_u8_addr o 40 48#64 (by decide)] at hm1
        have hq := hQ m1 hm1; clear hQ; sym => fsteps

@[expose] def lkRecRuleMkSpec : Spec [i64, i64, i64, i64] [i64] := lkCvalMkSpec

theorem lk_rec_rule_mk_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec) :
    ∀ xs m Q X, lkRecRuleMkSpec xs m Q X → Func.wp Γ lk_rec_rule_mk.body xs m Q X := by
  dsimp [lk_rec_rule_mk]; rintro ⟨rt, ct, nf, rhs, ⟨⟩⟩ m Q X ⟨regs, live, rm, R, hm, hOom, hQ⟩
  unfold Func.wp lk_rec_rule_mk_body
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
  rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
  refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
  rcases hres with ⟨rfl, hoom, hm1⟩ |
      ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, _, _, hp_fit, hnone, hm1⟩
  · sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
      refine lkDecCoreSpec_mono (hOom m1 hoom hm1) fun _ m2 hd2 => ?_
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine lkDecCoreSpec_mono hd2 fun _ m3 hd3 => ?_
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
          refine lkDecCoreSpec_mono hd3 fun _ m4 hq => ?_
          dsimp only [lkDecChainSpec] at hq; clear hQ; sym => fsteps
  · let rm' : LkRtMeta := { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
    change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 3 0) ⋆ array64 (p + 8#64) [1#64, 1#64, 1#64] ⋆
      region (p + 32#64) (cap - 32) ⋆ R) m1 at hm1
    rw [array64_unfold3] at hm1
    let FK := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 3 0) ⋆ region (p + 32#64) (cap - 32) ⋆ R
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
      refine ⟨1#64, _, by rw [ctor_slot_addr p 0 8#64 (by decide)]; framecalc using hm1,
        fun m2 hm2 => ?_⟩
      rw [ctor_slot_addr p 0 8#64 (by decide)] at hm2
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
        refine ⟨1#64, _, by rw [ctor_slot_addr p 1 16#64 (by decide)]; framecalc using hm2,
          fun m3 hm3 => ?_⟩
        rw [ctor_slot_addr p 1 16#64 (by decide)] at hm3
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
          refine ⟨1#64, _, by rw [ctor_slot_addr p 2 24#64 (by decide)]; framecalc using hm3,
            fun m4 hm4 => ?_⟩
          rw [ctor_slot_addr p 2 24#64 (by decide)] at hm4
          sym => fsteps; tactic =>
            refine ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hnone, ?_⟩
            dsimp only [List.length, array, sep_emp, FK] at hm4 ⊢
            rw [array64_unfold3]; framecalc using hm4

@[expose] def lkRecValMkSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (rt, cv, all, np, ni, nm, ()) m Q _ =>
    lkMkCtorSpecCore rt 0 [cv, all, np, ni, nm, 1#64, 1#64] [0#8, 0#8]
      [cv, all, np, ni, nm] m Q

theorem lk_rec_val_mk_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU8 : Γ.Has "lk_ctor_set_uint8" lkCtorSetU8Spec) :
    ∀ xs m Q X, lkRecValMkSpec xs m Q X → Func.wp Γ lk_rec_val_mk.body xs m Q X := by
  dsimp [lk_rec_val_mk]
  rintro ⟨rt, cv, all, np, ni, nm, ⟨⟩⟩ m Q X ⟨regs, live, rm, R, hm, hOom, hQ⟩
  unfold Func.wp lk_rec_val_mk_body
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
  rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
  refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
  rcases hres with ⟨rfl, hoom, hm1⟩ |
      ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, _, _, hp_fit, hnone, hm1⟩
  · sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
      refine lkDecCoreSpec_mono (hOom m1 hoom hm1) fun _ m2 hd2 => ?_
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine lkDecCoreSpec_mono hd2 fun _ m3 hd3 => ?_
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
          refine lkDecCoreSpec_mono hd3 fun _ m4 hd4 => ?_
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
            refine lkDecCoreSpec_mono hd4 fun _ m5 hd5 => ?_
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
              refine lkDecCoreSpec_mono hd5 fun _ m6 hq => ?_
              dsimp only [lkDecChainSpec] at hq; clear hQ; sym => fsteps
  · let rm' : LkRtMeta := { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
    have hcap72 : 72 ≤ cap := hal_le
    change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 7 2) ⋆
      array64 (p + 8#64) [1#64, 1#64, 1#64, 1#64, 1#64, 1#64, 1#64] ⋆
      region (p + 64#64) (cap - 64) ⋆ R) m1 at hm1
    rw [array64_unfold7] at hm1
    let FB := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 7 2) ⋆
      cell64 (p + 8#64) 1#64 ⋆ cell64 (p + 16#64) 1#64 ⋆ cell64 (p + 24#64) 1#64 ⋆
      cell64 (p + 32#64) 1#64 ⋆ cell64 (p + 40#64) 1#64 ⋆ cell64 (p + 48#64) 1#64 ⋆
      cell64 (p + 56#64) 1#64 ⋆ R
    obtain ⟨o0, hb0⟩ := region_split_byte (m := m1) (p := p + 64#64) (n := cap - 64) (F := FB)
      (by omega) (by omega) (by dsimp only [FB]; framecalc using hm1)
    rw [bv_add_assoc_eq' p 64#64 1#64 65#64 (by decide),
      show cap - 64 - 1 = cap - 65 by omega] at hb0
    obtain ⟨o1, hb1⟩ := region_split_byte (m := m1) (p := p + 65#64) (n := cap - 65)
      (F := cell (t := i8) (p + 64#64) o0 ⋆ FB) (by omega) (by omega) (by framecalc using hb0)
    rw [bv_add_assoc_eq' p 65#64 1#64 66#64 (by decide),
      show cap - 65 - 1 = cap - 66 by omega] at hb1
    dsimp only [FB] at hb1
    let FK := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 7 2) ⋆ region (p + 66#64) (cap - 66) ⋆ R
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
      refine ⟨1#64, _, by rw [ctor_slot_addr p 0 8#64 (by decide)]; framecalc using hb1,
        fun m2 hm2 => ?_⟩
      rw [ctor_slot_addr p 0 8#64 (by decide)] at hm2
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
        refine ⟨1#64, _, by rw [ctor_slot_addr p 1 16#64 (by decide)]; framecalc using hm2,
          fun m3 hm3 => ?_⟩
        rw [ctor_slot_addr p 1 16#64 (by decide)] at hm3
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
          refine ⟨1#64, _, by rw [ctor_slot_addr p 2 24#64 (by decide)]; framecalc using hm3,
            fun m4 hm4 => ?_⟩
          rw [ctor_slot_addr p 2 24#64 (by decide)] at hm4
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
            refine ⟨1#64, _, by rw [ctor_slot_addr p 3 32#64 (by decide)]; framecalc using hm4,
              fun m5 hm5 => ?_⟩
            rw [ctor_slot_addr p 3 32#64 (by decide)] at hm5
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
              refine ⟨1#64, _, by rw [ctor_slot_addr p 4 40#64 (by decide)]; framecalc using hm5,
                fun m6 hm6 => ?_⟩
              rw [ctor_slot_addr p 4 40#64 (by decide)] at hm6
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
                refine ⟨1#64, _, by rw [ctor_slot_addr p 5 48#64 (by decide)]; framecalc using hm6,
                  fun m7 hm7 => ?_⟩
                rw [ctor_slot_addr p 5 48#64 (by decide)] at hm7
                sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
                  refine ⟨1#64, _,
                    by rw [ctor_slot_addr p 6 56#64 (by decide)]; framecalc using hm7,
                    fun m8 hm8 => ?_⟩
                  rw [ctor_slot_addr p 6 56#64 (by decide)] at hm8
                  sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
                    refine ⟨o0, _, by rw [ctor_u8_addr p 56 64#64 (by decide)]; framecalc using hm8,
                      fun m9 hm9 => ?_⟩
                    rw [ctor_u8_addr p 56 64#64 (by decide)] at hm9
                    sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; apply hSetU8
                      dsimp only [vals, Arg.val, lkCtorSetU8Spec]
                      refine ⟨o1, _,
                        by rw [ctor_u8_addr p 57 65#64 (by decide)]; framecalc using hm9,
                        fun m10 hm10 => ?_⟩
                      rw [ctor_u8_addr p 57 65#64 (by decide)] at hm10
                      sym => fsteps; tactic =>
                        refine ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hnone, ?_⟩
                        dsimp only [List.length, FK] at hm10 ⊢
                        rw [array64_unfold7, array8_unfold2,
                          bv_add_assoc_eq' p 64#64 1#64 65#64 (by decide)]
                        framecalc using hm10

@[expose] def lkRecValFinishSpec : Spec [i64, i64, i64, i64, i32] [i64] :=
  fun (rt, o, nminors, rules, flags, ()) m Q _ =>
    if o = 0#64 then
      lkDecChainSpec rt [nminors, rules] m (fun m' => Q (0#64, ()) m')
    else
      ∃ (oldM oldR : BitVec 64) (b0 b1 : BitVec 8) (R : Mem 64 → Prop),
        (cell64 (o + 48#64) oldM ⋆ cell64 (o + 56#64) oldR ⋆
          cell (t := i8) (o + 64#64) b0 ⋆ cell (t := i8) (o + 65#64) b1 ⋆ R) m ∧
        ∀ m',
          (cell64 (o + 48#64) nminors ⋆ cell64 (o + 56#64) rules ⋆
            cell (t := i8) (o + 64#64) ((flags &&& 1#32).setWidth 8) ⋆
            cell (t := i8) (o + 65#64) (((flags >>> 1#32) &&& 1#32).setWidth 8) ⋆ R) m' →
          Q (o, ()) m'

theorem lk_rec_val_finish_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU8 : Γ.Has "lk_ctor_set_uint8" lkCtorSetU8Spec) :
    ∀ xs m Q X, lkRecValFinishSpec xs m Q X → Func.wp Γ lk_rec_val_finish.body xs m Q X := by
  dsimp [lk_rec_val_finish]; rintro ⟨rt, o, nmin, rules, flags, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_rec_val_finish_body; dsimp only [lkRecValFinishSpec] at hspec
  by_cases ho : o = 0#64
  · rw [ite_eq_left ho] at hspec; subst ho
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
      refine lkDecCoreSpec_mono hspec fun _ m1 hd2 => ?_
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine lkDecCoreSpec_mono hd2 fun _ m2 hq => ?_
        dsimp only [lkDecChainSpec] at hq; sym => fsteps
  · rw [ite_eq_right ho] at hspec; rcases hspec with ⟨oldM, oldR, b0, b1, R, hm, hQ⟩
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
      refine ⟨oldM, _, by rw [ctor_slot_addr o 5 48#64 (by decide)]; framecalc using hm,
        fun m1 hm1 => ?_⟩
      rw [ctor_slot_addr o 5 48#64 (by decide)] at hm1
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
        refine ⟨oldR, _, by rw [ctor_slot_addr o 6 56#64 (by decide)]; framecalc using hm1,
          fun m2 hm2 => ?_⟩
        rw [ctor_slot_addr o 6 56#64 (by decide)] at hm2
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
          refine ⟨b0, _, by rw [ctor_u8_addr o 56 64#64 (by decide)]; framecalc using hm2,
            fun m3 hm3 => ?_⟩
          rw [ctor_u8_addr o 56 64#64 (by decide)] at hm3
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
            refine ⟨b1, _, by rw [ctor_u8_addr o 57 65#64 (by decide)]; framecalc using hm3,
              fun m4 hm4 => ?_⟩
            rw [ctor_u8_addr o 57 65#64 (by decide)] at hm4
            sym => fsteps; tactic => framecalc using hm4

/-! ## 3. `ConstantInfo` & `Declaration` Constructors (`18` functions) -/

@[expose] def lkCinfoMkTagSpec : Spec [i64, i32, i64] [i64] :=
  fun (rt, tag, val, ()) m Q _ =>
    if 7 < tag.toNat then
      lkDecCoreSpec (rt, val, ()) m (fun _ m' => Q (0#64, ()) m') (fun _ _ _ _ => False)
    else
      lkMkCtorSpecCore rt tag.toNat [val] [] [val] m Q

theorem lk_cinfo_mk_tag_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec) :
    ∀ xs m Q X, lkCinfoMkTagSpec xs m Q X → Func.wp Γ lk_cinfo_mk_tag.body xs m Q X := by
  dsimp [lk_cinfo_mk_tag]; rintro ⟨rt, tag, val, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_cinfo_mk_tag_body; dsimp only [lkCinfoMkTagSpec] at hspec
  by_cases hgt : 7 < tag.toNat
  · have hult : (7#32 : BitVec 32).ult tag = true := by simp [BitVec.ult, hgt]
    rw [ite_eq_left hgt] at hspec
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
      refine lkDecCoreSpec_mono hspec fun _ m' hq => ?_; sym => fsteps
  · have hult : (7#32 : BitVec 32).ult tag = false := by simp [BitVec.ult, hgt]
    rw [ite_eq_right hgt] at hspec
    rcases hspec with ⟨regs, live, rm, R, hm, hOom, hQ⟩
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
      rw [ite_eq_right (show ¬ (lkMaxCtorTag < tag.toNat ∨
          lkMaxCtorNumObjs < BitVec.toNat (1 : BitVec 32) ∨
          lkMaxCtorScalarsSize < BitVec.toNat (0 : BitVec 32)) by
        unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize
        change ¬ (243 < tag.toNat ∨ 255 < 1 ∨ 1023 < 0); omega)]
      refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
      rcases hres with ⟨rfl, hoom, hm1⟩ |
          ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, _, _, hp_fit, hnone, hm1⟩
      · sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
          refine lkDecCoreSpec_mono (hOom m1 hoom hm1) fun _ m2 hq => ?_
          dsimp only [lkDecChainSpec] at hq; clear hQ; sym => fsteps
      · let rm' : LkRtMeta := { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
        change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
          LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr tag.toNat 1 0) ⋆ array64 (p + 8#64) [1#64] ⋆
          region (p + 16#64) (cap - 16) ⋆ R) m1 at hm1
        simp only [array64, sep_emp] at hm1
        let FK := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
          LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr tag.toNat 1 0) ⋆
          region (p + 16#64) (cap - 16) ⋆ R
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
          refine ⟨1#64, _, by rw [ctor_slot_addr p 0 8#64 (by decide)]; framecalc using hm1,
            fun m2 hm2 => ?_⟩
          rw [ctor_slot_addr p 0 8#64 (by decide)] at hm2
          sym => fsteps; tactic =>
            refine ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hnone, ?_⟩
            dsimp only [List.length, array, array64, sep_emp, FK] at hm2 ⊢
            framecalc using hm2

@[expose] def lkWrap1Spec (tag : Nat) : Spec [i64, i64] [i64] :=
  fun (rt, v, ()) m Q _ => lkMkCtorSpecCore rt tag [v] [] [v] m Q

theorem lk_cinfo_mk_ax_wp (Γ : Env) (hTag : Γ.Has "lk_cinfo_mk_tag" lkCinfoMkTagSpec) :
    ∀ xs m Q X, lkWrap1Spec 0 xs m Q X → Func.wp Γ lk_cinfo_mk_ax.body xs m Q X := by
  dsimp [lk_cinfo_mk_ax]; rintro ⟨rt, v, ⟨⟩⟩ m Q X h; unfold Func.wp lk_cinfo_mk_ax_body
  apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkCinfoMkTagSpec]
  rw [ite_eq_right (by decide)]; exact h

theorem lk_cinfo_mk_defn_wp (Γ : Env) (hTag : Γ.Has "lk_cinfo_mk_tag" lkCinfoMkTagSpec) :
    ∀ xs m Q X, lkWrap1Spec 1 xs m Q X → Func.wp Γ lk_cinfo_mk_defn.body xs m Q X := by
  dsimp [lk_cinfo_mk_defn]; rintro ⟨rt, v, ⟨⟩⟩ m Q X h; unfold Func.wp lk_cinfo_mk_defn_body
  apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkCinfoMkTagSpec]
  rw [ite_eq_right (by decide)]; exact h

theorem lk_cinfo_mk_thm_wp (Γ : Env) (hTag : Γ.Has "lk_cinfo_mk_tag" lkCinfoMkTagSpec) :
    ∀ xs m Q X, lkWrap1Spec 2 xs m Q X → Func.wp Γ lk_cinfo_mk_thm.body xs m Q X := by
  dsimp [lk_cinfo_mk_thm]; rintro ⟨rt, v, ⟨⟩⟩ m Q X h; unfold Func.wp lk_cinfo_mk_thm_body
  apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkCinfoMkTagSpec]
  rw [ite_eq_right (by decide)]; exact h

theorem lk_cinfo_mk_opaque_wp (Γ : Env) (hTag : Γ.Has "lk_cinfo_mk_tag" lkCinfoMkTagSpec) :
    ∀ xs m Q X, lkWrap1Spec 3 xs m Q X → Func.wp Γ lk_cinfo_mk_opaque.body xs m Q X := by
  dsimp [lk_cinfo_mk_opaque]; rintro ⟨rt, v, ⟨⟩⟩ m Q X h; unfold Func.wp lk_cinfo_mk_opaque_body
  apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkCinfoMkTagSpec]
  rw [ite_eq_right (by decide)]; exact h

theorem lk_cinfo_mk_quot_wp (Γ : Env) (hTag : Γ.Has "lk_cinfo_mk_tag" lkCinfoMkTagSpec) :
    ∀ xs m Q X, lkWrap1Spec 4 xs m Q X → Func.wp Γ lk_cinfo_mk_quot.body xs m Q X := by
  dsimp [lk_cinfo_mk_quot]; rintro ⟨rt, v, ⟨⟩⟩ m Q X h; unfold Func.wp lk_cinfo_mk_quot_body
  apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkCinfoMkTagSpec]
  rw [ite_eq_right (by decide)]; exact h

theorem lk_cinfo_mk_induct_wp (Γ : Env) (hTag : Γ.Has "lk_cinfo_mk_tag" lkCinfoMkTagSpec) :
    ∀ xs m Q X, lkWrap1Spec 5 xs m Q X → Func.wp Γ lk_cinfo_mk_induct.body xs m Q X := by
  dsimp [lk_cinfo_mk_induct]; rintro ⟨rt, v, ⟨⟩⟩ m Q X h; unfold Func.wp lk_cinfo_mk_induct_body
  apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkCinfoMkTagSpec]
  rw [ite_eq_right (by decide)]; exact h

theorem lk_cinfo_mk_ctor_wp (Γ : Env) (hTag : Γ.Has "lk_cinfo_mk_tag" lkCinfoMkTagSpec) :
    ∀ xs m Q X, lkWrap1Spec 6 xs m Q X → Func.wp Γ lk_cinfo_mk_ctor.body xs m Q X := by
  dsimp [lk_cinfo_mk_ctor]; rintro ⟨rt, v, ⟨⟩⟩ m Q X h; unfold Func.wp lk_cinfo_mk_ctor_body
  apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkCinfoMkTagSpec]
  rw [ite_eq_right (by decide)]; exact h

theorem lk_cinfo_mk_rec_wp (Γ : Env) (hTag : Γ.Has "lk_cinfo_mk_tag" lkCinfoMkTagSpec) :
    ∀ xs m Q X, lkWrap1Spec 7 xs m Q X → Func.wp Γ lk_cinfo_mk_rec.body xs m Q X := by
  dsimp [lk_cinfo_mk_rec]; rintro ⟨rt, v, ⟨⟩⟩ m Q X h; unfold Func.wp lk_cinfo_mk_rec_body
  apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkCinfoMkTagSpec]
  rw [ite_eq_right (by decide)]; exact h

@[expose] def lkCtorDeclMkSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, nm, ty, ()) m Q _ => lkMkCtorSpecCore rt 0 [nm, ty] [] [nm, ty] m Q

theorem lk_ctor_decl_mk_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec) :
    ∀ xs m Q X, lkCtorDeclMkSpec xs m Q X → Func.wp Γ lk_ctor_decl_mk.body xs m Q X := by
  dsimp [lk_ctor_decl_mk]; rintro ⟨rt, nm, ty, ⟨⟩⟩ m Q X ⟨regs, live, rm, R, hm, hOom, hQ⟩
  unfold Func.wp lk_ctor_decl_mk_body
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
  rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
  refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
  rcases hres with ⟨rfl, hoom, hm1⟩ |
      ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, _, _, hp_fit, hnone, hm1⟩
  · sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
      refine lkDecCoreSpec_mono (hOom m1 hoom hm1) fun _ m2 hd2 => ?_
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine lkDecCoreSpec_mono hd2 fun _ m3 hq => ?_
        dsimp only [lkDecChainSpec] at hq; clear hQ; sym => fsteps
  · let rm' : LkRtMeta := { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
    change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 2 0) ⋆ array64 (p + 8#64) [1#64, 1#64] ⋆
      region (p + 24#64) (cap - 24) ⋆ R) m1 at hm1
    rw [array64_unfold2] at hm1
    let FK := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 2 0) ⋆ region (p + 24#64) (cap - 24) ⋆ R
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
      refine ⟨1#64, _, by rw [ctor_slot_addr p 0 8#64 (by decide)]; framecalc using hm1,
        fun m2 hm2 => ?_⟩
      rw [ctor_slot_addr p 0 8#64 (by decide)] at hm2
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
        refine ⟨1#64, _, by rw [ctor_slot_addr p 1 16#64 (by decide)]; framecalc using hm2,
          fun m3 hm3 => ?_⟩
        rw [ctor_slot_addr p 1 16#64 (by decide)] at hm3
        sym => fsteps; tactic =>
          refine ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hnone, ?_⟩
          dsimp only [List.length, array, sep_emp, FK] at hm3 ⊢
          rw [array64_unfold2]; framecalc using hm3

@[expose] def lkIndtypeMkSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, nm, ty, cs, ()) m Q _ =>
    lkMkCtorSpecCore rt 0 [nm, ty, cs] [0#8, 0#8, 0#8, 0#8, 0#8] [nm, ty, cs] m Q

theorem lk_indtype_mk_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU8 : Γ.Has "lk_ctor_set_uint8" lkCtorSetU8Spec) :
    ∀ xs m Q X, lkIndtypeMkSpec xs m Q X → Func.wp Γ lk_indtype_mk.body xs m Q X := by
  dsimp [lk_indtype_mk]; rintro ⟨rt, nm, ty, cs, ⟨⟩⟩ m Q X ⟨regs, live, rm, R, hm, hOom, hQ⟩
  unfold Func.wp lk_indtype_mk_body
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
  rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
  refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
  rcases hres with ⟨rfl, hoom, hm1⟩ |
      ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, _, _, hp_fit, hnone, hm1⟩
  · sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
      refine lkDecCoreSpec_mono (hOom m1 hoom hm1) fun _ m2 hd2 => ?_
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine lkDecCoreSpec_mono hd2 fun _ m3 hd3 => ?_
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
          refine lkDecCoreSpec_mono hd3 fun _ m4 hq => ?_
          dsimp only [lkDecChainSpec] at hq; clear hQ; sym => fsteps
  · let rm' : LkRtMeta := { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
    have hcap40 : 40 ≤ cap := hal_le
    change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 3 5) ⋆ array64 (p + 8#64) [1#64, 1#64, 1#64] ⋆
      region (p + 32#64) (cap - 32) ⋆ R) m1 at hm1
    rw [array64_unfold3] at hm1
    let FB := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 3 5) ⋆
      cell64 (p + 8#64) 1#64 ⋆ cell64 (p + 16#64) 1#64 ⋆ cell64 (p + 24#64) 1#64 ⋆ R
    obtain ⟨o0, hb0⟩ := region_split_byte (m := m1) (p := p + 32#64) (n := cap - 32) (F := FB)
      (by omega) (by omega) (by dsimp only [FB]; framecalc using hm1)
    rw [bv_add_assoc_eq' p 32#64 1#64 33#64 (by decide),
      show cap - 32 - 1 = cap - 33 by omega] at hb0
    obtain ⟨o1, hb1⟩ := region_split_byte (m := m1) (p := p + 33#64) (n := cap - 33)
      (F := cell (t := i8) (p + 32#64) o0 ⋆ FB) (by omega) (by omega) (by framecalc using hb0)
    rw [bv_add_assoc_eq' p 33#64 1#64 34#64 (by decide),
      show cap - 33 - 1 = cap - 34 by omega] at hb1
    obtain ⟨o2, hb2⟩ := region_split_byte (m := m1) (p := p + 34#64) (n := cap - 34)
      (F := cell (t := i8) (p + 32#64) o0 ⋆ cell (t := i8) (p + 33#64) o1 ⋆ FB)
      (by omega) (by omega) (by framecalc using hb1)
    rw [bv_add_assoc_eq' p 34#64 1#64 35#64 (by decide),
      show cap - 34 - 1 = cap - 35 by omega] at hb2
    obtain ⟨o3, hb3⟩ := region_split_byte (m := m1) (p := p + 35#64) (n := cap - 35)
      (F := cell (t := i8) (p + 32#64) o0 ⋆ cell (t := i8) (p + 33#64) o1 ⋆
        cell (t := i8) (p + 34#64) o2 ⋆ FB)
      (by omega) (by omega) (by framecalc using hb2)
    rw [bv_add_assoc_eq' p 35#64 1#64 36#64 (by decide),
      show cap - 35 - 1 = cap - 36 by omega] at hb3
    obtain ⟨o4, hb4⟩ := region_split_byte (m := m1) (p := p + 36#64) (n := cap - 36)
      (F := cell (t := i8) (p + 32#64) o0 ⋆ cell (t := i8) (p + 33#64) o1 ⋆
        cell (t := i8) (p + 34#64) o2 ⋆ cell (t := i8) (p + 35#64) o3 ⋆ FB)
      (by omega) (by omega) (by framecalc using hb3)
    rw [bv_add_assoc_eq' p 36#64 1#64 37#64 (by decide),
      show cap - 36 - 1 = cap - 37 by omega] at hb4
    dsimp only [FB] at hb4
    let FK := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 3 5) ⋆ region (p + 37#64) (cap - 37) ⋆ R
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
      refine ⟨1#64, _, by rw [ctor_slot_addr p 0 8#64 (by decide)]; framecalc using hb4,
        fun m2 hm2 => ?_⟩
      rw [ctor_slot_addr p 0 8#64 (by decide)] at hm2
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
        refine ⟨1#64, _, by rw [ctor_slot_addr p 1 16#64 (by decide)]; framecalc using hm2,
          fun m3 hm3 => ?_⟩
        rw [ctor_slot_addr p 1 16#64 (by decide)] at hm3
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
          refine ⟨1#64, _, by rw [ctor_slot_addr p 2 24#64 (by decide)]; framecalc using hm3,
            fun m4 hm4 => ?_⟩
          rw [ctor_slot_addr p 2 24#64 (by decide)] at hm4
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
            refine ⟨o0, _, by rw [ctor_u8_addr p 24 32#64 (by decide)]; framecalc using hm4,
              fun m5 hm5 => ?_⟩
            rw [ctor_u8_addr p 24 32#64 (by decide)] at hm5
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
              refine ⟨o1, _, by rw [ctor_u8_addr p 25 33#64 (by decide)]; framecalc using hm5,
                fun m6 hm6 => ?_⟩
              rw [ctor_u8_addr p 25 33#64 (by decide)] at hm6
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
                refine ⟨o2, _, by rw [ctor_u8_addr p 26 34#64 (by decide)]; framecalc using hm6,
                  fun m7 hm7 => ?_⟩
                rw [ctor_u8_addr p 26 34#64 (by decide)] at hm7
                sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
                  refine ⟨o3, _, by rw [ctor_u8_addr p 27 35#64 (by decide)]; framecalc using hm7,
                    fun m8 hm8 => ?_⟩
                  rw [ctor_u8_addr p 27 35#64 (by decide)] at hm8
                  sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
                    refine ⟨o4, _, by rw [ctor_u8_addr p 28 36#64 (by decide)]; framecalc using hm8,
                      fun m9 hm9 => ?_⟩
                    rw [ctor_u8_addr p 28 36#64 (by decide)] at hm9
                    sym => fsteps; tactic =>
                      refine ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hnone, ?_⟩
                      dsimp only [List.length, FK] at hm9 ⊢
                      rw [array64_unfold3, array8_unfold5,
                        bv_add_assoc_eq' p 32#64 1#64 33#64 (by decide),
                        bv_add_assoc_eq' p 32#64 2#64 34#64 (by decide),
                        bv_add_assoc_eq' p 32#64 3#64 35#64 (by decide),
                        bv_add_assoc_eq' p 32#64 4#64 36#64 (by decide)]
                      framecalc using hm9

@[expose] def lkIndtypeMkFlagsSpec : Spec [i64, i64, i64, i64, i32] [i64] :=
  fun (rt, nm, ty, cs, flags, ()) m Q _ =>
    lkMkCtorSpecCore rt 0 [nm, ty, cs]
      [ (flags &&& 1#32).setWidth 8
      , ((flags >>> 1#32) &&& 1#32).setWidth 8
      , ((flags >>> 2#32) &&& 1#32).setWidth 8
      , ((flags >>> 3#32) &&& 1#32).setWidth 8
      , ((flags >>> 4#32) &&& 1#32).setWidth 8 ]
      [nm, ty, cs] m Q

theorem lk_indtype_mk_flags_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU8 : Γ.Has "lk_ctor_set_uint8" lkCtorSetU8Spec) :
    ∀ xs m Q X, lkIndtypeMkFlagsSpec xs m Q X → Func.wp Γ lk_indtype_mk_flags.body xs m Q X := by
  dsimp [lk_indtype_mk_flags]
  rintro ⟨rt, nm, ty, cs, flags, ⟨⟩⟩ m Q X ⟨regs, live, rm, R, hm, hOom, hQ⟩
  unfold Func.wp lk_indtype_mk_flags_body
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
  rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
  refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
  rcases hres with ⟨rfl, hoom, hm1⟩ |
      ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, _, _, hp_fit, hnone, hm1⟩
  · sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
      refine lkDecCoreSpec_mono (hOom m1 hoom hm1) fun _ m2 hd2 => ?_
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine lkDecCoreSpec_mono hd2 fun _ m3 hd3 => ?_
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
          refine lkDecCoreSpec_mono hd3 fun _ m4 hq => ?_
          dsimp only [lkDecChainSpec] at hq; clear hQ; sym => fsteps
  · let rm' : LkRtMeta := { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
    have hcap40 : 40 ≤ cap := hal_le
    change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 3 5) ⋆ array64 (p + 8#64) [1#64, 1#64, 1#64] ⋆
      region (p + 32#64) (cap - 32) ⋆ R) m1 at hm1
    rw [array64_unfold3] at hm1
    let FB := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 3 5) ⋆
      cell64 (p + 8#64) 1#64 ⋆ cell64 (p + 16#64) 1#64 ⋆ cell64 (p + 24#64) 1#64 ⋆ R
    obtain ⟨o0, hb0⟩ := region_split_byte (m := m1) (p := p + 32#64) (n := cap - 32) (F := FB)
      (by omega) (by omega) (by dsimp only [FB]; framecalc using hm1)
    rw [bv_add_assoc_eq' p 32#64 1#64 33#64 (by decide),
      show cap - 32 - 1 = cap - 33 by omega] at hb0
    obtain ⟨o1, hb1⟩ := region_split_byte (m := m1) (p := p + 33#64) (n := cap - 33)
      (F := cell (t := i8) (p + 32#64) o0 ⋆ FB) (by omega) (by omega) (by framecalc using hb0)
    rw [bv_add_assoc_eq' p 33#64 1#64 34#64 (by decide),
      show cap - 33 - 1 = cap - 34 by omega] at hb1
    obtain ⟨o2, hb2⟩ := region_split_byte (m := m1) (p := p + 34#64) (n := cap - 34)
      (F := cell (t := i8) (p + 32#64) o0 ⋆ cell (t := i8) (p + 33#64) o1 ⋆ FB)
      (by omega) (by omega) (by framecalc using hb1)
    rw [bv_add_assoc_eq' p 34#64 1#64 35#64 (by decide),
      show cap - 34 - 1 = cap - 35 by omega] at hb2
    obtain ⟨o3, hb3⟩ := region_split_byte (m := m1) (p := p + 35#64) (n := cap - 35)
      (F := cell (t := i8) (p + 32#64) o0 ⋆ cell (t := i8) (p + 33#64) o1 ⋆
        cell (t := i8) (p + 34#64) o2 ⋆ FB)
      (by omega) (by omega) (by framecalc using hb2)
    rw [bv_add_assoc_eq' p 35#64 1#64 36#64 (by decide),
      show cap - 35 - 1 = cap - 36 by omega] at hb3
    obtain ⟨o4, hb4⟩ := region_split_byte (m := m1) (p := p + 36#64) (n := cap - 36)
      (F := cell (t := i8) (p + 32#64) o0 ⋆ cell (t := i8) (p + 33#64) o1 ⋆
        cell (t := i8) (p + 34#64) o2 ⋆ cell (t := i8) (p + 35#64) o3 ⋆ FB)
      (by omega) (by omega) (by framecalc using hb3)
    rw [bv_add_assoc_eq' p 36#64 1#64 37#64 (by decide),
      show cap - 36 - 1 = cap - 37 by omega] at hb4
    dsimp only [FB] at hb4
    let FK := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 3 5) ⋆ region (p + 37#64) (cap - 37) ⋆ R
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
      refine ⟨1#64, _, by rw [ctor_slot_addr p 0 8#64 (by decide)]; framecalc using hb4,
        fun m2 hm2 => ?_⟩
      rw [ctor_slot_addr p 0 8#64 (by decide)] at hm2
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
        refine ⟨1#64, _, by rw [ctor_slot_addr p 1 16#64 (by decide)]; framecalc using hm2,
          fun m3 hm3 => ?_⟩
        rw [ctor_slot_addr p 1 16#64 (by decide)] at hm3
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
          refine ⟨1#64, _, by rw [ctor_slot_addr p 2 24#64 (by decide)]; framecalc using hm3,
            fun m4 hm4 => ?_⟩
          rw [ctor_slot_addr p 2 24#64 (by decide)] at hm4
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
            refine ⟨o0, _, by rw [ctor_u8_addr p 24 32#64 (by decide)]; framecalc using hm4,
              fun m5 hm5 => ?_⟩
            rw [ctor_u8_addr p 24 32#64 (by decide)] at hm5
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
              refine ⟨o1, _, by rw [ctor_u8_addr p 25 33#64 (by decide)]; framecalc using hm5,
                fun m6 hm6 => ?_⟩
              rw [ctor_u8_addr p 25 33#64 (by decide)] at hm6
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
                refine ⟨o2, _, by rw [ctor_u8_addr p 26 34#64 (by decide)]; framecalc using hm6,
                  fun m7 hm7 => ?_⟩
                rw [ctor_u8_addr p 26 34#64 (by decide)] at hm7
                sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
                  refine ⟨o3, _, by rw [ctor_u8_addr p 27 35#64 (by decide)]; framecalc using hm7,
                    fun m8 hm8 => ?_⟩
                  rw [ctor_u8_addr p 27 35#64 (by decide)] at hm8
                  sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
                    refine ⟨o4, _, by rw [ctor_u8_addr p 28 36#64 (by decide)]; framecalc using hm8,
                      fun m9 hm9 => ?_⟩
                    rw [ctor_u8_addr p 28 36#64 (by decide)] at hm9
                    sym => fsteps; tactic =>
                      refine ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hnone, ?_⟩
                      dsimp only [List.length, FK] at hm9 ⊢
                      rw [array64_unfold3, array8_unfold5,
                        bv_add_assoc_eq' p 32#64 1#64 33#64 (by decide),
                        bv_add_assoc_eq' p 32#64 2#64 34#64 (by decide),
                        bv_add_assoc_eq' p 32#64 3#64 35#64 (by decide),
                        bv_add_assoc_eq' p 32#64 4#64 36#64 (by decide)]
                      framecalc using hm9

@[expose] def lkDeclMkWrapSpec : Spec [i64, i32, i64] [i64] :=
  fun (rt, tag, payload, ()) m Q _ =>
    if 5 < tag.toNat ∨ tag = 4#32 then
      lkDecCoreSpec (rt, payload, ()) m (fun _ m' => Q (0#64, ()) m') (fun _ _ _ _ => False)
    else
      lkMkCtorSpecCore rt tag.toNat [payload] [] [payload] m Q

theorem lk_decl_mk_wrap_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec) :
    ∀ xs m Q X, lkDeclMkWrapSpec xs m Q X → Func.wp Γ lk_decl_mk_wrap.body xs m Q X := by
  dsimp [lk_decl_mk_wrap]; rintro ⟨rt, tag, payload, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_decl_mk_wrap_body; dsimp only [lkDeclMkWrapSpec] at hspec
  by_cases hbad : 5 < tag.toNat ∨ tag = 4#32
  · rw [ite_eq_left hbad] at hspec
    rcases hbad with hgt | rfl
    · have hult : (5#32 : BitVec 32).ult tag = true := by simp [BitVec.ult, hgt]
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine lkDecCoreSpec_mono hspec fun _ m' hq => ?_; sym => fsteps
    · sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine lkDecCoreSpec_mono hspec fun _ m' hq => ?_; sym => fsteps
  · rw [ite_eq_right hbad] at hspec
    have ⟨hngt, hne4⟩ := not_or.mp hbad
    have hult : (5#32 : BitVec 32).ult tag = false := by simp [BitVec.ult, hngt]
    rcases hspec with ⟨regs, live, rm, R, hm, hOom, hQ⟩
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
      rw [ite_eq_right (show ¬ (lkMaxCtorTag < tag.toNat ∨
          lkMaxCtorNumObjs < BitVec.toNat (1 : BitVec 32) ∨
          lkMaxCtorScalarsSize < BitVec.toNat (0 : BitVec 32)) by
        unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize
        change ¬ (243 < tag.toNat ∨ 255 < 1 ∨ 1023 < 0); omega)]
      refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
      rcases hres with ⟨rfl, hoom, hm1⟩ |
          ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, _, _, hp_fit, hnone, hm1⟩
      · sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
          refine lkDecCoreSpec_mono (hOom m1 hoom hm1) fun _ m2 hq => ?_
          dsimp only [lkDecChainSpec] at hq; clear hQ; sym => fsteps
      · let rm' : LkRtMeta := { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
        change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
          LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr tag.toNat 1 0) ⋆ array64 (p + 8#64) [1#64] ⋆
          region (p + 16#64) (cap - 16) ⋆ R) m1 at hm1
        simp only [array64, sep_emp] at hm1
        let FK := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
          LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr tag.toNat 1 0) ⋆
          region (p + 16#64) (cap - 16) ⋆ R
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
          refine ⟨1#64, _, by rw [ctor_slot_addr p 0 8#64 (by decide)]; framecalc using hm1,
            fun m2 hm2 => ?_⟩
          rw [ctor_slot_addr p 0 8#64 (by decide)] at hm2
          sym => fsteps; tactic =>
            refine ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hnone, ?_⟩
            dsimp only [List.length, array, array64, sep_emp, FK] at hm2 ⊢
            framecalc using hm2

theorem lk_decl_mk_ax_wp (Γ : Env) (hW : Γ.Has "lk_decl_mk_wrap" lkDeclMkWrapSpec) :
    ∀ xs m Q X, lkWrap1Spec 0 xs m Q X → Func.wp Γ lk_decl_mk_ax.body xs m Q X := by
  dsimp [lk_decl_mk_ax]; rintro ⟨rt, v, ⟨⟩⟩ m Q X h; unfold Func.wp lk_decl_mk_ax_body
  apply wp_call_of_spec; apply hW; dsimp only [vals, Arg.val, lkDeclMkWrapSpec]
  rw [ite_eq_right (by decide)]; exact h

theorem lk_decl_mk_defn_wp (Γ : Env) (hW : Γ.Has "lk_decl_mk_wrap" lkDeclMkWrapSpec) :
    ∀ xs m Q X, lkWrap1Spec 1 xs m Q X → Func.wp Γ lk_decl_mk_defn.body xs m Q X := by
  dsimp [lk_decl_mk_defn]; rintro ⟨rt, v, ⟨⟩⟩ m Q X h; unfold Func.wp lk_decl_mk_defn_body
  apply wp_call_of_spec; apply hW; dsimp only [vals, Arg.val, lkDeclMkWrapSpec]
  rw [ite_eq_right (by decide)]; exact h

theorem lk_decl_mk_thm_wp (Γ : Env) (hW : Γ.Has "lk_decl_mk_wrap" lkDeclMkWrapSpec) :
    ∀ xs m Q X, lkWrap1Spec 2 xs m Q X → Func.wp Γ lk_decl_mk_thm.body xs m Q X := by
  dsimp [lk_decl_mk_thm]; rintro ⟨rt, v, ⟨⟩⟩ m Q X h; unfold Func.wp lk_decl_mk_thm_body
  apply wp_call_of_spec; apply hW; dsimp only [vals, Arg.val, lkDeclMkWrapSpec]
  rw [ite_eq_right (by decide)]; exact h

theorem lk_decl_mk_opaque_wp (Γ : Env) (hW : Γ.Has "lk_decl_mk_wrap" lkDeclMkWrapSpec) :
    ∀ xs m Q X, lkWrap1Spec 3 xs m Q X → Func.wp Γ lk_decl_mk_opaque.body xs m Q X := by
  dsimp [lk_decl_mk_opaque]; rintro ⟨rt, v, ⟨⟩⟩ m Q X h; unfold Func.wp lk_decl_mk_opaque_body
  apply wp_call_of_spec; apply hW; dsimp only [vals, Arg.val, lkDeclMkWrapSpec]
  rw [ite_eq_right (by decide)]; exact h

theorem lk_decl_mk_mutual_defn_wp (Γ : Env) (hW : Γ.Has "lk_decl_mk_wrap" lkDeclMkWrapSpec) :
    ∀ xs m Q X, lkWrap1Spec 5 xs m Q X → Func.wp Γ lk_decl_mk_mutual_defn.body xs m Q X := by
  dsimp [lk_decl_mk_mutual_defn]; rintro ⟨rt, v, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_decl_mk_mutual_defn_body
  apply wp_call_of_spec; apply hW; dsimp only [vals, Arg.val, lkDeclMkWrapSpec]
  rw [ite_eq_right (by decide)]; exact h

@[expose] def lkDeclMkInductSpec : Spec [i64, i64, i64, i64, i32] [i64] :=
  fun (rt, lps, np, tys, isu, ()) m Q _ =>
    lkMkCtorSpecCore rt 6 [lps, np, tys] [if isu ≠ 0#32 then 1#8 else 0#8] [lps, np, tys] m Q

theorem lk_decl_mk_induct_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU8 : Γ.Has "lk_ctor_set_uint8" lkCtorSetU8Spec) :
    ∀ xs m Q X, lkDeclMkInductSpec xs m Q X → Func.wp Γ lk_decl_mk_induct.body xs m Q X := by
  dsimp [lk_decl_mk_induct]
  rintro ⟨rt, lps, np, tys, isu, ⟨⟩⟩ m Q X ⟨regs, live, rm, R, hm, hOom, hQ⟩
  unfold Func.wp lk_decl_mk_induct_body
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
  rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
  refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
  rcases hres with ⟨rfl, hoom, hm1⟩ |
      ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, _, _, hp_fit, hnone, hm1⟩
  · sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
      refine lkDecCoreSpec_mono (hOom m1 hoom hm1) fun _ m2 hd2 => ?_
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine lkDecCoreSpec_mono hd2 fun _ m3 hd3 => ?_
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
          refine lkDecCoreSpec_mono hd3 fun _ m4 hq => ?_
          dsimp only [lkDecChainSpec] at hq; clear hQ; sym => fsteps
  · let rm' : LkRtMeta := { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
    have hcap40 : 40 ≤ cap := hal_le
    change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 6 3 1) ⋆ array64 (p + 8#64) [1#64, 1#64, 1#64] ⋆
      region (p + 32#64) (cap - 32) ⋆ R) m1 at hm1
    rw [array64_unfold3] at hm1
    obtain ⟨old0, hm1b⟩ := region_split_byte (m := m1) (p := p + 32#64) (n := cap - 32)
      (F := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
        LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 6 3 1) ⋆
        cell64 (p + 8#64) 1#64 ⋆ cell64 (p + 16#64) 1#64 ⋆ cell64 (p + 24#64) 1#64 ⋆ R)
      (by omega) (by omega) (by framecalc using hm1)
    rw [bv_add_assoc_eq' p 32#64 1#64 33#64 (by decide),
      show cap - 32 - 1 = cap - 33 by omega] at hm1b
    let FK := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 6 3 1) ⋆ region (p + 33#64) (cap - 33) ⋆ R
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
      refine ⟨1#64, _, by rw [ctor_slot_addr p 0 8#64 (by decide)]; framecalc using hm1b,
        fun m2 hm2 => ?_⟩
      rw [ctor_slot_addr p 0 8#64 (by decide)] at hm2
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
        refine ⟨1#64, _, by rw [ctor_slot_addr p 1 16#64 (by decide)]; framecalc using hm2,
          fun m3 hm3 => ?_⟩
        rw [ctor_slot_addr p 1 16#64 (by decide)] at hm3
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
          refine ⟨1#64, _, by rw [ctor_slot_addr p 2 24#64 (by decide)]; framecalc using hm3,
            fun m4 hm4 => ?_⟩
          rw [ctor_slot_addr p 2 24#64 (by decide)] at hm4
          by_cases hisu : isu = 0#32
          · subst hisu; simp only [not_true_eq_false, ↓reduceIte] at hQ
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
              refine ⟨old0, _, by rw [ctor_u8_addr p 24 32#64 (by decide)]; framecalc using hm4,
                fun m5 hm5 => ?_⟩
              rw [ctor_u8_addr p 24 32#64 (by decide)] at hm5
              sym => fsteps; tactic =>
                refine ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hnone, ?_⟩
                dsimp only [List.length, array, sep_emp, FK] at hm5 ⊢
                rw [array64_unfold3]; framecalc using hm5
          · rw [ite_eq_left hisu] at hQ
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hSetU8; dsimp only [vals, Arg.val, lkCtorSetU8Spec]
              refine ⟨old0, _, by rw [ctor_u8_addr p 24 32#64 (by decide)]; framecalc using hm4,
                fun m5 hm5 => ?_⟩
              rw [ctor_u8_addr p 24 32#64 (by decide)] at hm5
              sym => fsteps; tactic =>
                refine ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hnone, ?_⟩
                dsimp only [List.length, array, sep_emp, FK] at hm5 ⊢
                rw [array64_unfold3]; framecalc using hm5

/-! ## 4. `lk_alloc_string` & `lk_mk_rec_name` WP Proofs -/

@[expose] def lkStrHdr : LeanObjHdr :=
  { rc := 1#32, csSz := 0#16, other := 0#8, tag := 249#8 }

@[expose] def lkAllocStringRegionSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, sz, strCap, utf8Len, ()) m Q _ =>
    if sz = 0#64 ∨ strCap.toNat < sz.toNat ∨ 0x10000000 < strCap.toNat then
      Q (0#64, ()) m
    else
      ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (R : Mem 64 → Prop),
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m ∧
        ∀ p m',
          ((p = 0#64 ∧ MultiMayOom regs (32 + strCap.toNat) ∧
            (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m') ∨
           (∃ (regs' : List RegionEntry) (cap : Nat),
              SameRegionsGeom regs regs' ∧
              p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false ∧
              32 + strCap.toNat ≤ cap ∧ cap = allocCap (32 + strCap.toNat) ∧
              p.toNat + cap ≤ 2 ^ 64 ∧ live p = none ∧
              (MultiHeapInv rt regs' (live.insert p cap) ⋆
               lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
               LeanObjHdr.bytesRep.atPtr p lkStrHdr ⋆
               cell64 (p + 8#64) sz ⋆ cell64 (p + 16#64) strCap ⋆ cell64 (p + 24#64) utf8Len ⋆
               region (p + 32#64) (sz.toNat - 1) ⋆
               cell (t := i8) (p + 32#64 + sz - 1#64) 0#8 ⋆
               region (p + 32#64 + sz) (cap - (32 + sz.toNat)) ⋆ R) m')) →
          Q (p, ()) m'

theorem lk_alloc_string_region_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec) :
    ∀ xs m Q X, lkAllocStringRegionSpec xs m Q X → Func.wp Γ lk_alloc_string.body xs m Q X := by
  dsimp [lk_alloc_string]; rintro ⟨rt, sz, sc, ul, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_alloc_string_body; dsimp only [lkAllocStringRegionSpec] at hspec
  by_cases hbad : sz = 0#64 ∨ sc.toNat < sz.toNat ∨ 0x10000000 < sc.toNat
  · rw [ite_eq_left hbad] at hspec
    rcases hbad with rfl | hgt | hcap
    · sym => fsteps
    · have hult : sc.ult sz = true := by simp [BitVec.ult, hgt]
      by_cases hz : sz = 0#64
      · subst hz; sym => fsteps
      · sym => fsteps
    · have hult : (0x10000000#64 : BitVec 64).ult sc = true := by simp [BitVec.ult, hcap]
      by_cases hz : sz = 0#64
      · subst hz; sym => fsteps
      · by_cases hlt : sc.toNat < sz.toNat
        · have hu2 : sc.ult sz = true := by simp [BitVec.ult, hlt]
          sym => fsteps
        · have hu2 : sc.ult sz = false := by simp [BitVec.ult, hlt]
          sym => fsteps
  · rw [ite_eq_right hbad] at hspec
    have ⟨hsz0, hrest⟩ := not_or.mp hbad
    have ⟨hge, hcaple⟩ := not_or.mp hrest
    have hult1 : sc.ult sz = false := by simp [BitVec.ult, hge]
    have hult2 : (0x10000000#64 : BitVec 64).ult sc = false := by simp [BitVec.ult, hcaple]
    have hszPos : 0 < sz.toNat := by
      cases h : sz.toNat with
      | zero => exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hsz0
      | succ _ => exact Nat.succ_pos _
    rcases hspec with ⟨regs, live, rm, R, hm, hQ⟩
    have htot : (sc + 32#64).toNat = 32 + sc.toNat := by
      rw [BitVec.toNat_add, show (32#64 : BitVec 64).toNat = 32 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
    have htot2 : (32#64 + sc).toNat = 32 + sc.toNat := by
      rw [BitVec.add_comm]; exact htot
    sym => fsteps; ftactic =>
      apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val, c0MheapMallocSpec]
      refine ⟨regs, live, lkRtMetaMem rt rm ⋆ R, sep_cast hm (by ac_rfl),
        fun p m1 hres => ?_⟩
      rcases hres with ⟨rfl, hoom, hm1⟩ |
          ⟨regs', cap, hgeom, hp_ne, hp_al, hcap_le, hcap_ac, hcap16, hcap_al, hp_fit, hnone, hm1⟩
      · change MultiMayOom regs (32#64 + sc).toNat at hoom
        rw [htot2] at hoom
        sym => fsteps; tactic => left; exact ⟨rfl, hoom, sep_cast hm1 (by ac_rfl)⟩
      · change (32#64 + sc).toNat ≤ cap at hcap_le
        change cap = allocCap (32#64 + sc).toNat at hcap_ac
        rw [htot2] at hcap_le hcap_ac
        have hp_ns : isTaggedScalar p = false := by
          unfold isTaggedScalar; simp only [bne_eq_false_iff_eq]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
          change p.toNat % 2 = 0; omega
        have hsp32 : region p cap =
            (region p 8 ⋆ region (p + 8#64) 8 ⋆ region (p + 16#64) 8 ⋆ region (p + 24#64) 8 ⋆
             region (p + 32#64) (sz.toNat - 1) ⋆ region (p + 32#64 + sz - 1#64) 1 ⋆
             region (p + 32#64 + sz) (cap - (32 + sz.toNat))) := by
          rw [region_split_at' (a := 8) (by omega) (by omega),
            region_split_at' (p := p + 8#64) (a := 8) (by omega) (by omega),
            bv_add_assoc_eq' p 8#64 8#64 16#64 (by decide),
            region_split_at' (p := p + 16#64) (a := 8) (by omega) (by omega),
            bv_add_assoc_eq' p 16#64 8#64 24#64 (by decide),
            region_split_at' (p := p + 24#64) (a := 8) (by omega) (by omega),
            bv_add_assoc_eq' p 24#64 8#64 32#64 (by decide),
            show cap - 8 - 8 - 8 - 8 = cap - 32 by omega,
            region_split_at' (p := p + 32#64) (a := sz.toNat - 1) (by omega) (by omega),
            region_split_at' (p := p + 32#64 + BitVec.ofNat 64 (sz.toNat - 1))
              (a := 1) (by omega) (by omega)]
          have h1 : p + 32#64 + BitVec.ofNat 64 (sz.toNat - 1) = p + 32#64 + sz - 1#64 := by
            have hs1 : BitVec.ofNat 64 (sz.toNat - 1) = sz - 1#64 := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_ofNat,
                BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
                show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
            rw [hs1]; simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
          rw [h1, BitVec.sub_add_cancel,
            show cap - 32 - (sz.toNat - 1) - 1 = cap - (32 + sz.toNat) by omega]
          ac_rfl
        rw [hsp32] at hm1
        have hlo : (lkRtMetaMem rt rm) =
            (cell64 (rt + 1552#64) rm.delStack ⋆ cell64 (rt + 1560#64) (BitVec.ofNat 64 rm.delLen) ⋆
             cell64 (rt + 1568#64) (BitVec.ofNat 64 rm.delCap) ⋆
             cell64 (rt + 1576#64) (BitVec.ofNat 64 rm.liveObjs) ⋆
             cell64 (rt + 1584#64) (BitVec.ofNat 64 rm.liveMpzLimbs) ⋆
             cell64 (rt + 1592#64) (BitVec.ofNat 64 rm.oomDrops)) := rfl
        rw [hlo] at hm1
        let Frest := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
          cell64 (rt + 1552#64) rm.delStack ⋆ cell64 (rt + 1560#64) (BitVec.ofNat 64 rm.delLen) ⋆
          cell64 (rt + 1568#64) (BitVec.ofNat 64 rm.delCap) ⋆
          cell64 (rt + 1576#64) (BitVec.ofNat 64 rm.liveObjs) ⋆
          cell64 (rt + 1584#64) (BitVec.ofNat 64 rm.liveMpzLimbs) ⋆
          cell64 (rt + 1592#64) (BitVec.ofNat 64 rm.oomDrops) ⋆
          region (p + 32#64) (sz.toNat - 1) ⋆ region (p + 32#64 + sz) (cap - (32 + sz.toNat)) ⋆ R
        have hord : (region p 8 ⋆ (region (p + 8#64) 8 ⋆ region (p + 16#64) 8 ⋆
            region (p + 24#64) 8 ⋆ region (p + 32#64 + sz - 1#64) 1 ⋆ Frest)) m1 := by
          dsimp only [Frest]; framecalc using hm1
        obtain ⟨w0, ha0⟩ := sep_ex_l.mp (sep_mono (P := region p 8)
          (fun _ hx => region_to_cell_bits (b := 8) hx) hord)
        obtain ⟨w1, ha1⟩ := sep_ex_l.mp (sep_mono (P := region (p + 8#64) 8)
          (fun _ hx => region_to_cell_bits (b := 8) hx)
          (show (region (p + 8#64) 8 ⋆ (cell64 p w0 ⋆ region (p + 16#64) 8 ⋆
            region (p + 24#64) 8 ⋆ region (p + 32#64 + sz - 1#64) 1 ⋆ Frest)) m1 by
            framecalc using ha0))
        obtain ⟨w2, ha2⟩ := sep_ex_l.mp (sep_mono (P := region (p + 16#64) 8)
          (fun _ hx => region_to_cell_bits (b := 8) hx)
          (show (region (p + 16#64) 8 ⋆ (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆
            region (p + 24#64) 8 ⋆ region (p + 32#64 + sz - 1#64) 1 ⋆ Frest)) m1 by
            framecalc using ha1))
        obtain ⟨w3, ha3⟩ := sep_ex_l.mp (sep_mono (P := region (p + 24#64) 8)
          (fun _ hx => region_to_cell_bits (b := 8) hx)
          (show (region (p + 24#64) 8 ⋆ (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆
            cell64 (p + 16#64) w2 ⋆ region (p + 32#64 + sz - 1#64) 1 ⋆ Frest)) m1 by
            framecalc using ha2))
        obtain ⟨b0, ha4⟩ := sep_ex_l.mp (sep_mono (P := region (p + 32#64 + sz - 1#64) 1)
          (fun _ hx => region_to_cell_bits (b := 1) hx)
          (show (region (p + 32#64 + sz - 1#64) 1 ⋆ (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆
            cell64 (p + 16#64) w2 ⋆ cell64 (p + 24#64) w3 ⋆ Frest)) m1 by
            framecalc using ha3))
        dsimp only [Frest] at ha4
        clear hm1 hord ha0 ha1 ha2 ha3
        have hhdr : (1#64 ||| ((249#64 : BitVec 64) <<< 56#64)) = lkStrHdr.toWord := by decide
        have hstr : LeanObjHdr.bytesRep.atPtr p lkStrHdr =
            cell64 p (1#64 ||| ((249#64 : BitVec 64) <<< 56#64)) := by rw [hhdr]; rfl
        have hlive : BitVec.ofNat 64 (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat =
            BitVec.ofNat 64 rm.liveObjs + 1#64 := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)]
        sym => fsteps; tactic =>
          rename_i hm2
          right; refine ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hcap_le, hcap_ac,
            by omega, hnone, ?_⟩
          unfold lkRtMetaMem; rw [hstr, hlive]; framecalc using hm2

@[expose] def lkMkRecNameSpec : Spec [i64, i64] [i64] :=
  fun (rt, declName, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (R : Mem 64 → Prop),
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m ∧
      (∀ m1, MultiMayOom regs 36 →
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m1 → Q (0#64, ()) m1) ∧
      (∀ s m1,
        (∃ (regs1 : List RegionEntry) (cap1 : Nat),
          SameRegionsGeom regs regs1 ∧ s ≠ 0#64 ∧ s.toNat % 16 = 0 ∧
          isTaggedScalar s = false ∧ 36 ≤ cap1 ∧ cap1 = allocCap 36 ∧ live s = none ∧
          (MultiHeapInv rt regs1 (live.insert s cap1) ⋆
           lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
           LeanObjHdr.bytesRep.atPtr s lkStrHdr ⋆
           cell64 (s + 8#64) 4#64 ⋆ cell64 (s + 16#64) 4#64 ⋆ cell64 (s + 24#64) 3#64 ⋆
           bytes (s + 32#64) [114, 101, 99, 0] ⋆
           region (s + 36#64) (cap1 - 36) ⋆ R) m1) →
        lkIncSpec (declName, ()) m1
          (fun () m2 => lkNameMkStrSpec (rt, declName, s, ()) m2 Q (fun _ _ _ _ => False))
          (fun _ _ _ _ => False))

theorem lk_mk_rec_name_wp (Γ : Env)
    (hAllocStr : Γ.Has "lk_alloc_string" lkAllocStringRegionSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hMkStr : Γ.Has "lk_name_mk_str" lkNameMkStrSpec) :
    ∀ xs m Q X, lkMkRecNameSpec xs m Q X → Func.wp Γ lk_mk_rec_name.body xs m Q X := by
  dsimp [lk_mk_rec_name]; rintro ⟨rt, dn, ⟨⟩⟩ m Q X ⟨regs, live, rm, R, hm, hOom, hCont⟩
  unfold Func.wp lk_mk_rec_name_body
  apply wp_call_of_spec; apply hAllocStr; dsimp only [vals, Arg.val, lkAllocStringRegionSpec]
  rw [ite_eq_right (by decide)]
  refine ⟨regs, live, rm, R, hm, fun s m1 hres => ?_⟩
  rcases hres with ⟨rfl, hoom, hm1⟩ |
      ⟨regs1, cap1, hgeom, hs_ne, hs_al, hs_ns, h36, hcap_ac, hs_fit, hnone, hm1⟩
  · have hq := hOom m1 hoom hm1; clear hOom hCont; sym => fsteps
  · change 36 ≤ cap1 at h36
    change cap1 = allocCap 36 at hcap_ac
    change (MultiHeapInv rt regs1 (live.insert s cap1) ⋆
      lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
      LeanObjHdr.bytesRep.atPtr s lkStrHdr ⋆
      cell64 (s + 8#64) 4#64 ⋆ cell64 (s + 16#64) 4#64 ⋆ cell64 (s + 24#64) 3#64 ⋆
      region (s + 32#64) 3 ⋆ cell (t := i8) (s + 32#64 + 4#64 - 1#64) 0#8 ⋆
      region (s + 32#64 + 4#64) (cap1 - 36) ⋆ R) m1 at hm1
    have h35 : s + 32#64 + 4#64 - 1#64 = s + 35#64 :=
      bv64_add_sub1 s 32#64 4#64 35#64 (by decide)
    have h36a : s + 32#64 + 4#64 = s + 36#64 := bv_add_assoc_eq' s 32#64 4#64 36#64 (by decide)
    rw [h35, h36a] at hm1
    let FS := MultiHeapInv rt regs1 (live.insert s cap1) ⋆
      lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
      LeanObjHdr.bytesRep.atPtr s lkStrHdr ⋆
      cell64 (s + 8#64) 4#64 ⋆ cell64 (s + 16#64) 4#64 ⋆ cell64 (s + 24#64) 3#64 ⋆
      cell (t := i8) (s + 35#64) 0#8 ⋆ region (s + 36#64) (cap1 - 36) ⋆ R
    obtain ⟨b0, h1⟩ := region_split_byte (m := m1) (p := s + 32#64) (n := 3) (F := FS)
      (by decide) (by decide) (by dsimp only [FS]; framecalc using hm1)
    rw [bv_add_assoc_eq' s 32#64 1#64 33#64 (by decide)] at h1
    obtain ⟨b1, h2⟩ := region_split_byte (m := m1) (p := s + 33#64) (n := 2)
      (F := cell (t := i8) (s + 32#64) b0 ⋆ FS) (by decide) (by decide) (by framecalc using h1)
    rw [bv_add_assoc_eq' s 33#64 1#64 34#64 (by decide)] at h2
    obtain ⟨b2, h3⟩ := region_split_byte (m := m1) (p := s + 34#64) (n := 1)
      (F := cell (t := i8) (s + 32#64) b0 ⋆ cell (t := i8) (s + 33#64) b1 ⋆ FS)
      (by decide) (by decide) (by framecalc using h2)
    rw [show (1 - 1 : Nat) = 0 from rfl, region_zero, sep_emp] at h3
    dsimp only [FS] at h3
    clear hm1 h1 h2
    sym => fsteps; ftactic =>
      rename_i m2 hm2
      have hrec : bytes (s + 32#64) [114, 101, 99, 0] =
          (cell (t := i8) (s + 32#64) 114#8 ⋆ cell (t := i8) (s + 33#64) 101#8 ⋆
           cell (t := i8) (s + 34#64) 99#8 ⋆ cell (t := i8) (s + 35#64) 0#8) := by
        rw [cell_i8_eq_bytes_const _ 114#8 114 (by decide),
          cell_i8_eq_bytes_const _ 101#8 101 (by decide),
          cell_i8_eq_bytes_const _ 99#8 99 (by decide),
          cell_i8_eq_bytes_const _ 0#8 0 (by decide)]
        have e1 := eq_append_At (s + 32#64) [114] [101, 99, 0] (by decide)
        have e2 := eq_append_At (s + 33#64) [101] [99, 0] (by decide)
        have e3 := eq_append_At (s + 34#64) [99] [0] (by decide)
        simp only [List.length_singleton] at e1 e2 e3
        rw [bv_add_assoc_eq' s 32#64 1#64 33#64 (by decide)] at e1
        rw [bv_add_assoc_eq' s 33#64 1#64 34#64 (by decide)] at e2
        rw [bv_add_assoc_eq' s 34#64 1#64 35#64 (by decide)] at e3
        unfold bytes
        rw [show ([114, 101, 99, 0] : List UInt8) = [114] ++ [101, 99, 0] from rfl, e1,
          show ([101, 99, 0] : List UInt8) = [101] ++ [99, 0] from rfl, e2,
          show ([99, 0] : List UInt8) = [99] ++ [0] from rfl, e3]
        ac_rfl
      have hinc_spec := hCont s m2 ⟨regs1, cap1, hgeom, hs_ne, hs_al, hs_ns, h36, hcap_ac, hnone,
        by rw [hrec]; framecalc using hm2⟩
      apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
      refine lk_inc_spec_mono hinc_spec fun m3 hmk => ?_
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hMkStr; dsimp only [vals, Arg.val]; exact hmk

end

end LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclCtors
