/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
public import LeanQbe.T.Examples.LeanKernel.Core.Name
public import LeanQbe.T.Examples.LeanKernel.Core.Level
public import LeanQbe.T.Examples.LeanKernel.Core.Expr
public import LeanQbe.T.Examples.LeanKernel.Core.Replace
public import LeanQbe.T.Examples.LeanKernel.Core.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsData
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsExpr
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import Kraken.Separation

/-!
# FrameCalc WP Proofs: `Replace` Cache Mutators, New Updaters, & `Expr` Helpers

Closes **100% of `Core/Replace.lean`** (`lk_rep_cache_grow`, `lk_rep_cache_insert`,
`lk_rep_cache_destroy`, `lk_expr_update_sort`, `lk_expr_update_const`,
`lk_expr_update_binding_bi`) and `Core/Expr.lean` helpers (`lk_lit_eq`, `lk_expr_is_atomic`,
`lk_expr_get_app_fn`, `lk_expr_get_app_num_args`).
All proofs are `Γ`-parametric, `XPost := False`, `<= std3`, `0` `sorry`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.Replace
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExpr
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
open scoped LeanQbe.T.FC

public section

/-! ## 1. Field Offset Helpers -/

private theorem bv64_add_off0 (p : BitVec 64) :
    p + 8#64 + ((0 : BitVec 32).setWidth 64 <<< 3) = p + 8#64 := by
  change p + 8#64 + 0#64 = p + 8#64; rw [BitVec.add_zero]

private theorem bv64_add_off1 (p : BitVec 64) :
    p + 8#64 + ((1 : BitVec 32).setWidth 64 <<< 3) = p + 16#64 := by
  rw [BitVec.add_assoc]; rfl

private theorem bv64_add_off2 (p : BitVec 64) :
    p + 8#64 + ((2 : BitVec 32).setWidth 64 <<< 3) = p + 24#64 := by
  rw [BitVec.add_assoc]; rfl

/-! ## 2. New `Core/Replace.lean` Pointer-Sharing Updaters (`sort`, `const`, `binding_bi`) -/

@[expose] def lkExprUpdateSortSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, orig, nu, ()) m Q X =>
    ∃ (ou : BitVec 64) (F : Mem 64 → Prop),
      (cell64 (orig + 8#64) ou ⋆ F) m ∧
      if nu = ou then
        lkDecCoreSpec (rt, nu, ()) m
          (fun _ m1 =>
            lkIncSpec (orig, ()) m1 (fun _ m2 => Q (orig, ()) m2) (fun _ _ _ _ => False))
          (fun _ _ _ _ => False)
      else
        lkExprMkSortSpec (rt, nu, ()) m Q X

theorem lk_expr_update_sort_wp (Γ : Env)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hMkSort : Γ.Has "lk_expr_mk_sort" lkExprMkSortSpec) :
    ∀ xs m Q X, lkExprUpdateSortSpec xs m Q X →
      Func.wp Γ lk_expr_update_sort.body xs m Q X := by
  dsimp [lk_expr_update_sort]; rintro ⟨rt, orig, nu, ⟨⟩⟩ m Q X ⟨ou, F, hm, hbr⟩
  unfold Func.wp lk_expr_update_sort_body
  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
  refine ⟨ou, F, by rw [bv64_add_off0]; exact hm, ?_⟩
  by_cases he : nu = ou
  · rw [ite_eq_left he] at hbr
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine lkDecCoreSpec_mono hbr (fun _ m1 h1 => ?_)
        apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
        refine lkIncSpec_mono h1 (fun _ m2 h2 => ?_)
        sym => fsteps
  · rw [ite_eq_right he] at hbr
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hMkSort; dsimp only [vals, Arg.val]; exact hbr

@[expose] def lkExprUpdateConstSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, orig, nus, ()) m Q X =>
    ∃ (nm ous : BitVec 64) (F : Mem 64 → Prop),
      (cell64 (orig + 8#64) nm ⋆ cell64 (orig + 16#64) ous ⋆ F) m ∧
      if nus = ous then
        lkDecCoreSpec (rt, nus, ()) m
          (fun _ m1 =>
            lkIncSpec (orig, ()) m1 (fun _ m2 => Q (orig, ()) m2) (fun _ _ _ _ => False))
          (fun _ _ _ _ => False)
      else
        lkIncSpec (nm, ()) m
          (fun _ m1 => lkExprMkConstSpec (rt, nm, nus, ()) m1 Q X)
          (fun _ _ _ _ => False)

theorem lk_expr_update_const_wp (Γ : Env)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hMkConst : Γ.Has "lk_expr_mk_const" lkExprMkConstSpec) :
    ∀ xs m Q X, lkExprUpdateConstSpec xs m Q X →
      Func.wp Γ lk_expr_update_const.body xs m Q X := by
  dsimp [lk_expr_update_const]; rintro ⟨rt, orig, nus, ⟨⟩⟩ m Q X ⟨nm, ous, F, hm, hbr⟩
  unfold Func.wp lk_expr_update_const_body
  have hc0 : (cell64 (orig + 8#64) nm ⋆ (cell64 (orig + 16#64) ous ⋆ F)) m := by
    framecalc using hm
  have hc1 : (cell64 (orig + 16#64) ous ⋆ (cell64 (orig + 8#64) nm ⋆ F)) m := by
    framecalc using hm
  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
  refine ⟨ous, cell64 (orig + 8#64) nm ⋆ F, by rw [bv64_add_off1]; exact hc1, ?_⟩
  by_cases he : nus = ous
  · rw [ite_eq_left he] at hbr
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine lkDecCoreSpec_mono hbr (fun _ m1 h1 => ?_)
        apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
        refine lkIncSpec_mono h1 (fun _ m2 h2 => ?_)
        sym => fsteps
  · rw [ite_eq_right he] at hbr
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
        refine ⟨nm, cell64 (orig + 16#64) ous ⋆ F, by rw [bv64_add_off0]; exact hc0, ?_⟩
        apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
        refine lkIncSpec_mono hbr (fun _ m1 h1 => ?_)
        apply wp_call_of_spec; apply hMkConst; dsimp only [vals, Arg.val]; exact h1

@[expose] def lkExprUpdateBindingBiSpec : Spec [i64, i64, i64, i64, i32] [i64] :=
  fun (rt, orig, nty, nbody, bi, ()) m Q X =>
    isTaggedScalar orig = false ∧
    ∃ (hdr : LeanObjHdr) (obi8 : BitVec 8) (nm oty obody : BitVec 64) (F : Mem 64 → Prop),
      (hdr.tag = 6#8 ∨ hdr.tag = 7#8) ∧
      (LeanObjHdr.bytesRep.atPtr orig hdr ⋆ cell (t := i8) (orig + 40#64) obi8 ⋆
       cell64 (orig + 8#64) nm ⋆ cell64 (orig + 16#64) oty ⋆ cell64 (orig + 24#64) obody ⋆ F) m ∧
      let nbi := bi &&& 3#32
      if nty = oty ∧ nbody = obody ∧ nbi = obi8.setWidth 32 then
        lkDecCoreSpec (rt, nty, ()) m
          (fun _ m1 =>
            lkDecCoreSpec (rt, nbody, ()) m1
              (fun _ m2 =>
                lkIncSpec (orig, ()) m2 (fun _ m3 => Q (orig, ()) m3) (fun _ _ _ _ => False))
              (fun _ _ _ _ => False))
          (fun _ _ _ _ => False)
      else
        lkIncSpec (nm, ()) m
          (fun _ m1 =>
            lkObjTagSpec (orig, ()) m1
              (fun (tag, ()) m2 =>
                if tag = 7#32 then
                  lkExprMkBinderSpec 7 31#32 (rt, nm, nty, nbody, nbi, ()) m2 Q X
                else
                  lkExprMkBinderSpec 6 29#32 (rt, nm, nty, nbody, nbi, ()) m2 Q X)
              (fun _ _ _ _ => False))
          (fun _ _ _ _ => False)

private theorem lkObjTagSpec_mono {o : BitVec 64} {m : Mem 64}
    {Q1 Q2 : Tup Val [i32] → Mem 64 → Prop} {X1 X2}
    (h : lkObjTagSpec (o, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkObjTagSpec (o, ()) m Q2 X2 := by
  dsimp only [lkObjTagSpec] at h ⊢
  by_cases hsc : isTaggedScalar o = true
  · rw [ite_eq_left hsc] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right hsc] at h ⊢
    rcases h with ⟨hdr, R, hm, hQ⟩; exact ⟨hdr, R, hm, himp _ _ hQ⟩

theorem lk_expr_update_binding_bi_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hBI : Γ.Has "lk_expr_binder_info" lkExprBinderInfoSpec)
    (hMkLam : Γ.Has "lk_expr_mk_lam" (lkExprMkBinderSpec 6 29#32))
    (hMkFor : Γ.Has "lk_expr_mk_forall" (lkExprMkBinderSpec 7 31#32)) :
    ∀ xs m Q X, lkExprUpdateBindingBiSpec xs m Q X →
      Func.wp Γ lk_expr_update_binding_bi.body xs m Q X := by
  dsimp [lk_expr_update_binding_bi]
  rintro ⟨rt, orig, nty, nbody, bi, ⟨⟩⟩ m Q X ⟨hns, hdr, obi8, nm, oty, obody, F, htag, hm, hbr⟩
  unfold Func.wp lk_expr_update_binding_bi_body
  let nbi := bi &&& 3#32
  have hc0 : (cell64 (orig + 8#64) nm ⋆ (LeanObjHdr.bytesRep.atPtr orig hdr ⋆
      cell (t := i8) (orig + 40#64) obi8 ⋆ cell64 (orig + 16#64) oty ⋆
      cell64 (orig + 24#64) obody ⋆ F)) m := by framecalc using hm
  have hc1 : (cell64 (orig + 16#64) oty ⋆ (LeanObjHdr.bytesRep.atPtr orig hdr ⋆
      cell (t := i8) (orig + 40#64) obi8 ⋆ cell64 (orig + 8#64) nm ⋆
      cell64 (orig + 24#64) obody ⋆ F)) m := by framecalc using hm
  have hc2 : (cell64 (orig + 24#64) obody ⋆ (LeanObjHdr.bytesRep.atPtr orig hdr ⋆
      cell (t := i8) (orig + 40#64) obi8 ⋆ cell64 (orig + 8#64) nm ⋆
      cell64 (orig + 16#64) oty ⋆ F)) m := by framecalc using hm
  have hbiMem : (LeanObjHdr.bytesRep.atPtr orig hdr ⋆ cell (t := i8) (orig + 40#64) obi8 ⋆
      (cell64 (orig + 8#64) nm ⋆ cell64 (orig + 16#64) oty ⋆
       cell64 (orig + 24#64) obody ⋆ F)) m := by framecalc using hm
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_state0 (α := Unit)
        (fun _ m1 => m = m1 ∧ ¬(nty = oty ∧ nbody = obody ∧ nbi = obi8.setWidth 32)) ?_ ?_
      · rintro _J _ _ ⟨rfl, hne⟩
        dsimp only [Blocks.get]
        rw [ite_eq_right hne] at hbr
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
        refine ⟨nm, _, by rw [bv64_add_off0]; exact hc0, ?_⟩
        apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
        refine lkIncSpec_mono hbr (fun _ m1 h1 => ?_)
        apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
        refine lkObjTagSpec_mono h1 (fun (tag, ()) m2 h2 => ?_)
        dsimp only at h2
        by_cases h7 : tag = 7#32
        · rw [ite_eq_left h7] at h2
          sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_call_of_spec; apply hMkFor; dsimp only [vals, Arg.val]; exact h2
        · rw [ite_eq_right h7] at h2
          sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_call_of_spec; apply hMkLam; dsimp only [vals, Arg.val]; exact h2
      · intro J hJ
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
        refine ⟨oty, _, by rw [bv64_add_off1]; exact hc1, ?_⟩
        apply FC.Head.head_wp_cmp_eq rfl rfl
        by_cases ht : nty = oty
        · have htt : (nty == oty) = true := beq_iff_eq.mpr ht
          refine ⟨fun _ => ?_, fun hff => absurd (htt.symm.trans hff) (by decide)⟩
          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
          refine ⟨obody, _, by rw [bv64_add_off2]; exact hc2, ?_⟩
          apply FC.Head.head_wp_cmp_eq rfl rfl
          by_cases hb : nbody = obody
          · have hbt : (nbody == obody) = true := beq_iff_eq.mpr hb
            refine ⟨fun _ => ?_, fun hbf => absurd (hbt.symm.trans hbf) (by decide)⟩
            apply wp_call_of_spec; apply hBI; dsimp only [vals, Arg.val, lkExprBinderInfoSpec]
            refine ⟨hns, hdr,
              cell64 (orig + 8#64) nm ⋆ cell64 (orig + 16#64) oty ⋆
                cell64 (orig + 24#64) obody ⋆ F, ?_⟩
            rw [ite_eq_left htag]
            refine ⟨obi8, hbiMem, ?_⟩
            apply FC.Head.head_wp_cmp_eq rfl rfl
            by_cases hbieq : nbi = obi8.setWidth 32
            · have hbit : (nbi == obi8.setWidth 32) = true := beq_iff_eq.mpr hbieq
              refine ⟨fun _ => ?_, fun hbf => absurd (hbit.symm.trans hbf) (by decide)⟩
              rw [ite_eq_left ⟨ht, hb, hbieq⟩] at hbr
              apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
              refine lkDecCoreSpec_mono hbr (fun _ m1 h1 => ?_)
              apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
              refine lkDecCoreSpec_mono h1 (fun _ m2 h2 => ?_)
              apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
              refine lkIncSpec_mono h2 (fun _ m3 h3 => ?_)
              exact h3
            · have hbif : (nbi == obi8.setWidth 32) = false := beq_false_of_ne hbieq
              refine ⟨fun hbit => absurd (hbit.symm.trans hbif) (by decide), fun _ => ?_⟩
              exact hJ () m ⟨rfl, fun h => hbieq h.2.2⟩
          · have hbf : (nbody == obody) = false := beq_false_of_ne hb
            refine ⟨fun hbt => absurd (hbt.symm.trans hbf) (by decide), fun _ => ?_⟩
            exact hJ () m ⟨rfl, fun h => hb h.2.1⟩
        · have htf : (nty == oty) = false := beq_false_of_ne ht
          refine ⟨fun htt => absurd (htt.symm.trans htf) (by decide), fun _ => ?_⟩
          exact hJ () m ⟨rfl, fun h => ht h.1⟩

/-! ## 3. `Core/Replace.lean` Cache Mutators (`destroy`, `grow`, `insert`) -/

private theorem lkRepEntry_to_region24 {p : BitVec 64} {e : LkRepEntryVal} {F : Mem 64 → Prop}
    {m : Mem 64} (hm : (e.atPtr p ⋆ F) m) : (region p 24 ⋆ F) m := by
  have hsp : region p 24 =
      (region p 8 ⋆ region (p + 8#64) 4 ⋆ region (p + 12#64) 4 ⋆ region (p + 16#64) 8) := by
    have h1 := region_split_at (p := p) (a := 8) (b := 24) (by decide) (by decide)
    have h2 := region_split_at (p := p + 8#64) (a := 4) (b := 16) (by decide) (by decide)
    have h3 := region_split_at (p := p + 12#64) (a := 4) (b := 12) (by decide) (by decide)
    have ha12 : p + 8#64 + BitVec.ofNat 64 4 = p + 12#64 := by rw [BitVec.add_assoc]; rfl
    have ha16 : p + 12#64 + BitVec.ofNat 64 4 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha12] at h2; rw [ha16] at h3
    rw [h1, show (24 - 8 : Nat) = 16 from rfl, h2, show (16 - 4 : Nat) = 12 from rfl, h3,
      show (12 - 4 : Nat) = 8 from rfl]
    ac_rfl
  unfold LkRepEntryVal.atPtr at hm
  change (cell (t := i64) p e.key ⋆ cell (t := i32) (p + 8#64) e.offset ⋆
    cell (t := i32) (p + 12#64) e.pad ⋆ cell (t := i64) (p + 16#64) e.val ⋆ F) m at hm
  rw [hsp]
  have hm0 : (cell (t := i64) p e.key ⋆
      (cell (t := i32) (p + 8#64) e.offset ⋆ cell (t := i32) (p + 12#64) e.pad ⋆
       cell (t := i64) (p + 16#64) e.val ⋆ F)) m := by sep_ac hm
  have hm1 := sep_mono (P' := region p 8) (fun _ hx => cell_to_region hx) hm0
  have hm2 := sep_mono (P' := region (p + 8#64) 4) (fun _ hx => cell_to_region hx)
    (by sep_ac hm1 : (cell (t := i32) (p + 8#64) e.offset ⋆
      (region p 8 ⋆ cell (t := i32) (p + 12#64) e.pad ⋆
       cell (t := i64) (p + 16#64) e.val ⋆ F)) m)
  have hm3 := sep_mono (P' := region (p + 12#64) 4) (fun _ hx => cell_to_region hx)
    (by sep_ac hm2 : (cell (t := i32) (p + 12#64) e.pad ⋆
      (region p 8 ⋆ region (p + 8#64) 4 ⋆ cell (t := i64) (p + 16#64) e.val ⋆ F)) m)
  have hm4 := sep_mono (P' := region (p + 16#64) 8) (fun _ hx => cell_to_region hx)
    (by sep_ac hm3 : (cell (t := i64) (p + 16#64) e.val ⋆
      (region p 8 ⋆ region (p + 8#64) 4 ⋆ region (p + 12#64) 4 ⋆ F)) m)
  sep_ac hm4

private theorem region24_to_entry_local {p : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 24 ⋆ F) m) :
    ∃ (e0 : LkRepEntryVal), (e0.atPtr p ⋆ F) m := by
  have hsp : region p 24 =
      (region p 8 ⋆ region (p + 8#64) 4 ⋆ region (p + 12#64) 4 ⋆ region (p + 16#64) 8) := by
    have h1 := region_split_at (p := p) (a := 8) (b := 24) (by decide) (by decide)
    have h2 := region_split_at (p := p + 8#64) (a := 4) (b := 16) (by decide) (by decide)
    have h3 := region_split_at (p := p + 12#64) (a := 4) (b := 12) (by decide) (by decide)
    have ha12 : p + 8#64 + BitVec.ofNat 64 4 = p + 12#64 := by rw [BitVec.add_assoc]; rfl
    have ha16 : p + 12#64 + BitVec.ofNat 64 4 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha12] at h2; rw [ha16] at h3
    rw [h1, show (24 - 8 : Nat) = 16 from rfl, h2, show (16 - 4 : Nat) = 12 from rfl, h3,
      show (12 - 4 : Nat) = 8 from rfl]
    ac_rfl
  rw [hsp] at hm
  obtain ⟨k, hm1⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx)
    (by sep_ac hm : (region p 8 ⋆
      (region (p + 8#64) 4 ⋆ region (p + 12#64) 4 ⋆ region (p + 16#64) 8 ⋆ F)) m))
  change (cell64 p k ⋆ _) m at hm1
  obtain ⟨o, hm2⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 4) hx)
    (by sep_ac hm1 : (region (p + 8#64) 4 ⋆
      (cell64 p k ⋆ region (p + 12#64) 4 ⋆ region (p + 16#64) 8 ⋆ F)) m))
  change (cell (t := i32) (p + 8#64) o ⋆ _) m at hm2
  obtain ⟨pd, hm3⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 4) hx)
    (by sep_ac hm2 : (region (p + 12#64) 4 ⋆
      (cell64 p k ⋆ cell (t := i32) (p + 8#64) o ⋆ region (p + 16#64) 8 ⋆ F)) m))
  change (cell (t := i32) (p + 12#64) pd ⋆ _) m at hm3
  obtain ⟨v, hm4⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx)
    (by sep_ac hm3 : (region (p + 16#64) 8 ⋆
      (cell64 p k ⋆ cell (t := i32) (p + 8#64) o ⋆ cell (t := i32) (p + 12#64) pd ⋆ F)) m))
  change (cell64 (p + 16#64) v ⋆ _) m at hm4
  exact ⟨⟨k, o, pd, v⟩, by unfold LkRepEntryVal.atPtr; sep_ac hm4⟩

private theorem lkRepEntriesMem_append_local (base : BitVec 64) (xs ys : List LkRepEntryVal) :
    lkRepEntriesMem base (xs ++ ys) =
      (lkRepEntriesMem base xs ⋆ lkRepEntriesMem (base + BitVec.ofNat 64 (xs.length * 24)) ys) := by
  induction xs generalizing base with
  | nil =>
    simp only [List.nil_append, lkRepEntriesMem, List.length_nil, Nat.zero_mul]
    rw [BitVec.add_zero, sep_comm, sep_emp]
  | cons x xs ih =>
    simp only [List.cons_append, lkRepEntriesMem, List.length_cons]
    rw [ih (base + 24#64), addr_off_add, show 24 + xs.length * 24 = (xs.length + 1) * 24 by omega]
    ac_rfl

/-- Cleared entry after `lk_rep_cache_destroy` drops a live slot. -/
@[expose] def lkRepClearEntry (e : LkRepEntryVal) : LkRepEntryVal :=
  if e.key = 0#64 then e else ⟨0#64, e.offset, e.pad, 1#64⟩

/-- Framed continuation specification for `lk_rep_cache_destroy`'s slot-decrementing loop:
decrements every non-zero entry's `val` via `lk_dec` while preserving the entries array and cache
header in memory across each call. -/
@[expose] def lkRepDestroySlotsSpec (rt es : BitVec 64) (Fc : Mem 64 → Prop) :
    List LkRepEntryVal → List LkRepEntryVal → Mem 64 → (Mem 64 → Prop) → Prop
  | _, [], m, Q => Q m
  | pref, ent :: rest, m, Q =>
    if ent.key = 0#64 then
      lkRepDestroySlotsSpec rt es Fc (pref ++ [ent]) rest m Q
    else
      lkDecCoreSpec (rt, ent.val, ()) m
        (fun _ m1 =>
          ∃ F1 : Mem 64 → Prop,
            (lkRepEntriesMem es (pref ++ ent :: rest) ⋆ Fc ⋆ F1) m1 ∧
            ∀ m2,
              (lkRepEntriesMem es (pref ++ ⟨0#64, ent.offset, ent.pad, 1#64⟩ :: rest) ⋆
                Fc ⋆ F1) m2 →
              lkRepDestroySlotsSpec rt es Fc
                (pref ++ [⟨0#64, ent.offset, ent.pad, 1#64⟩]) rest m2 Q)
        (fun _ _ _ _ => False)

/-- Full WP specification of `lk_rep_cache_destroy(rt, c)` covering BOTH inline 16-slot mode
(`es == c`) AND heap-spilled mode (`es != c`, calling `c0_mheap_free`) plus `es == 0`! -/
@[expose] def lkRepCacheDestroySpec : Spec [i64, i64] [] :=
  fun (rt, c, ()) m Q _ =>
    ∃ (es mask len : BitVec 64) (R : Mem 64 → Prop),
      let Fc := cell64 (c + 384#64) es ⋆ cell64 (c + 392#64) mask ⋆ cell64 (c + 400#64) len
      if es = 0#64 then
        (Fc ⋆ R) m ∧
        ∀ m',
          (cell64 (c + 384#64) c ⋆ cell64 (c + 392#64) 15#64 ⋆ cell64 (c + 400#64) 0#64 ⋆ R) m' →
          Q () m'
      else
        ∃ (slots : List LkRepEntryVal),
          mask.toNat + 1 = slots.length ∧
          slots.length * 24 < 2 ^ 64 ∧
          (lkRepEntriesMem es slots ⋆ Fc ⋆ R) m ∧
          lkRepDestroySlotsSpec rt es Fc [] slots m (fun m1 =>
            if es = c then
              ∃ R1 : Mem 64 → Prop,
                (Fc ⋆ R1) m1 ∧
                ∀ m',
                  (cell64 (c + 384#64) c ⋆ cell64 (c + 392#64) 15#64 ⋆
                   cell64 (c + 400#64) 0#64 ⋆ R1) m' →
                  Q () m'
            else
              c0MheapFreeSpec (rt, es, ()) m1
                (fun _ m2 =>
                  ∃ R2 : Mem 64 → Prop,
                    (Fc ⋆ R2) m2 ∧
                    ∀ m',
                      (cell64 (c + 384#64) c ⋆ cell64 (c + 392#64) 15#64 ⋆
                       cell64 (c + 400#64) 0#64 ⋆ R2) m' →
                      Q () m')
                (fun _ _ _ _ => False))

private theorem c0MheapFreeSpec_mono {mh p : BitVec 64} {m : Mem 64}
    {Q1 Q2 : Tup Val [] → Mem 64 → Prop} {X1 X2}
    (h : c0MheapFreeSpec (mh, p, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    c0MheapFreeSpec (mh, p, ()) m Q2 X2 := by
  dsimp only [c0MheapFreeSpec] at h ⊢
  rcases h with ⟨regs, live, F, hbr⟩
  refine ⟨regs, live, F, ?_⟩
  by_cases hp0 : p = 0#64
  · rw [ite_eq_left hp0] at hbr ⊢; exact ⟨hbr.1, fun m' hm' => himp _ _ (hbr.2 m' hm')⟩
  · rw [ite_eq_right hp0] at hbr ⊢
    rcases hbr with ⟨cap, hsome, hm, hQ⟩
    exact ⟨cap, hsome, hm, fun regs' m' hg hm' => himp _ _ (hQ regs' m' hg hm')⟩

theorem lk_rep_cache_destroy_wp (Γ : Env)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec) :
    ∀ xs m Q X, lkRepCacheDestroySpec xs m Q X →
      Func.wp Γ lk_rep_cache_destroy.body xs m Q X := by
  dsimp [lk_rep_cache_destroy]; rintro ⟨rt, c, ⟨⟩⟩ m Q X ⟨es, mask, len, R, hbr⟩
  unfold Func.wp lk_rep_cache_destroy_body
  dsimp only at hbr
  let Fc := cell64 (c + 384#64) es ⋆ cell64 (c + 392#64) mask ⋆ cell64 (c + 400#64) len
  by_cases hes0 : es = 0#64
  · rw [ite_eq_left hes0] at hbr; rcases hbr with ⟨hm, hQ⟩
    subst hes0
    have hm' : (cell64 (c + 384#64) 0#64 ⋆ cell64 (c + 392#64) mask ⋆
        cell64 (c + 400#64) len ⋆ R) m := by sep_ac hm
    clear hm
    sym =>
      fsteps
      tactic =>
        rename_i hm_end
        sep_ac hm_end
  · rw [ite_eq_right hes0] at hbr
    rcases hbr with ⟨slots, hcap, hmul_lt, hm, hloop⟩
    have hcapBv : (mask + 1#64).toNat = slots.length := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
      exact hcap
    have hm_init :
        (lkRepEntriesMem es ((slots.take 0).map lkRepClearEntry ++ slots.drop 0) ⋆ Fc ⋆ R) m := by
      dsimp only [Fc]; simpa using hm
    have hm_hdr : (cell64 (c + 384#64) es ⋆ cell64 (c + 392#64) mask ⋆
        cell64 (c + 400#64) len ⋆ (lkRepEntriesMem es slots ⋆ R)) m := by
      sep_ac hm
    clear hm
    sym =>
      fsteps_nogrp
      ftactic =>
        refine wp_join_state0 (α := Unit)
          (fun _ m1 =>
            ∃ R1 : Mem 64 → Prop,
              (Fc ⋆ R1) m1 ∧
              ∀ m',
                (cell64 (c + 384#64) c ⋆ cell64 (c + 392#64) 15#64 ⋆
                 cell64 (c + 400#64) 0#64 ⋆ R1) m' → Q () m') ?_ ?_
        · rintro _J _ m1 ⟨R1, hm1, hQ1⟩
          dsimp only [Blocks.get]; dsimp only [Fc] at hm1
          clear hm_init hm_hdr
          sym =>
            fsteps
            tactic =>
              rename_i hm_end
              sep_ac hm_end
        · intro J hJ
          let Qfin : Mem 64 → Prop := fun m1 =>
            if es = c then
              ∃ R1 : Mem 64 → Prop, (Fc ⋆ R1) m1 ∧
                ∀ m', (cell64 (c + 384#64) c ⋆ cell64 (c + 392#64) 15#64 ⋆
                       cell64 (c + 400#64) 0#64 ⋆ R1) m' → Q () m'
            else
              c0MheapFreeSpec (rt, es, ()) m1
                (fun _ m2 => ∃ R2 : Mem 64 → Prop, (Fc ⋆ R2) m2 ∧
                  ∀ m', (cell64 (c + 384#64) c ⋆ cell64 (c + 392#64) 15#64 ⋆
                         cell64 (c + 400#64) 0#64 ⋆ R2) m' → Q () m')
                (fun _ _ _ _ => False)
          have hloop_init :
              lkRepDestroySlotsSpec rt es Fc
                ((slots.take 0).map lkRepClearEntry) (slots.drop 0) m Qfin := by
            simpa [Qfin] using hloop
          clear hm_hdr
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_while_record (ts := [i64]) (α := BitVec 64)
                (fun i => (i, ())) (fun i => slots.length - i.toNat)
                (fun i => i.toNat ≤ slots.length)
                (fun i => fun m1 =>
                  (∃ Fi : Mem 64 → Prop,
                    (lkRepEntriesMem es
                      ((slots.take i.toNat).map lkRepClearEntry ++ slots.drop i.toNat) ⋆
                        Fc ⋆ Fi) m1) ∧
                  lkRepDestroySlotsSpec rt es Fc
                    ((slots.take i.toNat).map lkRepClearEntry) (slots.drop i.toNat) m1 Qfin)
                emp
                (fun _L hL => hL 0#64 m (Nat.zero_le _)
                  (by rw [sep_emp]; exact ⟨⟨R, hm_init⟩, hloop_init⟩))
                fun _L i m1 hi_le hm_inv ih => ?_
              rw [sep_emp] at hm_inv
              rcases hm_inv with ⟨⟨Fi, hm1⟩, hds1⟩
              dsimp only [Blocks.get] at hi_le hm1 hds1 ⊢
              by_cases hilt : i.toNat < slots.length
              · have hult : i.ult (mask + 1#64) = true := by
                  unfold BitVec.ult; rw [hcapBv]; simp [hilt]
                have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                have hmul : i * 24#64 = BitVec.ofNat 64 (i.toNat * 24) := by
                  apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_mul, show (24#64 : BitVec 64).toNat = 24 from rfl,
                    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                let pref := (slots.take i.toNat).map lkRepClearEntry
                let ent := slots[i.toNat]
                let rest := slots.drop (i.toNat + 1)
                have hdrop : slots.drop i.toNat = ent :: rest := List.drop_eq_getElem_cons hilt
                have htake1 : (slots.take (i.toNat + 1)).map lkRepClearEntry =
                    pref ++ [lkRepClearEntry ent] := by
                  rw [List.take_succ_eq_append_getElem hilt, List.map_append, List.map_singleton]
                have hpref_len : pref.length = i.toNat := by
                  simp only [pref, List.length_map, List.length_take]
                  omega
                rw [hdrop] at hm1 hds1
                have hm_split :
                    (ent.atPtr (es + i * 24#64) ⋆
                     (lkRepEntriesMem es pref ⋆
                      lkRepEntriesMem (es + BitVec.ofNat 64 ((i.toNat + 1) * 24)) rest ⋆
                      Fc ⋆ Fi)) m1 := by
                  rw [lkRepEntriesMem_append_local, hpref_len, lkRepEntriesMem, addr_off_add,
                    show i.toNat * 24 + 24 = (i.toNat + 1) * 24 by omega, ← hmul] at hm1
                  sep_ac hm1
                unfold LkRepEntryVal.atPtr at hm_split
                by_cases hk0 : ent.key = 0#64
                · have hclr : lkRepClearEntry ent = ent := by simp [lkRepClearEntry, hk0]
                  dsimp only [lkRepDestroySlotsSpec] at hds1
                  rw [ite_eq_left hk0] at hds1
                  have hnext : _L (i + 1#64, ()) m1 := by
                    apply ih (i + 1#64) m1 (by rw [hi1]; omega) (by rw [hi1]; omega)
                    rw [sep_emp, hi1, htake1, hclr]
                    refine ⟨⟨Fi, ?_⟩, hds1⟩
                    have heq : pref ++ [ent] ++ rest = pref ++ ent :: rest := by simp
                    rw [heq]; exact hm1
                  clear ih hm1
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_join_state0 (α := Unit) (fun _ m3 => _L (i + 1#64, ()) m3)
                        (fun _J2 _ m3 hm3 => by
                          dsimp only [Blocks.get]
                          sym => fsteps; tactic => exact hm3)
                        (fun J2 hJ2 => ?_)
                      have hJ : J2 () m1 := hJ2 () m1 hnext
                      sym => fsteps; tactic => exact hJ
                · have hclr : lkRepClearEntry ent = ⟨0#64, ent.offset, ent.pad, 1#64⟩ := by
                    simp [lkRepClearEntry, hk0]
                  dsimp only [lkRepDestroySlotsSpec] at hds1
                  rw [ite_eq_right hk0] at hds1
                  clear hm1
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_join_state0 (α := Unit) (fun _ m3 => _L (i + 1#64, ()) m3)
                        (fun _J2 _ m3 hm3 => by
                          dsimp only [Blocks.get]
                          sym => fsteps; tactic => exact hm3)
                        (fun J2 hJ2 => ?_)
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                          refine lkDecCoreSpec_mono hds1 (fun _ m2 ⟨F1, hm2, hcont⟩ => ?_)
                          have hm2_split :
                              (ent.atPtr (es + i * 24#64) ⋆
                               (lkRepEntriesMem es pref ⋆
                                lkRepEntriesMem (es + BitVec.ofNat 64 ((i.toNat + 1) * 24)) rest ⋆
                                Fc ⋆ F1)) m2 := by
                            rw [lkRepEntriesMem_append_local, hpref_len, lkRepEntriesMem,
                              addr_off_add, show i.toNat * 24 + 24 = (i.toNat + 1) * 24 by omega,
                              ← hmul] at hm2
                            sep_ac hm2
                          unfold LkRepEntryVal.atPtr at hm2_split
                          have hnext_fn : ∀ m3,
                              (cell64 (es + i * 24#64) 0#64 ⋆
                               cell (t := i32) (es + i * 24#64 + 8#64) ent.offset ⋆
                               cell (t := i32) (es + i * 24#64 + 12#64) ent.pad ⋆
                               cell64 (es + i * 24#64 + 16#64) 1#64 ⋆
                               (lkRepEntriesMem es pref ⋆
                                lkRepEntriesMem (es + BitVec.ofNat 64 ((i.toNat + 1) * 24)) rest ⋆
                                Fc ⋆ F1)) m3 → _L (i + 1#64, ()) m3 := by
                            intro m3 hm3
                            have hm3' :
                                (lkRepEntriesMem es
                                  (pref ++ ⟨0#64, ent.offset, ent.pad, 1#64⟩ :: rest) ⋆
                                    Fc ⋆ F1) m3 := by
                              rw [lkRepEntriesMem_append_local, hpref_len, lkRepEntriesMem,
                                addr_off_add, show i.toNat * 24 + 24 = (i.toNat + 1) * 24 by omega,
                                ← hmul]
                              unfold LkRepEntryVal.atPtr; sep_ac hm3
                            have hds3 := hcont m3 hm3'
                            apply ih (i + 1#64) m3 (by rw [hi1]; omega) (by rw [hi1]; omega)
                            rw [sep_emp, hi1, htake1, hclr]
                            refine ⟨⟨F1, ?_⟩, hds3⟩
                            have heq : pref ++ [⟨0#64, ent.offset, ent.pad, 1#64⟩] ++ rest =
                                pref ++ ⟨0#64, ent.offset, ent.pad, 1#64⟩ :: rest := by simp
                            rw [heq]; exact hm3'
                          clear ih hcont hm2 hm_split
                          sym =>
                            fsteps
                            tactic =>
                              rename_i hm3
                              exact hJ2 () _ (hnext_fn _ (by sep_ac hm3))
              · have hult : i.ult (mask + 1#64) = false := by
                  unfold BitVec.ult; rw [hcapBv]; simp [hilt]
                have hi_eq : i.toNat = slots.length := by omega
                rw [hi_eq, List.drop_length] at hds1
                dsimp only [lkRepDestroySlotsSpec, Qfin] at hds1
                clear ih hm1
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_join_state0 (α := Unit) (fun _ m2 =>
                      ∃ R1 : Mem 64 → Prop,
                        (Fc ⋆ R1) m2 ∧
                        ∀ m',
                          (cell64 (c + 384#64) c ⋆ cell64 (c + 392#64) 15#64 ⋆
                           cell64 (c + 400#64) 0#64 ⋆ R1) m' → Q () m')
                      (fun _J2 _ m2 hm2 => hJ () m2 hm2)
                      (fun J2 hJ2 => ?_)
                    by_cases hesc : es = c
                    · rw [ite_eq_left hesc] at hds1
                      have hJ1 : J2 () m1 := hJ2 () m1 hds1
                      subst hesc
                      sym => fsteps; tactic => exact hJ1
                    · rw [ite_eq_right hesc] at hds1
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
                          refine c0MheapFreeSpec_mono hds1 (fun _ m2 hm2 => ?_)
                          exact hJ2 () m2 hm2

private instance : Inhabited LkRepEntryVal := ⟨⟨0#64, 0#32, 0#32, 1#64⟩⟩

private theorem count_used_lt_exists_zero :
    ∀ (xs : List LkRepEntryVal),
      (xs.filter (fun e => e.key != 0#64)).length < xs.length →
      ∃ k < xs.length, xs[k]!.key = 0#64
  | [], h => by simp at h
  | x :: xs, h => by
    by_cases hx : x.key = 0#64
    · exact ⟨0, Nat.zero_lt_succ _, by simpa using hx⟩
    · have hne : (x.key != 0#64) = true := by simp [hx]
      simp only [List.filter_cons, hne, ↓reduceIte, List.length_cons] at h
      obtain ⟨k, hlt, hk⟩ := count_used_lt_exists_zero xs (by omega)
      exact ⟨k + 1, Nat.succ_lt_succ hlt, by simpa [hlt] using hk⟩

private theorem count_used_set_zero {xs : List LkRepEntryVal} {idx : Nat} {ent : LkRepEntryVal}
    (hlt : idx < xs.length) (h0 : xs[idx].key = 0#64) :
    ((xs.set idx ent).filter (fun e => e.key != 0#64)).length ≤
      (xs.filter (fun e => e.key != 0#64)).length + 1 := by
  induction xs generalizing idx with
  | nil => simp at hlt
  | cons x xs ih =>
    cases idx with
    | zero =>
      simp only [List.getElem_cons_zero] at h0
      have hf : (x.key != 0#64) = false := by simp [h0]
      simp only [List.set_cons_zero, List.filter_cons, hf, Bool.false_eq_true, ↓reduceIte]
      by_cases he : (ent.key != 0#64) = true
      · simp [he]
      · simp [Bool.eq_false_iff.mpr he]
    | succ k =>
      simp only [List.getElem_cons_succ] at h0
      simp only [List.set_cons_succ, List.filter_cons]
      have hrec := ih (Nat.lt_of_succ_lt_succ hlt) h0
      by_cases hx : (x.key != 0#64) = true
      · simp [hx]; omega
      · simp [Bool.eq_false_iff.mpr hx]; omega

private theorem list_set_eq_take_cons_drop {α : Type} :
    ∀ (xs : List α) (i : Nat) (v : α), i < xs.length →
      xs.set i v = xs.take i ++ v :: xs.drop (i + 1)
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: xs, 0, v, _ => rfl
  | x :: xs, i + 1, v, h => by
    simp only [List.set_cons_succ, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
    exact congrArg (x :: ·) (list_set_eq_take_cons_drop xs i v (Nat.lt_of_succ_lt_succ h))

private theorem list_mem_of_mem_set_local {α : Type} {xs : List α} {idx : Nat} {v x : α}
    (hx : x ∈ xs.set idx v) : x ∈ xs ∨ x = v := by
  induction xs generalizing idx with
  | nil => simp at hx
  | cons a as ih =>
    cases idx with
    | zero =>
      simp only [List.set_cons_zero, List.mem_cons] at hx
      rcases hx with rfl | h
      · exact Or.inr rfl
      · exact Or.inl (List.mem_cons_of_mem a h)
    | succ k =>
      simp only [List.set_cons_succ, List.mem_cons] at hx
      rcases hx with rfl | h
      · exact Or.inl List.mem_cons_self
      · rcases ih h with h1 | h2
        · exact Or.inl (List.mem_cons_of_mem a h1)
        · exact Or.inr h2

/-- Distance from `idx` to the next empty (`key = 0`) slot modulo power-of-2 capacity `cap`. -/
private def distToZeroAux (xs : List LkRepEntryVal) (mask : Nat) (idx : Nat) : Nat → Nat
  | 0 => 0
  | fuel + 1 =>
    if xs[idx]!.key = 0#64 then 0
    else 1 + distToZeroAux xs mask ((idx + 1) &&& mask) fuel

private theorem pow2_and_mask_eq_mod {n x : Nat} (hpow : ∃ k, n = 2 ^ k) (hpos : 0 < n) :
    x &&& (n - 1) = x % n := by
  rcases hpow with ⟨k, rfl⟩
  exact Nat.and_two_pow_sub_one_eq_mod x k

private theorem distToZero_step {xs : List LkRepEntryVal} {cap idx : Nat}
    (hpow : ∃ k, cap = 2 ^ k) (hlen : xs.length = cap) (hpos : 0 < cap)
    (hex : ∃ j < cap, xs[j]!.key = 0#64) (hidx : idx < cap) (hne : xs[idx]!.key ≠ 0#64) :
    distToZeroAux xs (cap - 1) ((idx + 1) &&& (cap - 1)) cap <
      distToZeroAux xs (cap - 1) idx cap := by
  have hmod : ∀ y, y &&& (cap - 1) = y % cap := fun y => pow2_and_mask_eq_mod hpow hpos
  obtain ⟨j, hjlt, hj0⟩ := hex
  have hbound : ∀ (f s : Nat),
      (∃ d < f, xs[(s + d) % cap]!.key = 0#64) →
      distToZeroAux xs (cap - 1) (s % cap) f < f := by
    intro f
    induction f with
    | zero => intro _ ⟨_, hd, _⟩; omega
    | succ f' ih =>
      intro s ⟨d, hd, hzd⟩
      unfold distToZeroAux
      cases d with
      | zero =>
        simp only [Nat.add_zero] at hzd
        rw [ite_eq_left hzd]; omega
      | succ d' =>
        by_cases h0 : xs[s % cap]!.key = 0#64
        · rw [ite_eq_left h0]; omega
        · rw [ite_eq_right h0]
          have hnxt : ((s % cap + 1) &&& (cap - 1)) = (s + 1) % cap := by
            rw [hmod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [hnxt]
          have hrec := ih (s + 1) ⟨d', by omega, by
            rwa [show s + 1 + d' = s + (d' + 1) by omega]⟩
          omega
  have hlt_cap : distToZeroAux xs (cap - 1) idx cap < cap := by
    have hd : ∃ d < cap, xs[(idx + d) % cap]!.key = 0#64 := by
      by_cases hij : idx ≤ j
      · exact ⟨j - idx, by omega, by
          rw [show idx + (j - idx) = j by omega, Nat.mod_eq_of_lt hjlt]; exact hj0⟩
      · exact ⟨cap + j - idx, by omega, by
          rw [show idx + (cap + j - idx) = j + cap by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt hjlt]; exact hj0⟩
    have := hbound cap idx hd
    rwa [Nat.mod_eq_of_lt hidx] at this
  have hEq : ∀ (f a : Nat), distToZeroAux xs (cap - 1) a f < f →
      distToZeroAux xs (cap - 1) a (f + 1) = distToZeroAux xs (cap - 1) a f := by
    intro f
    induction f with
    | zero => intro _ h; omega
    | succ f' ih =>
      intro a h
      conv => lhs; unfold distToZeroAux
      conv => rhs; unfold distToZeroAux
      unfold distToZeroAux at h
      by_cases h0 : xs[a]!.key = 0#64
      · simp only [h0, ↓reduceIte]
      · rw [ite_eq_right h0] at h ⊢
        have hrec := ih ((a + 1) &&& (cap - 1)) (by omega)
        simp only [hrec, h0, ↓reduceIte]
  have h1 : distToZeroAux xs (cap - 1) idx cap =
      1 + distToZeroAux xs (cap - 1) ((idx + 1) &&& (cap - 1)) (cap - 1) := by
    cases hcap : cap with
    | zero => omega
    | succ c' =>
      conv => lhs; unfold distToZeroAux
      rw [ite_eq_right hne, Nat.add_sub_cancel]
  have h2 : distToZeroAux xs (cap - 1) ((idx + 1) &&& (cap - 1)) (cap - 1) < cap - 1 := by omega
  have h3 : distToZeroAux xs (cap - 1) ((idx + 1) &&& (cap - 1)) cap =
      distToZeroAux xs (cap - 1) ((idx + 1) &&& (cap - 1)) (cap - 1) := by
    have hcs : (cap - 1) + 1 = cap := by omega
    conv => lhs; rw [← hcs]
    exact hEq (cap - 1) ((idx + 1) &&& (cap - 1)) h2
  omega

/-- Full WP specification of `lk_rep_cache_grow(mh, c)`: doubles a power-of-2 `LkReplaceCache`
backing table, preserves all live entries (`∀ ent ∈ newSlots, ent.key ≠ 0 → ent ∈ oldSlots`,
directly preserving `ReplaceCacheInv`), frees the old heap buffer if non-inline, and returns `0`
on cap limit or OOM without mutating `c`! -/
@[expose] def lkRepCacheGrowSpec : Spec [i64, i64] [i64] :=
  fun (mh, c, ()) m Q _ =>
    ∃ (oe mask : BitVec 64) (oeSlots : List LkRepEntryVal)
      (regs : List RegionEntry) (live : AllocMap) (R : Mem 64 → Prop),
      mask.toNat + 1 = oeSlots.length ∧
      (∃ k, oeSlots.length = 2 ^ k) ∧
      0 < oeSlots.length ∧
      oeSlots.length ≤ 0x04000000 ∧
      (cell64 (c + 384#64) oe ⋆ cell64 (c + 392#64) mask ⋆
       lkRepEntriesMem oe oeSlots ⋆ MultiHeapInv mh regs live ⋆ R) m ∧
      (let newCap := oeSlots.length * 2
       if 0x04000000 < newCap then
         Q (0#64, ()) m
       else
         (oe = c ∨ oe ≠ 0#64 ∧ ∃ ocap : Nat, live oe = some ocap ∧ oeSlots.length * 24 ≤ ocap ∧
           ocap < 2 ^ 64 ∧
           ∃ tail : Mem 64 → Prop, (R = (region (oe + BitVec.ofNat 64 (oeSlots.length * 24))
             (ocap - oeSlots.length * 24) ⋆ tail))) ∧
         (∀ m1, MultiMayOom regs (newCap * 24) →
           (cell64 (c + 384#64) oe ⋆ cell64 (c + 392#64) mask ⋆
            lkRepEntriesMem oe oeSlots ⋆ MultiHeapInv mh regs live ⋆ R) m1 →
           Q (0#64, ()) m1) ∧
         (∀ (ne : BitVec 64) (neSlots : List LkRepEntryVal) (regs' : List RegionEntry)
            (live' : AllocMap) (ncap : Nat) (m' : Mem 64),
            neSlots.length = newCap →
            (∀ ent ∈ neSlots, ent.key ≠ 0#64 →
              ∃ e' ∈ oeSlots, e'.key = ent.key ∧ e'.offset = ent.offset ∧ e'.val = ent.val) →
            ne ≠ 0#64 → newCap * 24 ≤ ncap → SameRegionsGeom regs regs' →
            (if oe = c then
               live' = AllocMap.insert live ne ncap ∧
               (cell64 (c + 384#64) ne ⋆ cell64 (c + 392#64) (BitVec.ofNat 64 (newCap - 1)) ⋆
                lkRepEntriesMem ne neSlots ⋆
                region (ne + BitVec.ofNat 64 (newCap * 24)) (ncap - newCap * 24) ⋆
                lkRepEntriesMem oe oeSlots ⋆ MultiHeapInv mh regs' live' ⋆ R) m'
             else
               ∃ tail : Mem 64 → Prop,
                 (cell64 (c + 384#64) ne ⋆ cell64 (c + 392#64) (BitVec.ofNat 64 (newCap - 1)) ⋆
                  lkRepEntriesMem ne neSlots ⋆
                  region (ne + BitVec.ofNat 64 (newCap * 24)) (ncap - newCap * 24) ⋆
                  MultiHeapInv mh regs' live' ⋆ tail) m') →
            Q (1#64, ()) m'))

private theorem lkRepEntriesMem_to_region {base : BitVec 64} {xs : List LkRepEntryVal}
    {F : Mem 64 → Prop} {m : Mem 64} (hfit : xs.length * 24 < 2 ^ 64)
    (hm : (lkRepEntriesMem base xs ⋆ F) m) : (region base (xs.length * 24) ⋆ F) m := by
  induction xs generalizing base F with
  | nil =>
    simp only [lkRepEntriesMem, List.length_nil, Nat.zero_mul, region_zero] at hm ⊢; exact hm
  | cons x xs ih =>
    simp only [lkRepEntriesMem, List.length_cons] at hm hfit ⊢
    have h1 := lkRepEntry_to_region24 (by sep_ac hm :
      (x.atPtr base ⋆ (lkRepEntriesMem (base + 24#64) xs ⋆ F)) m)
    have h2 := ih (base := base + 24#64) (F := region base 24 ⋆ F) (by omega)
      (by sep_ac h1)
    have hsp : region base ((xs.length + 1) * 24) =
        (region base 24 ⋆ region (base + 24#64) (xs.length * 24)) := by
      rw [region_split_at (a := 24) (by omega) (by omega)]
      have hsub : (xs.length + 1) * 24 - 24 = xs.length * 24 := by omega
      rw [hsub]
    rw [hsp]; sep_ac h2

private theorem sameRegionsGeom_trans_local {r1 r2 r3 : List RegionEntry}
    (h12 : SameRegionsGeom r1 r2) (h23 : SameRegionsGeom r2 r3) : SameRegionsGeom r1 r3 :=
  ⟨h23.1.trans h12.1, fun i hi1 hi3 =>
    let hi2 : i < r2.length := h12.1.symm ▸ hi1
    let a := h23.2 i hi2 hi3; let b := h12.2 i hi1 hi2
    ⟨a.1.trans b.1, a.2.1.trans b.2.1, a.2.2.trans b.2.2⟩⟩

private theorem lkRepGrowOldReg {oe : BitVec 64} {oeSlots : List LkRepEntryVal}
    {ocap : Nat} {Rest : Mem 64 → Prop} {m : Mem 64}
    (hole : oeSlots.length * 24 ≤ ocap) (hocap_lt : ocap < 2 ^ 64)
    (hm : (lkRepEntriesMem oe oeSlots ⋆
      region (oe + BitVec.ofNat 64 (oeSlots.length * 24)) (ocap - oeSlots.length * 24) ⋆
      Rest) m) : (region oe ocap ⋆ Rest) m := by
  have hreg : (region oe (oeSlots.length * 24) ⋆
      (region (oe + BitVec.ofNat 64 (oeSlots.length * 24)) (ocap - oeSlots.length * 24) ⋆
        Rest)) m := lkRepEntriesMem_to_region (by omega) (by sep_ac hm)
  have hsp : region oe ocap = (region oe (oeSlots.length * 24) ⋆
      region (oe + BitVec.ofNat 64 (oeSlots.length * 24)) (ocap - oeSlots.length * 24)) :=
    region_split_at (a := oeSlots.length * 24) (by omega) (by omega)
  rw [hsp]; sep_ac hreg

theorem lk_rep_cache_grow_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hHash : Γ.Has "lk_rep_hash" lkRepHashSpec) :
    ∀ xs m Q X, lkRepCacheGrowSpec xs m Q X →
      Func.wp Γ lk_rep_cache_grow.body xs m Q X := by
  dsimp [lk_rep_cache_grow]
  rintro ⟨mh, c, ⟨⟩⟩ m Q X ⟨oe, mask, oeSlots, regs, live, R, hcap, hpow, hpos, hle_max, hm, hbr⟩
  unfold Func.wp lk_rep_cache_grow_body
  have holdBv : (mask + 1).toNat = oeSlots.length := by
    rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
    exact hcap
  have hshl_eq : (mask + 1) <<< (1 : BitVec 64) = (mask + 1) <<< (1 : Nat) := rfl
  have hnewBv : ((mask + 1) <<< (1 : BitVec 64)).toNat = oeSlots.length * 2 := by
    rw [hshl_eq, BitVec.toNat_shiftLeft, holdBv, Nat.shiftLeft_eq, Nat.pow_one,
      Nat.mod_eq_of_lt (by omega)]
  have hlt_grow : ((mask + 1) <<< (1 : BitVec 64)).ule (mask + 1) = false := by
    unfold BitVec.ule; rw [hnewBv, holdBv]; simp; omega
  have hlt_grow_lt : (mask + 1).toNat < ((mask + 1) <<< (1 : BitVec 64)).toNat := by
    rw [hnewBv, holdBv]; omega
  by_cases hbig : 0x04000000 < oeSlots.length * 2
  · rw [ite_eq_left hbig] at hbr
    have hgt : (67108864 : BitVec 64).ult ((mask + 1) <<< (1 : BitVec 64)) = true := by
      unfold BitVec.ult; rw [hnewBv]; simp [hbig]
    have hgt_nat : (67108864 : BitVec 64).toNat < ((mask + 1) <<< (1 : BitVec 64)).toNat := by
      rw [hnewBv]; exact hbig
    sym => fsteps
  · rw [ite_eq_right hbig] at hbr
    rcases hbr with ⟨hfree_pre, hOom, hOk⟩
    have hgt : (67108864 : BitVec 64).ult ((mask + 1) <<< (1 : BitVec 64)) = false := by
      unfold BitVec.ult; rw [hnewBv]; simp [hbig]
    have hgt_nat : ¬ ((67108864 : BitVec 64).toNat < ((mask + 1) <<< (1 : BitVec 64)).toNat) := by
      rw [hnewBv]; exact hbig
    have hbytes : (((mask + 1) <<< (1 : BitVec 64)) * 24).toNat =
        oeSlots.length * 2 * 24 := by
      rw [BitVec.toNat_mul, hnewBv, show (24 : BitVec 64).toNat = 24 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    let newCap := oeSlots.length * 2
    let newCapBv : BitVec 64 := (mask + 1) <<< (1 : BitVec 64)
    have hpow2 : ∃ k, newCap = 2 ^ k := by
      rcases hpow with ⟨k, hk⟩
      exact ⟨k + 1, by dsimp [newCap]; rw [hk, Nat.pow_succ]⟩
    have hnc_lt : newCap * 24 < 2 ^ 64 := by dsimp [newCap]; omega
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val, c0MheapMallocSpec]
        refine ⟨regs, live,
          cell64 (c + 384#64) oe ⋆ cell64 (c + 392#64) mask ⋆ lkRepEntriesMem oe oeSlots ⋆ R,
          by sep_ac hm, fun ne m1 hres => ?_⟩
        rcases hres with ⟨rfl, hoom, hm1⟩ |
          ⟨regs1, ncap, hgeom, hne_ne, _, hnc_le, hnc_ac, _, _, hfit_nc, hnone, hm1⟩
        · have hoom' : MultiMayOom regs (oeSlots.length * 2 * 24) :=
            (congrArg (MultiMayOom regs) hbytes).mp hoom
          sym => fsteps; tactic => exact hOom m1 hoom' (by sep_ac hm1)
        · have hnc_le' : oeSlots.length * 2 * 24 ≤ ncap :=
            (congrArg (· ≤ ncap) hbytes).mp hnc_le
          have hnc_ac' : ncap = allocCap (oeSlots.length * 2 * 24) :=
            (congrArg (fun x => ncap = allocCap x) hbytes).mp hnc_ac
          clear hnc_le hnc_ac
          have hnc_le := hnc_le'
          have hnc_ac := hnc_ac'
          have hnc_lt64 : ncap < 2 ^ 64 := by omega
          have hsp_ne : region ne ncap =
              (region ne (newCap * 24) ⋆
               region (ne + BitVec.ofNat 64 (newCap * 24)) (ncap - newCap * 24)) :=
            region_split_at (a := newCap * 24) (by omega) (by omega)
          rw [hsp_ne] at hm1
          let FOuter :=
            region (ne + BitVec.ofNat 64 (newCap * 24)) (ncap - newCap * 24) ⋆
            cell64 (c + 384#64) oe ⋆ cell64 (c + 392#64) mask ⋆ lkRepEntriesMem oe oeSlots ⋆
            MultiHeapInv mh regs1 (AllocMap.insert live ne ncap) ⋆ R
          let emptyEnt : LkRepEntryVal := ⟨0#64, 0#32, 0#32, 1#64⟩
          have hm1_init :
              ((lkRepEntriesMem ne [] ⋆
                region (ne + BitVec.ofNat 64 (0 * 24)) ((newCap - 0) * 24)) ⋆ FOuter) m1 := by
            simp only [lkRepEntriesMem, Nat.zero_mul, Nat.sub_zero]
            rw [sep_comm emp, sep_emp, BitVec.add_zero]
            dsimp only [FOuter]; sep_ac hm1
          clear hm1 hm
          sym =>
            fsteps_nogrp
            ftactic =>
              -- Loop 1: zero-initialize all `newCap` slots in `ne`
              refine wp_while_record (ts := [i64]) (α := BitVec 64)
                (fun i => (i, ())) (fun i => newCap - i.toNat)
                (fun i => i.toNat ≤ newCap)
                (fun i => lkRepEntriesMem ne (List.replicate i.toNat emptyEnt) ⋆
                  region (ne + BitVec.ofNat 64 (i.toNat * 24)) ((newCap - i.toNat) * 24))
                FOuter
                (fun _L hL => hL 0#64 m1 (Nat.zero_le _) hm1_init)
                fun _L i m2 hi_le hm2 ih => ?_
              simp only [Blocks.get] at hi_le hm2 ⊢
              by_cases hilt : i.toNat < newCap
              · have hult : i.ult newCapBv = true := by
                  simp only [BitVec.ult, newCapBv, hnewBv, decide_eq_true_eq]; exact hilt
                have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                have hmul : i * 24#64 = BitVec.ofNat 64 (i.toNat * 24) := by
                  apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_mul, show (24#64 : BitVec 64).toNat = 24 from rfl,
                    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                have hrem : region (ne + BitVec.ofNat 64 (i.toNat * 24)) ((newCap - i.toNat) * 24) =
                    (region (ne + BitVec.ofNat 64 (i.toNat * 24)) 24 ⋆
                     region (ne + BitVec.ofNat 64 ((i.toNat + 1) * 24))
                       ((newCap - (i.toNat + 1)) * 24)) := by
                  rw [region_split_at (a := 24) (by omega) (by omega), addr_off_add,
                    show i.toNat * 24 + 24 = (i.toNat + 1) * 24 by omega,
                    show (newCap - i.toNat) * 24 - 24 = (newCap - (i.toNat + 1)) * 24 by omega]
                rw [hrem] at hm2
                obtain ⟨e0, hm_ent⟩ := region24_to_entry_local
                  (by sep_ac hm2 :
                    (region (ne + BitVec.ofNat 64 (i.toNat * 24)) 24 ⋆
                     (lkRepEntriesMem ne (List.replicate i.toNat emptyEnt) ⋆
                      region (ne + BitVec.ofNat 64 ((i.toNat + 1) * 24))
                        ((newCap - (i.toNat + 1)) * 24) ⋆ FOuter)) m2)
                unfold LkRepEntryVal.atPtr at hm_ent
                rw [← hmul] at hm_ent
                clear hm2
                have hih_next : ∀ m3,
                    (lkRepEntriesMem ne (List.replicate (i + 1#64).toNat emptyEnt) ⋆
                     region (ne + BitVec.ofNat 64 ((i + 1#64).toNat * 24))
                       ((newCap - (i + 1#64).toNat) * 24) ⋆ FOuter) m3 → _L (i + 1#64, ()) m3 :=
                  fun m3 hm3 => ih (i + 1#64) m3 (by rw [hi1]; omega) (by rw [hi1]; omega) hm3
                clear ih
                sym =>
                  fsteps
                  tactic =>
                    rename_i hm_post
                    have hrep : List.replicate (i.toNat + 1) emptyEnt =
                        List.replicate i.toNat emptyEnt ++ [emptyEnt] := by
                      rw [List.replicate_succ']
                    rw [hi1, hrep, lkRepEntriesMem_append_local, List.length_replicate,
                      lkRepEntriesMem, lkRepEntriesMem, sep_emp, ← hmul]
                    unfold LkRepEntryVal.atPtr emptyEnt; dsimp only
                    sep_ac hm_post
              · have hult : i.ult newCapBv = false := by
                  simp only [BitVec.ult, newCapBv, hnewBv, decide_eq_false_iff_not]; exact hilt
                have hi_eq : i.toNat = newCap := by omega
                rw [hi_eq] at hm2
                simp only [Nat.sub_self, Nat.zero_mul, region_zero, sep_emp] at hm2
                clear ih
                have hnmask : (newCapBv - 1#64).toNat = newCap - 1 := by
                  have h1le : (1#64 : BitVec 64) ≤ newCapBv := by
                    rw [BitVec.le_def, show (1#64 : BitVec 64).toNat = 1 from rfl]
                    dsimp only [newCapBv]; rw [hnewBv]; omega
                  rw [BitVec.toNat_sub_of_le h1le, show (1#64 : BitVec 64).toNat = 1 from rfl]
                  dsimp only [newCapBv]; rw [hnewBv]
                have hnmaskEq : newCapBv - 1#64 = BitVec.ofNat 64 (newCap - 1) := by
                  apply BitVec.eq_of_toNat_eq
                  rw [hnmask, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                -- Loop 2: rehash `oeSlots[0..old_cap)` into `ne`
                have hinit_used :
                    ((List.replicate newCap emptyEnt).filter
                      (fun e => e.key != 0#64)).length ≤ 0 := by
                  have : (List.replicate newCap emptyEnt).filter (fun e => e.key != 0#64) = [] := by
                    clear hm2; induction newCap with
                    | zero => rfl
                    | succ k ihk => simp [List.replicate_succ, emptyEnt, ihk]
                  rw [this]; exact Nat.le_refl 0
                have hinit_sub :
                    ∀ ent ∈ List.replicate newCap emptyEnt, ent.key ≠ 0#64 →
                      ∃ e' ∈ oeSlots, e'.key = ent.key ∧ e'.offset = ent.offset ∧
                        e'.val = ent.val := by
                  intro ent hmem hk; rw [List.mem_replicate] at hmem
                  rw [hmem.2] at hk; exact absurd rfl hk
                clear hm1_init
                have hm2_load : (cell64 (c + 384#64) oe ⋆
                    (lkRepEntriesMem ne (List.replicate newCap emptyEnt) ⋆
                     region (ne + BitVec.ofNat 64 (newCap * 24)) (ncap - newCap * 24) ⋆
                     cell64 (c + 392#64) mask ⋆ lkRepEntriesMem oe oeSlots ⋆
                     MultiHeapInv mh regs1 (AllocMap.insert live ne ncap) ⋆ R)) m2 := by
                  dsimp only [FOuter] at hm2; sep_ac hm2
                have hm2_keep := hm2
                clear hm2
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    clear hm2_load
                    refine wp_while_record (ts := [i64]) (α := BitVec 64 × List LkRepEntryVal)
                      (fun st => (st.1, ())) (fun st => oeSlots.length - st.1.toNat)
                      (fun st => st.1.toNat ≤ oeSlots.length ∧ st.2.length = newCap ∧
                        (st.2.filter (fun e => e.key != 0#64)).length ≤ st.1.toNat ∧
                        (∀ ent ∈ st.2, ent.key ≠ 0#64 →
                          ∃ e' ∈ oeSlots, e'.key = ent.key ∧ e'.offset = ent.offset ∧
                            e'.val = ent.val))
                      (fun st => lkRepEntriesMem ne st.2) FOuter
                      (fun _L hL => hL (0#64, List.replicate newCap emptyEnt) m2
                        ⟨Nat.zero_le _, List.length_replicate, hinit_used, hinit_sub⟩ hm2_keep)
                      fun _L st m3 ⟨hi_le, hlen_ne, hused, hsub⟩ hm3 ih2 => ?_
                    rcases st with ⟨j, neSlots⟩
                    dsimp only [Blocks.get] at hi_le hlen_ne hused hsub hm3 ⊢
                    clear hm2_keep
                    by_cases hjlt : j.toNat < oeSlots.length
                    · have hult2 : j.ult (mask + 1) = true := by
                        simp only [BitVec.ult, holdBv, decide_eq_true_eq]; exact hjlt
                      have hj1 : (j + 1#64).toNat = j.toNat + 1 := by
                        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                          Nat.mod_eq_of_lt (by omega)]
                      have hmulj : j * 24#64 = BitVec.ofNat 64 (j.toNat * 24) := by
                        apply BitVec.eq_of_toNat_eq
                        rw [BitVec.toNat_mul, show (24#64 : BitVec 64).toNat = 24 from rfl,
                          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                      let curEnt := oeSlots[j.toNat]
                      have hmem_cur : curEnt ∈ oeSlots := List.getElem_mem hjlt
                      let FOeRest :=
                        lkRepEntriesMem oe (oeSlots.take j.toNat) ⋆
                        lkRepEntriesMem (oe + BitVec.ofNat 64 ((j.toNat + 1) * 24))
                          (oeSlots.drop (j.toNat + 1)) ⋆
                        lkRepEntriesMem ne neSlots ⋆
                        region (ne + BitVec.ofNat 64 (newCap * 24)) (ncap - newCap * 24) ⋆
                        cell64 (c + 384#64) oe ⋆ cell64 (c + 392#64) mask ⋆
                        MultiHeapInv mh regs1 (AllocMap.insert live ne ncap) ⋆ R
                      have hoe_sp : (curEnt.atPtr (oe + j * 24#64) ⋆ FOeRest) m3 := by
                        dsimp only [FOuter, FOeRest] at hm3 ⊢
                        rw [lkRepEntriesMem_split_at oe oeSlots j.toNat hjlt, ← hmulj] at hm3
                        sep_ac hm3
                      unfold LkRepEntryVal.atPtr at hoe_sp
                      by_cases hck0 : curEnt.key = 0#64
                      · have hnext := ih2 (j + 1#64, neSlots) m3 (by dsimp only; rw [hj1]; omega)
                          ⟨by dsimp only; rw [hj1]; omega, hlen_ne,
                            by dsimp only; rw [hj1]; omega, hsub⟩ hm3
                        clear ih2 hm3
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine wp_join_state0 (α := Unit) (fun _ m5 => _L (j + 1#64, ()) m5)
                              (fun _J2 _ m5 hm5 => by
                                dsimp only [Blocks.get]
                                sym => fsteps; tactic => exact hm5)
                              (fun J2 hJ2 => ?_)
                            have hJ : J2 () m3 := hJ2 () m3 hnext
                            sym => fsteps; tactic => exact hJ
                      · -- Inner probe loop for inserting `curEnt` into `neSlots`
                        have hex0 : ∃ q < newCap, neSlots[q]!.key = 0#64 := by
                          have hlt_u : (neSlots.filter (fun e => e.key != 0#64)).length <
                              neSlots.length := by omega
                          obtain ⟨q, hqlt, hq0⟩ := count_used_lt_exists_zero neSlots hlt_u
                          exact ⟨q, hlen_ne ▸ hqlt, hq0⟩
                        have hm3_keep := hm3
                        clear hm3
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine wp_join_state0 (α := Unit) (fun _ m5 => _L (j + 1#64, ()) m5)
                              (fun _J2 _ m5 hm5 => by
                                dsimp only [Blocks.get]
                                sym => fsteps; tactic => exact hm5)
                              (fun J2 hJ2 => ?_)
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                apply wp_call_of_spec; apply hHash
                                dsimp only [vals, Arg.val, lkRepHashSpec]
                                clear hoe_sp
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    let startIdx :=
                                      lkRepHash curEnt.key curEnt.offset &&& (newCapBv - 1#64)
                                    have hstart_lt : startIdx.toNat < newCap := by
                                      dsimp only [startIdx]
                                      rw [BitVec.toNat_and, hnmask,
                                        pow2_and_mask_eq_mod hpow2 (by omega)]
                                      exact Nat.mod_lt _ (by omega)
                                    refine wp_while_record (ts := [i64]) (α := BitVec 64)
                                      (fun idx => (idx, ()))
                                      (fun idx =>
                                        distToZeroAux neSlots (newCap - 1) idx.toNat newCap)
                                      (fun idx => idx.toNat < newCap)
                                      (fun _ => Eq m3) emp
                                      (fun _L2 hL2 => hL2 startIdx m3 hstart_lt (by rw [sep_emp]))
                                      fun _L2 idx m4 hidx_lt hm4 ih3 => ?_
                                    rw [sep_emp] at hm4; subst hm4
                                    dsimp only [Blocks.get] at hidx_lt ⊢
                                    have hmul_idx : idx * 24#64 =
                                        BitVec.ofNat 64 (idx.toNat * 24) := by
                                      apply BitVec.eq_of_toNat_eq
                                      rw [BitVec.toNat_mul,
                                        show (24#64 : BitVec 64).toNat = 24 from rfl,
                                        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                                    have hidx_len : idx.toNat < neSlots.length := by omega
                                    let FNeRest :=
                                      lkRepEntriesMem ne (neSlots.take idx.toNat) ⋆
                                      lkRepEntriesMem (ne + BitVec.ofNat 64 ((idx.toNat + 1) * 24))
                                        (neSlots.drop (idx.toNat + 1)) ⋆ FOuter
                                    have hne_sp : (neSlots[idx.toNat].atPtr (ne + idx * 24#64) ⋆
                                        FNeRest) m3 := by
                                      have htmp := hm3_keep
                                      rw [lkRepEntriesMem_split_at ne neSlots idx.toNat hidx_len,
                                        ← hmul_idx] at htmp
                                      dsimp only [FNeRest]; sep_ac htmp
                                    unfold LkRepEntryVal.atPtr at hne_sp
                                    clear hm3_keep
                                    by_cases hsl0 : neSlots[idx.toNat].key = 0#64
                                    · let newEnt : LkRepEntryVal :=
                                        ⟨curEnt.key, curEnt.offset, 0#32, curEnt.val⟩
                                      let neSlots' := neSlots.set idx.toNat newEnt
                                      have hlen' : neSlots'.length = newCap := by
                                        simp [neSlots', hlen_ne]
                                      have hused' :
                                          (neSlots'.filter (fun e => e.key != 0#64)).length ≤
                                            (j + 1#64).toNat := by
                                        have h1 := count_used_set_zero (ent := newEnt) hidx_len hsl0
                                        dsimp only [neSlots']
                                        rw [hj1]; omega
                                      have hsub' : ∀ ent ∈ neSlots', ent.key ≠ 0#64 →
                                          ∃ e' ∈ oeSlots,
                                            e'.key = ent.key ∧ e'.offset = ent.offset ∧
                                            e'.val = ent.val := by
                                        intro ent hmem hk
                                        rcases list_mem_of_mem_set_local hmem with hm0 | rfl
                                        · exact hsub ent hm0 hk
                                        · exact ⟨curEnt, hmem_cur, rfl, rfl, rfl⟩
                                      have hnext_fn : ∀ m5,
                                          (cell64 (ne + idx * 24#64) curEnt.key ⋆
                                           cell (t := i32) (ne + idx * 24#64 + 8#64) curEnt.offset ⋆
                                           cell (t := i32) (ne + idx * 24#64 + 12#64) 0#32 ⋆
                                           cell64 (ne + idx * 24#64 + 16#64) curEnt.val ⋆
                                           FNeRest) m5 →
                                          _L (j + 1#64, ()) m5 := by
                                        intro m5 hm5
                                        have hm5' : (lkRepEntriesMem ne neSlots' ⋆ FOuter) m5 := by
                                          have hset_eq : neSlots' = neSlots.take idx.toNat ++
                                              newEnt :: neSlots.drop (idx.toNat + 1) := by
                                            simp only [neSlots']
                                            exact list_set_eq_take_cons_drop _ _ _ hidx_len
                                          rw [hset_eq, lkRepEntriesMem_append_local,
                                            List.length_take_of_le (by omega), lkRepEntriesMem,
                                            addr_off_add, show idx.toNat * 24 + 24 =
                                              (idx.toNat + 1) * 24 by omega, ← hmul_idx]
                                          unfold LkRepEntryVal.atPtr newEnt
                                          dsimp only [FNeRest] at hm5; sep_ac hm5
                                        exact ih2 (j + 1#64, neSlots') m5
                                          (by dsimp only; rw [hj1]; omega)
                                          ⟨by dsimp only; rw [hj1]; omega, hlen', hused', hsub'⟩
                                          hm5'
                                      clear ih3 ih2
                                      sym =>
                                        fsteps
                                        tactic =>
                                          rename_i hm5
                                          exact hJ2 () _ (hnext_fn _ (by sep_ac hm5))
                                    · have hnxt_toNat :
                                          ((idx + 1#64) &&& (newCapBv - 1#64)).toNat =
                                            (idx.toNat + 1) &&& (newCap - 1) := by
                                        rw [BitVec.toNat_and, BitVec.toNat_add,
                                          show (1#64 : BitVec 64).toNat = 1 from rfl,
                                          Nat.mod_eq_of_lt (by omega), hnmask]
                                      have hnxt_lt :
                                          ((idx + 1#64) &&& (newCapBv - 1#64)).toNat < newCap := by
                                        rw [hnxt_toNat, pow2_and_mask_eq_mod hpow2 (by omega)]
                                        exact Nat.mod_lt _ (by omega)
                                      have hdec : distToZeroAux neSlots (newCap - 1)
                                          ((idx + 1#64) &&& (newCapBv - 1#64)).toNat newCap <
                                          distToZeroAux neSlots (newCap - 1) idx.toNat newCap := by
                                        rw [hnxt_toNat]
                                        exact distToZero_step hpow2 hlen_ne (by omega) hex0 hidx_lt
                                          (by simpa [hidx_len] using hsl0)
                                      have hih3 := ih3 ((idx + 1#64) &&& (newCapBv - 1#64)) m3 hdec
                                        hnxt_lt (by rw [sep_emp])
                                      clear ih3 ih2
                                      sym => fsteps
                    · -- End of Loop 2 (`j = old_cap`)
                      have hult2 : j.ult (mask + 1) = false := by
                        simp only [BitVec.ult, holdBv, decide_eq_false_iff_not]; exact hjlt
                      clear ih2
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine wp_join_state0 (α := Unit)
                            (fun _ m4 =>
                              ∃ (regs' : List RegionEntry) (live' : AllocMap)
                                (Ffin : Mem 64 → Prop),
                                (cell64 (c + 384#64) oe ⋆ cell64 (c + 392#64) mask ⋆ Ffin) m4 ∧
                                ∀ m5,
                                  (cell64 (c + 384#64) ne ⋆ cell64 (c + 392#64) (newCapBv - 1#64) ⋆
                                   Ffin) m5 → Q (1#64, ()) m5) ?_ ?_
                          · rintro _J2 _ m4 ⟨_, _, Ffin, hm4, hQ4⟩
                            clear hm3
                            sym =>
                              fsteps
                              tactic =>
                                rename_i hm_end
                                exact hQ4 _ (by sep_ac hm_end)
                          · intro J2 hJ2
                            by_cases hoec : oe = c
                            · have hJ1 : J2 () m3 := hJ2 () m3 ⟨regs1, AllocMap.insert live ne ncap,
                                lkRepEntriesMem ne neSlots ⋆
                                region (ne + BitVec.ofNat 64 (newCap * 24)) (ncap - newCap * 24) ⋆
                                lkRepEntriesMem oe oeSlots ⋆
                                MultiHeapInv mh regs1 (AllocMap.insert live ne ncap) ⋆ R,
                                by dsimp only [FOuter] at hm3; sep_ac hm3, fun m5 hm5 => by
                                  have hOk' := hOk ne neSlots regs1 (AllocMap.insert live ne ncap)
                                    ncap m5 hlen_ne hsub hne_ne hnc_le hgeom
                                  rw [ite_eq_left hoec] at hOk'
                                  apply hOk'
                                  refine ⟨rfl, ?_⟩
                                  rw [← hnmaskEq]
                                  dsimp only [newCap] at hm5 ⊢
                                  sep_ac hm5⟩
                              clear hm3; subst hoec
                              sym => fsteps; tactic => exact hJ1
                            · rcases hfree_pre with
                                hbad | ⟨hoe_ne0, ocap, hlive_oe, hole, hocap_lt, tail, hR_eq⟩
                              · exact absurd hbad hoec
                              · subst hR_eq
                                let FRest := lkRepEntriesMem ne neSlots ⋆
                                  region (ne + BitVec.ofNat 64 (newCap * 24)) (ncap - newCap * 24) ⋆
                                  cell64 (c + 384#64) oe ⋆ cell64 (c + 392#64) mask ⋆ tail
                                have hfree_arg : (region oe ocap ⋆
                                    (MultiHeapInv mh regs1 (AllocMap.insert live ne ncap) ⋆
                                      FRest)) m3 :=
                                  lkRepGrowOldReg hole hocap_lt (by
                                    dsimp only [FOuter, FRest] at hm3 ⊢; sep_ac hm3)
                                have hlive_oe' : (AllocMap.insert live ne ncap) oe = some ocap := by
                                  have hne_oe : oe ≠ ne := fun heq => by
                                    rw [heq, hnone] at hlive_oe; cases hlive_oe
                                  simp [AllocMap.insert, hne_oe, hlive_oe]
                                clear hm3
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    apply wp_call_of_spec; apply hFree
                                    dsimp only [vals, Arg.val, c0MheapFreeSpec]
                                    refine ⟨regs1, AllocMap.insert live ne ncap, FRest, ?_⟩
                                    rw [ite_eq_right hoe_ne0]
                                    refine ⟨ocap, hlive_oe', by sep_ac hfree_arg, ?_⟩
                                    intro regs2 m4 hgeom2 hm4
                                    exact hJ2 () m4 ⟨regs2,
                                      AllocMap.erase (AllocMap.insert live ne ncap) oe,
                                      lkRepEntriesMem ne neSlots ⋆
                                      region (ne + BitVec.ofNat 64 (newCap * 24))
                                        (ncap - newCap * 24) ⋆
                                      MultiHeapInv mh regs2
                                        (AllocMap.erase (AllocMap.insert live ne ncap) oe) ⋆ tail,
                                      by dsimp only [FRest] at hm4; sep_ac hm4, fun m5 hm5 => by
                                        have hOk' := hOk ne neSlots regs2
                                          (AllocMap.erase (AllocMap.insert live ne ncap) oe)
                                          ncap m5 hlen_ne hsub hne_ne hnc_le
                                          (sameRegionsGeom_trans_local hgeom hgeom2)
                                        rw [ite_eq_right hoec] at hOk'
                                        apply hOk'; refine ⟨tail, ?_⟩; rw [← hnmaskEq]
                                        dsimp only [newCap] at hm5 ⊢; sep_ac hm5⟩

/-- Pure linear-probe outcome for `lk_rep_cache_insert` (`none` = table full, `some (idx, none)`
= empty slot at `idx`, `some (idx, some oldVal)` = overwrite existing slot at `idx`). -/
@[expose] def lkRepProbeInsert (slots : List LkRepEntryVal) (mask : Nat)
    (key : BitVec 64) (off : BitVec 32) (idx : Nat) : Nat → Option (Nat × Option (BitVec 64))
  | 0 => none
  | fuel + 1 =>
    match slots[idx]? with
    | none => none
    | some ent =>
      if ent.key = 0#64 then some (idx, none)
      else if ent.key = key ∧ ent.offset = off then some (idx, some ent.val)
      else lkRepProbeInsert slots mask key off ((idx + 1) &&& mask) fuel

/-- Post-growth probe & insert specification for `lk_rep_cache_insert` on a table `(es, mask, len,
slots)` of size `cap = mask + 1`. -/
@[expose] def lkRepInsertAfterGrowSpec (rt c key : BitVec 64) (off : BitVec 32) (val : BitVec 64)
    (m : Mem 64) (Q : Tup Val [i64] → Mem 64 → Prop) : Prop :=
  ∃ (es mask len : BitVec 64) (slots : List LkRepEntryVal) (R : Mem 64 → Prop),
    mask.toNat + 1 = slots.length ∧
    slots.length * 24 < 2 ^ 64 ∧
    (cell64 (c + 384#64) es ⋆ cell64 (c + 392#64) mask ⋆ cell64 (c + 400#64) len ⋆
     lkRepEntriesMem es slots ⋆ R) m ∧
    match lkRepProbeInsert slots mask.toNat key off
        ((lkRepHash key off &&& mask).toNat) slots.length with
    | none => Q (0#64, ()) m
    | some (idx, none) =>
      lkIncSpec (val, ()) m
        (fun _ m1 =>
          ∃ R1 : Mem 64 → Prop,
            (cell64 (c + 384#64) es ⋆ cell64 (c + 392#64) mask ⋆ cell64 (c + 400#64) len ⋆
             lkRepEntriesMem es slots ⋆ R1) m1 ∧
            ∀ m2,
              (cell64 (c + 384#64) es ⋆ cell64 (c + 392#64) mask ⋆
               cell64 (c + 400#64) (len + 1#64) ⋆
               lkRepEntriesMem es (slots.set idx ⟨key, off, 0#32, val⟩) ⋆ R1) m2 →
              Q (1#64, ()) m2)
        (fun _ _ _ _ => False)
    | some (idx, some oldV) =>
      lkIncSpec (val, ()) m
        (fun _ m1 =>
          ∃ R1 : Mem 64 → Prop,
            (cell64 (c + 384#64) es ⋆ cell64 (c + 392#64) mask ⋆ cell64 (c + 400#64) len ⋆
             lkRepEntriesMem es slots ⋆ R1) m1 ∧
            ∀ m2,
              (cell64 (c + 384#64) es ⋆ cell64 (c + 392#64) mask ⋆ cell64 (c + 400#64) len ⋆
               lkRepEntriesMem es
                 (slots.set idx ⟨key, off, (slots[idx]?.map (·.pad)).getD 0#32, val⟩) ⋆ R1) m2 →
              lkDecCoreSpec (rt, oldV, ()) m2
                (fun _ m3 => Q (1#64, ()) m3) (fun _ _ _ _ => False))
        (fun _ _ _ _ => False)

/-- Full WP specification of `lk_rep_cache_insert(rt, c, key, off, val)`: handles `key == 0`,
automatic load-factor growth via `lk_rep_cache_grow`, empty-slot insertion (`lk_inc(val)` +
`len + 1`), duplicate-key overwrite (`lk_inc` + `lk_dec`), and full-table fallback. -/
@[expose] def lkRepCacheInsertSpec : Spec [i64, i64, i64, i32, i64] [i64] :=
  fun (rt, c, key, off, val, ()) m Q _ =>
    if key = 0#64 then
      Q (0#64, ()) m
    else
      ∃ (mask len : BitVec 64) (R0 : Mem 64 → Prop),
        (cell64 (c + 392#64) mask ⋆ cell64 (c + 400#64) len ⋆ R0) m ∧
        if (mask + 1#64).ult ((len + 1#64) * 2#64) = true then
          lkRepCacheGrowSpec (rt, c, ()) m
            (fun (gr, ()) m1 =>
              if gr = 0#64 then Q (0#64, ()) m1
              else lkRepInsertAfterGrowSpec rt c key off val m1 Q)
            (fun _ _ _ _ => False)
        else
          lkRepInsertAfterGrowSpec rt c key off val m Q

private theorem lkRepCacheGrowSpec_mono {mh c : BitVec 64} {m : Mem 64}
    {Q1 Q2 : Tup Val [i64] → Mem 64 → Prop} {X1 X2}
    (h : lkRepCacheGrowSpec (mh, c, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkRepCacheGrowSpec (mh, c, ()) m Q2 X2 := by
  dsimp only [lkRepCacheGrowSpec] at h ⊢
  rcases h with ⟨oe, mask, oeSlots, regs, live, R, h1, h2, h3, h4, hm, hbr⟩
  refine ⟨oe, mask, oeSlots, regs, live, R, h1, h2, h3, h4, hm, ?_⟩
  by_cases hbig : 0x04000000 < oeSlots.length * 2
  · rw [ite_eq_left hbig] at hbr ⊢; exact himp _ _ hbr
  · rw [ite_eq_right hbig] at hbr ⊢
    rcases hbr with ⟨hfr, hOom, hOk⟩
    exact ⟨hfr, fun m1 ho hm1 => himp _ _ (hOom m1 ho hm1),
      fun ne ns r' l' nc m' a1 a2 a3 a4 a5 a6 =>
        himp _ _ (hOk ne ns r' l' nc m' a1 a2 a3 a4 a5 a6)⟩

theorem lk_rep_cache_insert_wp (Γ : Env)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hHash : Γ.Has "lk_rep_hash" lkRepHashSpec)
    (hGrow : Γ.Has "lk_rep_cache_grow" lkRepCacheGrowSpec) :
    ∀ xs m Q X, lkRepCacheInsertSpec xs m Q X →
      Func.wp Γ lk_rep_cache_insert.body xs m Q X := by
  dsimp [lk_rep_cache_insert]; rintro ⟨rt, c, key, off, val, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_rep_cache_insert_body; dsimp only [lkRepCacheInsertSpec] at hspec
  by_cases hk0 : key = 0#64
  · rw [ite_eq_left hk0] at hspec; subst hk0; sym => fsteps
  · rw [ite_eq_right hk0] at hspec
    rcases hspec with ⟨mask0, len0, R0, hm0, hbr0⟩
    sym =>
      fsteps_nogrp
      ftactic =>
        refine wp_join_state0 (α := Unit)
          (fun _ m1 => lkRepInsertAfterGrowSpec rt c key off val m1 Q) ?_ ?_
        · rintro _J _ m1 ⟨es, mask, len, slots, R, hcap, hmul_lt, hm1, hres⟩
          dsimp only [Blocks.get]
          clear hm0
          have hcapBv : (mask + 1#64).toNat = slots.length := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
            exact hcap
          have hmask_le : mask.toNat < slots.length := by omega
          sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_call_of_spec; apply hHash; dsimp only [vals, Arg.val, lkRepHashSpec]
              sym =>
                fsteps_nogrp
                ftactic =>
                  let idx0 := lkRepHash key off &&& mask
                  have hidx0_lt : idx0.toNat < slots.length := by
                    dsimp [idx0]
                    have := @Nat.and_le_right (lkRepHash key off).toNat mask.toNat
                    omega
                  refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
                    (fun st => (st.1, st.2, ())) (fun st => slots.length - st.2.toNat)
                    (fun st => st.1.toNat < slots.length ∧ st.2.toNat ≤ slots.length ∧
                      lkRepProbeInsert slots mask.toNat key off st.1.toNat
                        (slots.length - st.2.toNat) =
                      lkRepProbeInsert slots mask.toNat key off idx0.toNat slots.length)
                    (fun _ => Eq m1) emp
                    (fun _L hL => hL (idx0, 0#64) m1 ⟨hidx0_lt, Nat.zero_le _, rfl⟩
                      (by rw [sep_emp]))
                    fun _L st m2 ⟨hidx_lt, hstep_le, hprobe_eq⟩ hm2 ih => ?_
                  rcases st with ⟨idx, step⟩
                  rw [sep_emp] at hm2; subst hm2
                  dsimp only [Blocks.get] at hidx_lt hstep_le hprobe_eq ⊢
                  by_cases hlt : step.toNat < slots.length
                  · have hult : step.ult (mask + 1#64) = true := by
                      unfold BitVec.ult; rw [hcapBv]; simp [hlt]
                    have hmul : idx * 24#64 = BitVec.ofNat 64 (idx.toNat * 24) := by
                      apply BitVec.eq_of_toNat_eq
                      rw [BitVec.toNat_mul, show (24#64 : BitVec 64).toNat = 24 from rfl,
                        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                    let ent := slots[idx.toNat]
                    have hsp : (ent.atPtr (es + idx * 24#64) ⋆
                        (lkRepEntriesMem es (slots.take idx.toNat) ⋆
                         lkRepEntriesMem (es + BitVec.ofNat 64 ((idx.toNat + 1) * 24))
                           (slots.drop (idx.toNat + 1)) ⋆
                         cell64 (c + 384#64) es ⋆ cell64 (c + 392#64) mask ⋆
                         cell64 (c + 400#64) len ⋆ R)) m1 := by
                      have ht := hm1
                      rw [lkRepEntriesMem_split_at es slots idx.toNat hidx_lt, ← hmul] at ht
                      sep_ac ht
                    unfold LkRepEntryVal.atPtr at hsp
                    have hrem_eq : slots.length - step.toNat =
                        (slots.length - (step.toNat + 1)) + 1 := by omega
                    rw [hrem_eq] at hprobe_eq
                    conv at hprobe_eq => lhs; unfold lkRepProbeInsert
                    have hget : slots[idx.toNat]? = some ent := List.getElem?_eq_getElem hidx_lt
                    rw [hget] at hprobe_eq
                    conv at hprobe_eq => lhs; dsimp only
                    by_cases hek0 : ent.key = 0#64
                    · rw [ite_eq_left hek0] at hprobe_eq
                      dsimp only [idx0] at hprobe_eq
                      rw [← hprobe_eq] at hres
                      clear ih hm1
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
                          refine lkIncSpec_mono hres (fun _ m3 ⟨R1, hm3, hcont⟩ => ?_)
                          have hsp3 : (ent.atPtr (es + idx * 24#64) ⋆
                              (lkRepEntriesMem es (slots.take idx.toNat) ⋆
                               lkRepEntriesMem (es + BitVec.ofNat 64 ((idx.toNat + 1) * 24))
                                 (slots.drop (idx.toNat + 1)) ⋆
                               cell64 (c + 384#64) es ⋆ cell64 (c + 392#64) mask ⋆
                               cell64 (c + 400#64) len ⋆ R1)) m3 := by
                            have ht := hm3
                            rw [lkRepEntriesMem_split_at es slots idx.toNat hidx_lt, ← hmul] at ht
                            sep_ac ht
                          unfold LkRepEntryVal.atPtr at hsp3
                          clear hm3 hsp
                          sym =>
                            fsteps
                            tactic =>
                              rename_i hm4
                              have hset_eq : slots.set idx.toNat ⟨key, off, 0#32, val⟩ =
                                  slots.take idx.toNat ++
                                  ⟨key, off, 0#32, val⟩ :: slots.drop (idx.toNat + 1) :=
                                list_set_eq_take_cons_drop _ _ _ hidx_lt
                              rw [hset_eq, lkRepEntriesMem_append_local,
                                List.length_take_of_le (by omega), lkRepEntriesMem,
                                addr_off_add, show idx.toNat * 24 + 24 =
                                  (idx.toNat + 1) * 24 by omega, ← hmul]
                              unfold LkRepEntryVal.atPtr; dsimp only
                              sep_ac hm4
                    · rw [ite_eq_right hek0] at hprobe_eq
                      by_cases hmatch : ent.key = key ∧ ent.offset = off
                      · rw [ite_eq_left hmatch] at hprobe_eq
                        dsimp only [idx0] at hprobe_eq
                        rw [← hprobe_eq] at hres
                        rcases hmatch with ⟨hekeq, heoeq⟩
                        clear ih hm1
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine wp_join_state0 (α := Unit) (fun _ _ => False)
                              (fun _ _ _ hf => False.elim hf) (fun _ _ => ?_)
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
                                refine lkIncSpec_mono hres (fun _ m3 ⟨R1, hm3, hcont⟩ => ?_)
                                have hsp3 : (ent.atPtr (es + idx * 24#64) ⋆
                                    (lkRepEntriesMem es (slots.take idx.toNat) ⋆
                                     lkRepEntriesMem (es + BitVec.ofNat 64 ((idx.toNat + 1) * 24))
                                       (slots.drop (idx.toNat + 1)) ⋆
                                     cell64 (c + 384#64) es ⋆ cell64 (c + 392#64) mask ⋆
                                     cell64 (c + 400#64) len ⋆ R1)) m3 := by
                                  have ht := hm3
                                  rw [lkRepEntriesMem_split_at es slots idx.toNat hidx_lt,
                                    ← hmul] at ht
                                  sep_ac ht
                                unfold LkRepEntryVal.atPtr at hsp3
                                clear hm3 hsp
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    rename_i m4 hm4
                                    let pad0 := (slots[idx.toNat]?.map (·.pad)).getD 0#32
                                    have hm4' :
                                        (cell64 (c + 384#64) es ⋆ cell64 (c + 392#64) mask ⋆
                                         cell64 (c + 400#64) len ⋆
                                         lkRepEntriesMem es
                                           (slots.set idx.toNat ⟨key, off, pad0, val⟩) ⋆
                                         R1) m4 := by
                                      have hset_eq :
                                          slots.set idx.toNat ⟨key, off, pad0, val⟩ =
                                          slots.take idx.toNat ++
                                          ⟨key, off, pad0, val⟩ :: slots.drop (idx.toNat + 1) :=
                                        list_set_eq_take_cons_drop _ _ _ hidx_lt
                                      have hpad_eq : pad0 = ent.pad := by
                                        dsimp only [pad0]; rw [hget]; rfl
                                      rw [hset_eq, hpad_eq, lkRepEntriesMem_append_local,
                                        List.length_take_of_le (by omega), lkRepEntriesMem,
                                        addr_off_add, show idx.toNat * 24 + 24 =
                                          (idx.toNat + 1) * 24 by omega, ← hmul]
                                      unfold LkRepEntryVal.atPtr; dsimp only
                                      rw [← hekeq, ← heoeq]
                                      sep_ac hm4
                                    apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                                    refine lkDecCoreSpec_mono (hcont m4 hm4') (fun _ m5 hQ5 => ?_)
                                    sym => fsteps
                      · rw [ite_eq_right hmatch] at hprobe_eq
                        have hstep1 : (step + 1#64).toNat = step.toNat + 1 := by
                          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                            Nat.mod_eq_of_lt (by omega)]
                        have hnidx : ((idx + 1#64) &&& mask).toNat =
                            (idx.toNat + 1) &&& mask.toNat := by
                          rw [BitVec.toNat_and, BitVec.toNat_add,
                            show (1#64 : BitVec 64).toNat = 1 from rfl,
                            Nat.mod_eq_of_lt (by omega)]
                        have hnidx_lt : ((idx + 1#64) &&& mask).toNat < slots.length := by
                          rw [hnidx]
                          have := @Nat.and_le_right (idx.toNat + 1) mask.toNat; omega
                        have hih_next : _L ((idx + 1#64) &&& mask, step + 1#64, ()) m1 :=
                          ih ((idx + 1#64) &&& mask, step + 1#64) m1
                            (by dsimp only; rw [hstep1]; omega)
                            ⟨hnidx_lt, by rw [hstep1]; omega,
                              by rw [hstep1, hnidx]; exact hprobe_eq⟩
                            (by rw [sep_emp])
                        clear ih hm1
                        by_cases hkeq : ent.key = key
                        · have hone : ent.offset ≠ off := fun ho => hmatch ⟨hkeq, ho⟩
                          sym => fsteps
                        · sym => fsteps
                  · have hult : step.ult (mask + 1#64) = false := by
                      unfold BitVec.ult; rw [hcapBv]; simp [hlt]
                    have hsub0 : slots.length - step.toNat = 0 := by omega
                    rw [hsub0] at hprobe_eq
                    conv at hprobe_eq => lhs; unfold lkRepProbeInsert
                    dsimp only [idx0] at hprobe_eq
                    rw [← hprobe_eq] at hres
                    dsimp only at hres
                    clear ih
                    sym => fsteps
        · intro J hJ
          by_cases hneed : (mask0 + 1#64).ult ((len0 + 1#64) * 2#64) = true
          · rw [ite_eq_left hneed] at hbr0
            have hneed_nat : (mask0 + 1).toNat < ((len0 + 1) * 2).toNat := by
              unfold BitVec.ult at hneed; simpa using hneed
            sym =>
              fsteps_nogrp
              ftactic =>
                apply wp_call_of_spec; apply hGrow; dsimp only [vals, Arg.val]
                refine lkRepCacheGrowSpec_mono hbr0 (fun (gr, ()) m1 hg1 => ?_)
                by_cases hgr0 : gr = 0#64
                · rw [ite_eq_left hgr0] at hg1; subst hgr0; sym => fsteps
                · rw [ite_eq_right hgr0] at hg1
                  have hJ1 : J () m1 := hJ () m1 hg1
                  sym => fsteps; tactic => exact hJ1
          · have hneedf : (mask0 + 1#64).ult ((len0 + 1#64) * 2#64) = false :=
              Bool.eq_false_iff.mpr hneed
            have hneed_nat : ¬ ((mask0 + 1).toNat < ((len0 + 1) * 2).toNat) := by
              unfold BitVec.ult at hneedf; simpa using hneedf
            rw [ite_eq_right hneed] at hbr0
            have hJ0 : J () m := hJ () m hbr0
            sym => fsteps; tactic => exact hJ0

/-! ## 4. `Core/Expr.lean` Helpers (`lit_eq`, `is_atomic`, `get_app_fn`, `get_app_num_args`) -/

@[expose] def lkLitEqSpec : Spec [i64, i64, i64] [i32] :=
  fun (pool, a, b, ()) m Q _ =>
    if a = b then Q (1#32, ()) m
    else
      isTaggedScalar a = false ∧ isTaggedScalar b = false ∧
      ∃ (hdrA hdrB : LeanObjHdr) (pa pb : BitVec 64) (Fa Fb : Mem 64 → Prop),
        (LeanObjHdr.bytesRep.atPtr a hdrA ⋆ cell64 (a + 8#64) pa ⋆ Fa) m ∧
        (LeanObjHdr.bytesRep.atPtr b hdrB ⋆ cell64 (b + 8#64) pb ⋆ Fb) m ∧
        if hdrA.tag ≠ hdrB.tag then Q (0#32, ()) m
        else if hdrA.tag = 0#8 then
          lkNatBeqSpec (pool, pa, pb, ()) m
            (fun (r, ()) m' => Q (if r ≠ 0#64 then 1#32 else 0#32, ()) m')
            (fun _ _ _ _ => False)
        else
          lkStringEqSpec (pa, pb, ()) m Q (fun _ _ _ _ => False)

private theorem lkNatBeqSpec_mono {pool a b : BitVec 64} {m : Mem 64}
    {Q1 Q2 : Tup Val [i64] → Mem 64 → Prop} {X1 X2}
    (h : lkNatBeqSpec (pool, a, b, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkNatBeqSpec (pool, a, b, ()) m Q2 X2 := by
  dsimp only [lkNatBeqSpec] at h ⊢
  rcases h with ⟨na, nb, h1, h2, hQ⟩; exact ⟨na, nb, h1, h2, himp _ _ hQ⟩

private theorem u8_setWidth32_eq_iff_local (a b : BitVec 8) :
    a.setWidth 32 = b.setWidth 32 ↔ a = b := by
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    have ht := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by have := a.isLt; omega : a.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by have := b.isLt; omega : b.toNat < 2 ^ 32)] at ht
    exact ht
  · intro h; subst h; rfl

theorem lk_lit_eq_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hStrEq : Γ.Has "lk_string_eq" lkStringEqSpec)
    (hNatBeq : Γ.Has "lk_nat_beq" lkNatBeqSpec) :
    ∀ xs m Q X, lkLitEqSpec xs m Q X → Func.wp Γ lk_lit_eq.body xs m Q X := by
  dsimp [lk_lit_eq]; rintro ⟨pool, a, b, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_lit_eq_body; dsimp only [lkLitEqSpec] at hspec
  by_cases hab : a = b
  · rw [ite_eq_left hab] at hspec; subst hab; sym => fsteps
  · rw [ite_eq_right hab] at hspec
    rcases hspec with ⟨hnsa, hnsb, hdrA, hdrB, pa, pb, Fa, Fb, hma, hmb, hbr⟩
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
        rw [ite_eq_right (by simp [hnsa])]
        refine ⟨hdrA, cell64 (a + 8#64) pa ⋆ Fa, by sep_ac hma, ?_⟩
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
            rw [ite_eq_right (by simp [hnsb])]
            refine ⟨hdrB, cell64 (b + 8#64) pb ⋆ Fb, by sep_ac hmb, ?_⟩
            by_cases hteq : hdrA.tag = hdrB.tag
            · have h32eq : hdrA.tag.setWidth 32 = hdrB.tag.setWidth 32 := by rw [hteq]
              rw [ite_eq_right (fun hn => hn hteq)] at hbr
              by_cases h0 : hdrA.tag = 0#8
              · have h032 : hdrA.tag.setWidth 32 = 0#32 := by rw [h0]; rfl
                rw [ite_eq_left h0] at hbr
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_join_state1 (α := BitVec 32) (t := i32) (fun v => v)
                      (fun v m' => Q (v, ()) m') (fun _J v m' hv => hv) (fun J hJ => ?_)
                    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
                    refine ⟨pa, LeanObjHdr.bytesRep.atPtr a hdrA ⋆ Fa,
                      by rw [bv64_add_off0]; sep_ac hma, ?_⟩
                    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
                    refine ⟨pb, LeanObjHdr.bytesRep.atPtr b hdrB ⋆ Fb,
                      by rw [bv64_add_off0]; sep_ac hmb, ?_⟩
                    apply wp_call_of_spec; apply hNatBeq; dsimp only [vals, Arg.val]
                    refine lkNatBeqSpec_mono hbr (fun (r, ()) m' hQ' => ?_)
                    by_cases hr0 : r = 0#64
                    · subst hr0; rw [ite_eq_right (fun hn => hn rfl)] at hQ'
                      have hJ0 : J (0#32, ()) m' := hJ 0#32 m' hQ'
                      sym => fsteps; tactic => exact hJ0
                    · rw [ite_eq_left hr0] at hQ'
                      have hJ1 : J (1#32, ()) m' := hJ 1#32 m' hQ'
                      sym => fsteps; tactic => exact hJ1
              · have h032 : hdrA.tag.setWidth 32 ≠ 0#32 := fun he =>
                  h0 ((u8_setWidth32_eq_iff_local hdrA.tag 0#8).mp he)
                rw [ite_eq_right h0] at hbr
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
                    refine ⟨pa, LeanObjHdr.bytesRep.atPtr a hdrA ⋆ Fa,
                      by rw [bv64_add_off0]; sep_ac hma, ?_⟩
                    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
                    refine ⟨pb, LeanObjHdr.bytesRep.atPtr b hdrB ⋆ Fb,
                      by rw [bv64_add_off0]; sep_ac hmb, ?_⟩
                    apply wp_call_of_spec; apply hStrEq; dsimp only [vals, Arg.val]; exact hbr
            · have h32ne : hdrA.tag.setWidth 32 ≠ hdrB.tag.setWidth 32 := fun he =>
                hteq ((u8_setWidth32_eq_iff_local hdrA.tag hdrB.tag).mp he)
              rw [ite_eq_left hteq] at hbr
              sym => fsteps

@[expose] def lkExprIsAtomicSpec : Spec [i64] [i32] :=
  fun (e, ()) m Q _ =>
    lkObjTagSpec (e, ()) m
      (fun (t, ()) m' => Q (if t.toNat ≤ 4 ∨ t = 9#32 then 1#32 else 0#32, ()) m')
      (fun _ _ _ _ => False)

theorem lk_expr_is_atomic_wp (Γ : Env) (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) :
    ∀ xs m Q X, lkExprIsAtomicSpec xs m Q X →
      Func.wp Γ lk_expr_is_atomic.body xs m Q X := by
  dsimp [lk_expr_is_atomic]; rintro ⟨e, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_expr_is_atomic_body; dsimp only [lkExprIsAtomicSpec] at hspec
  apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
  refine lkObjTagSpec_mono hspec (fun (t, ()) m' hQ => ?_)
  by_cases hle : t.toNat ≤ 4
  · have hule : t.ule 4#32 = true := by unfold BitVec.ule; simp [hle]
    rw [ite_eq_left (Or.inl hle)] at hQ; sym => fsteps
  · have hule : t.ule 4#32 = false := by unfold BitVec.ule; simp [hle]
    by_cases h9 : t = 9#32
    · rw [ite_eq_left (Or.inr h9)] at hQ; subst h9; sym => fsteps
    · rw [ite_eq_right (not_or.mpr ⟨hle, h9⟩)] at hQ; sym => fsteps

/-- Pure app-spine walk returning head for `LkExpr`. -/
@[expose] def lkExprAppHead : LkExpr → LkExpr
  | .app f _ => lkExprAppHead f
  | e => e

/-- Pure app-spine walk returning argument count for `LkExpr`. -/
@[expose] def lkExprAppNumArgs : LkExpr → Nat
  | .app f _ => lkExprAppNumArgs f + 1
  | _ => 0

/-- Spine of `App` pointers in memory `m`: `k` leading `App` constructors ending at non-`App`
head `hd`. -/
@[expose] def lkAppSpineMem (m : Mem 64) : BitVec 64 → BitVec 64 → Nat → Prop
  | p, hd, 0 =>
    p = hd ∧ isTaggedScalar p = false ∧
    ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
      hdr.tag ≠ 5#8 ∧ (LeanObjHdr.bytesRep.atPtr p hdr ⋆ R) m
  | p, hd, k + 1 =>
    isTaggedScalar p = false ∧
    ∃ (hdr : LeanObjHdr) (fn : BitVec 64) (R : Mem 64 → Prop),
      hdr.tag = 5#8 ∧ (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) fn ⋆ R) m ∧
      lkAppSpineMem m fn hd k

@[expose] def lkExprGetAppFnSpec : Spec [i64] [i64] :=
  fun (e, ()) m Q _ =>
    ∃ (hd : BitVec 64) (k : Nat), lkAppSpineMem m e hd k ∧ Q (hd, ()) m

theorem lk_expr_get_app_fn_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkExprGetAppFnSpec xs m Q X →
      Func.wp Γ lk_expr_get_app_fn.body xs m Q X := by
  dsimp [lk_expr_get_app_fn]; rintro ⟨e, ⟨⟩⟩ m Q X ⟨hd, k, hsp, hQ⟩
  unfold Func.wp lk_expr_get_app_fn_body
  refine wp_while_record (ts := [i64]) (α := BitVec 64 × Nat)
    (fun st => (st.1, ())) (fun st => st.2)
    (fun st => lkAppSpineMem m st.1 hd st.2)
    (fun _ => Eq m) emp
    (fun _L hL => hL (e, k) m hsp (by rw [sep_emp]))
    fun _L st m1 hcur hm1 ih => ?_
  rcases st with ⟨cur, rem⟩
  rw [sep_emp] at hm1; subst hm1
  dsimp only [Blocks.get] at hcur ⊢
  cases rem with
  | zero =>
    rcases hcur with ⟨rfl, hns, hdr, R, hne5, hm⟩
    clear ih
    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
    rw [ite_eq_right (by simp [hns])]
    refine ⟨hdr, R, hm, ?_⟩
    have h32ne : hdr.tag.setWidth 32 ≠ 5#32 := fun he =>
      hne5 ((u8_setWidth32_eq_iff_local hdr.tag 5#8).mp he)
    sym => fsteps
  | succ rem' =>
    rcases hcur with ⟨hns, hdr, fn, R, h5, hm, hnext⟩
    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
    rw [ite_eq_right (by simp [hns])]
    refine ⟨hdr, cell64 (cur + 8#64) fn ⋆ R, by sep_ac hm, ?_⟩
    have h32eq : hdr.tag.setWidth 32 = 5#32 := by rw [h5]; rfl
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
        refine ⟨fn, LeanObjHdr.bytesRep.atPtr cur hdr ⋆ R,
          by rw [bv64_add_off0]; sep_ac hm, ?_⟩
        exact ih (fn, rem') m (Nat.lt_succ_self rem') hnext (by rw [sep_emp])

@[expose] def lkExprGetAppNumArgsSpec : Spec [i64] [i64] :=
  fun (e, ()) m Q _ =>
    ∃ (hd : BitVec 64) (k : Nat), lkAppSpineMem m e hd k ∧ Q (BitVec.ofNat 64 k, ()) m

theorem lk_expr_get_app_num_args_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkExprGetAppNumArgsSpec xs m Q X →
      Func.wp Γ lk_expr_get_app_num_args.body xs m Q X := by
  dsimp [lk_expr_get_app_num_args]; rintro ⟨e, ⟨⟩⟩ m Q X ⟨hd, k, hsp, hQ⟩
  unfold Func.wp lk_expr_get_app_num_args_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × Nat)
        (fun st => (st.1, st.2.1, ())) (fun st => st.2.2)
        (fun st => lkAppSpineMem m st.1 hd st.2.2 ∧
          st.2.1 + BitVec.ofNat 64 st.2.2 = BitVec.ofNat 64 k)
        (fun _ => Eq m) emp
        (fun _L hL => hL (e, 0#64, k) m ⟨hsp, by rw [BitVec.zero_add]⟩ (by rw [sep_emp]))
        fun _L st m1 ⟨hcur, hsum⟩ hm1 ih => ?_
      rcases st with ⟨cur, n, rem⟩
      rw [sep_emp] at hm1; subst hm1
      dsimp only [Blocks.get] at hcur hsum ⊢
      cases rem with
      | zero =>
        rcases hcur with ⟨rfl, hns, hdr, R, hne5, hm⟩
        have hnk : n = BitVec.ofNat 64 k := by simpa using hsum
        clear ih
        apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
        rw [ite_eq_right (by simp [hns])]
        refine ⟨hdr, R, hm, ?_⟩
        have h32ne : hdr.tag.setWidth 32 ≠ 5#32 := fun he =>
          hne5 ((u8_setWidth32_eq_iff_local hdr.tag 5#8).mp he)
        rw [hnk]; sym => fsteps
      | succ rem' =>
        rcases hcur with ⟨hns, hdr, fn, R, h5, hm, hnext⟩
        apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
        rw [ite_eq_right (by simp [hns])]
        refine ⟨hdr, cell64 (cur + 8#64) fn ⋆ R, by sep_ac hm, ?_⟩
        have h32eq : hdr.tag.setWidth 32 = 5#32 := by rw [h5]; rfl
        have hsum' : (n + 1#64) + BitVec.ofNat 64 rem' = BitVec.ofNat 64 k := by
          rw [BitVec.add_assoc, show 1#64 + BitVec.ofNat 64 rem' = BitVec.ofNat 64 (rem' + 1) by
            rw [Nat.add_comm, BitVec.ofNat_add]]
          exact hsum
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
            refine ⟨fn, LeanObjHdr.bytesRep.atPtr cur hdr ⋆ R,
              by rw [bv64_add_off0]; sep_ac hm, ?_⟩
            have hih := ih (fn, n + 1#64, rem') m (Nat.lt_succ_self rem') ⟨hnext, hsum'⟩
              (by rw [sep_emp])
            clear ih
            sym => fsteps

end

end LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
