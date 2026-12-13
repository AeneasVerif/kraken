/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Core.Name
public import LeanQbe.T.Examples.LeanKernel.Core.Level
public import LeanQbe.T.Examples.LeanKernel.Core.Expr
public import LeanQbe.T.Examples.LeanKernel.Core.Replace
public import LeanQbe.T.Examples.LeanKernel.Core.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsData
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel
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
# FrameCalc WP Proofs for `Expr.Data`, `Expr` Ctors, & 16-Slot `replace_cache` (`Core/ProofsExpr`)

`Γ`-parametric, `XPost := False`, `<= std3` FrameCalc WP soundness proofs for:
1. `Expr.Data` packing & accessors (`lk_expr_mk_data`, `lk_expr_mk_app_data`, `lk_expr_hash`,
   `lk_expr_approx_depth`, `lk_expr_has_{fvar,expr_mvar,level_mvar,level_param,mvar}`,
   `lk_expr_loose_bvar_range`, `lk_expr_has_loose_bvars`, `lk_expr_binder_info`,
   `lk_expr_let_nondep`).
2. `Expr` constructors (`lk_expr_mk_bvar`, `lk_expr_mk_app`), proving exact cached 64-bit
   `Expr.Data` matching `LkExpr.data` (and linked to `lkExpr_data_invariant`!).
3. 16-slot `LkReplaceCache` (`lk_is_likely_unshared`, `lk_rep_hash`, `lk_rep_cache_init`,
   `lk_rep_cache_lookup`) plus end-to-end two-zone soundness corollary
   `lk_rep_cache_lookup_twoZone_sound` composing `lk_rep_cache_lookup_wp` with
   `lkRepProbeLookup_sound` under `LkTwoZoneInv` and `ReplaceCacheInv`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Core.ProofsExpr

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.Replace
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel
open scoped LeanQbe.T.FC

public section

/-! ## 1. `Expr.Data` Packing & Accessor WP Proofs -/

theorem lkExprDataSpec_mono {e : BitVec 64} {m : Mem 64}
    {Q1 Q2 : Tup Val [i64] → Mem 64 → Prop} {X1 X2}
    (h : lkExprDataSpec (e, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkExprDataSpec (e, ()) m Q2 X2 := by
  rcases h with ⟨hdr, d, R, hm, hQ⟩
  exact ⟨hdr, d, R, hm, himp _ _ hQ⟩

theorem lk_expr_mk_data_wp (Γ : Env) :
    ∀ xs m Q X, lkExprMkDataSpec xs m Q X → Func.wp Γ lk_expr_mk_data.body xs m Q X := by
  dsimp [lk_expr_mk_data]; rintro ⟨h, bvr, depth, flags, ⟨⟩⟩ m Q X hQ
  unfold Func.wp lk_expr_mk_data_body; dsimp only [lkExprMkDataSpec] at hQ
  have hbvr : BitVec.ofNat 64 bvr.toNat = bvr :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bvr.isLt])
  have hdp : depth.setWidth 64 = BitVec.ofNat 64 depth.toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [ProofsNameLevel.bv32_setWidth64_toNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := depth.isLt; omega)]
  by_cases hgtD : lkExprMaxDepth < depth.toNat
  · have hgtD' : (255#32 : BitVec 32).ult depth = true := by
      unfold BitVec.ult; unfold lkExprMaxDepth at hgtD; simp [hgtD]
    by_cases hgtB : lkExprMaxBvr < bvr.toNat
    · have hgtB' : (0xFFFFF#64 : BitVec 64).ult bvr = true := by
        unfold BitVec.ult; unfold lkExprMaxBvr at hgtB; simp [hgtB]
      have hres :
          (((h.setWidth 64 ||| ((255#32 : BitVec 32).setWidth 64 <<< (32 : BitVec 64))) |||
            ((flags &&& 15#32).setWidth 64 <<< (40 : BitVec 64))) |||
            ((0xFFFFF#64 : BitVec 64) <<< (44 : BitVec 64))) =
          lkExprMkDataFlags h bvr.toNat depth.toNat flags := by
        unfold lkExprMkDataFlags; dsimp only; rw [ite_eq_left hgtD, ite_eq_left hgtB]; rfl
      generalize lkExprMkDataFlags h bvr.toNat depth.toNat flags = res at hQ hres
      sym => fsteps; tactic => exact hres ▸ hQ
    · have hgtB' : (0xFFFFF#64 : BitVec 64).ult bvr = false := by
        unfold BitVec.ult; unfold lkExprMaxBvr at hgtB; simp [hgtB]
      have hres :
          (((h.setWidth 64 ||| ((255#32 : BitVec 32).setWidth 64 <<< (32 : BitVec 64))) |||
            ((flags &&& 15#32).setWidth 64 <<< (40 : BitVec 64))) |||
            (bvr <<< (44 : BitVec 64))) =
          lkExprMkDataFlags h bvr.toNat depth.toNat flags := by
        unfold lkExprMkDataFlags; dsimp only; rw [ite_eq_left hgtD, ite_eq_right hgtB, hbvr]; rfl
      generalize lkExprMkDataFlags h bvr.toNat depth.toNat flags = res at hQ hres
      sym => fsteps; tactic => exact hres ▸ hQ
  · have hgtD' : (255#32 : BitVec 32).ult depth = false := by
      unfold BitVec.ult; unfold lkExprMaxDepth at hgtD; simp [hgtD]
    by_cases hgtB : lkExprMaxBvr < bvr.toNat
    · have hgtB' : (0xFFFFF#64 : BitVec 64).ult bvr = true := by
        unfold BitVec.ult; unfold lkExprMaxBvr at hgtB; simp [hgtB]
      have hres :
          (((h.setWidth 64 ||| (depth.setWidth 64 <<< (32 : BitVec 64))) |||
            ((flags &&& 15#32).setWidth 64 <<< (40 : BitVec 64))) |||
            ((0xFFFFF#64 : BitVec 64) <<< (44 : BitVec 64))) =
          lkExprMkDataFlags h bvr.toNat depth.toNat flags := by
        unfold lkExprMkDataFlags; dsimp only; rw [ite_eq_right hgtD, ite_eq_left hgtB, hdp]; rfl
      generalize lkExprMkDataFlags h bvr.toNat depth.toNat flags = res at hQ hres
      sym => fsteps; tactic => exact hres ▸ hQ
    · have hgtB' : (0xFFFFF#64 : BitVec 64).ult bvr = false := by
        unfold BitVec.ult; unfold lkExprMaxBvr at hgtB; simp [hgtB]
      have hres :
          (((h.setWidth 64 ||| (depth.setWidth 64 <<< (32 : BitVec 64))) |||
            ((flags &&& 15#32).setWidth 64 <<< (40 : BitVec 64))) |||
            (bvr <<< (44 : BitVec 64))) =
          lkExprMkDataFlags h bvr.toNat depth.toNat flags := by
        unfold lkExprMkDataFlags; dsimp only
        rw [ite_eq_right hgtD, ite_eq_right hgtB, hbvr, hdp]; rfl
      generalize lkExprMkDataFlags h bvr.toNat depth.toNat flags = res at hQ hres
      sym => fsteps; tactic => exact hres ▸ hQ

theorem lk_expr_mk_app_data_wp (Γ : Env) (hMix32 : Γ.Has "lk_mix_hash32" lkMixHash32Spec) :
    ∀ xs m Q X, lkExprMkAppDataSpec xs m Q X → Func.wp Γ lk_expr_mk_app_data.body xs m Q X := by
  dsimp [lk_expr_mk_app_data]; rintro ⟨fData, aData, ⟨⟩⟩ m Q X hQ
  unfold Func.wp lk_expr_mk_app_data_body; dsimp only [lkExprMkAppDataSpec] at hQ
  let fd := (fData >>> (32 : BitVec 64)) &&& 255#64
  let ad := (aData >>> (32 : BitVec 64)) &&& 255#64
  let md := if fd.toNat > ad.toNat then fd else ad
  let d := if md.toNat < 254 then md + 1#64 else 255#64
  let fb := fData >>> (44 : BitVec 64)
  let ab := aData >>> (44 : BitVec 64)
  let bvr := if fb.toNat > ab.toNat then fb else ab
  have hres :
      ((((lkMixHash32 (fData.setWidth 32) (aData.setWidth 32)).setWidth 64 |||
         (d <<< (32 : BitVec 64))) |||
        ((fData ||| aData) &&& 0x00000F0000000000#64)) |||
       (bvr <<< (44 : BitVec 64))) = lkExprMkAppData fData aData := rfl
  generalize lkExprMkAppData fData aData = res at hQ hres
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
        (fun v m1 => v = md ∧ m = m1) ?_ ?_
      · rintro _J1 v1 _ ⟨hv1, rfl⟩; subst hv1; simp only [Blocks.get]
        refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
          (fun v m2 => v = d ∧ m = m2) ?_ ?_
        · rintro _J2 v2 _ ⟨hv2, rfl⟩; subst hv2; simp only [Blocks.get]
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
                (fun v m3 => v = bvr ∧ m = m3) ?_ ?_
              · rintro _J3 v3 _ ⟨hv3, rfl⟩; subst hv3; simp only [Blocks.get]
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    apply wp_call_of_spec; apply hMix32; dsimp only [vals, Arg.val, lkMixHash32Spec]
                    sym => fsteps; tactic => exact hres ▸ hQ
              · intro J3 hJ3
                by_cases hb : fb.toNat > ab.toNat
                · have hult : ab.ult fb = true := by unfold BitVec.ult; simp [hb]
                  have hbv : fb = bvr := by simp [bvr, hb]
                  exact FC.Head.head_wp_cmp_ugt rfl rfl
                    ⟨fun _ => hJ3 fb m ⟨hbv, rfl⟩,
                     fun hf => absurd (hult.symm.trans hf) (by decide)⟩
                · have hult : ab.ult fb = false := by unfold BitVec.ult; simp [hb]
                  have hbv : ab = bvr := by simp [bvr, hb]
                  exact FC.Head.head_wp_cmp_ugt rfl rfl
                    ⟨fun ht => absurd (ht.symm.trans hult) (by decide),
                     fun _ => hJ3 ab m ⟨hbv, rfl⟩⟩
        · intro J2 hJ2
          by_cases hd : md.toNat < 254
          · have hult : md.ult 254#64 = true := by unfold BitVec.ult; simp [hd]
            have hdv : md + 1#64 = d := by simp [d, hd]
            exact FC.Head.head_wp_cmp_ult rfl rfl
              ⟨fun _ => FC.Head.head_wp_add rfl rfl (hJ2 (md + 1#64) m ⟨hdv, rfl⟩),
               fun hf => absurd (hult.symm.trans hf) (by decide)⟩
          · have hult : md.ult 254#64 = false := by unfold BitVec.ult; simp [hd]
            have hdv : (255#64 : BitVec 64) = d := by simp [d, hd]
            exact FC.Head.head_wp_cmp_ult rfl rfl
              ⟨fun ht => absurd (ht.symm.trans hult) (by decide),
               fun _ => hJ2 255#64 m ⟨hdv, rfl⟩⟩
      · intro J1 hJ1
        by_cases hfa : fd.toNat > ad.toNat
        · have hult : ad.ult fd = true := by unfold BitVec.ult; simp [hfa]
          have hmv : fd = md := by simp [md, hfa]
          exact FC.Head.head_wp_cmp_ugt rfl rfl
            ⟨fun _ => hJ1 fd m ⟨hmv, rfl⟩, fun hf => absurd (hult.symm.trans hf) (by decide)⟩
        · have hult : ad.ult fd = false := by unfold BitVec.ult; simp [hfa]
          have hmv : ad = md := by simp [md, hfa]
          exact FC.Head.head_wp_cmp_ugt rfl rfl
            ⟨fun ht => absurd (ht.symm.trans hult) (by decide), fun _ => hJ1 ad m ⟨hmv, rfl⟩⟩

theorem lk_expr_hash_wp (Γ : Env) (hED : Γ.Has "lk_expr_data" lkExprDataSpec) :
    ∀ xs m Q X, lkExprHashSpec xs m Q X → Func.wp Γ lk_expr_hash.body xs m Q X := by
  dsimp [lk_expr_hash]; rintro ⟨e, ⟨⟩⟩ m Q X hspec; unfold Func.wp lk_expr_hash_body
  dsimp only [lkExprHashSpec] at hspec
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hED; dsimp only [vals, Arg.val]
      refine lkExprDataSpec_mono hspec ?_
      rintro ⟨d, ⟨⟩⟩ m' hQ; unfold lkDataHash at hQ; sym => fsteps

theorem lk_expr_approx_depth_wp (Γ : Env) (hED : Γ.Has "lk_expr_data" lkExprDataSpec) :
    ∀ xs m Q X, lkExprApproxDepthSpec xs m Q X → Func.wp Γ lk_expr_approx_depth.body xs m Q X := by
  dsimp [lk_expr_approx_depth]; rintro ⟨e, ⟨⟩⟩ m Q X hspec; unfold Func.wp lk_expr_approx_depth_body
  dsimp only [lkExprApproxDepthSpec] at hspec
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hED; dsimp only [vals, Arg.val]
      refine lkExprDataSpec_mono hspec ?_
      rintro ⟨d, ⟨⟩⟩ m' hQ; unfold lkDataApproxDepth at hQ
      sym => fsteps

theorem lk_expr_has_fvar_wp (Γ : Env) (hED : Γ.Has "lk_expr_data" lkExprDataSpec) :
    ∀ xs m Q X, lkExprHasFVarSpec xs m Q X → Func.wp Γ lk_expr_has_fvar.body xs m Q X := by
  dsimp [lk_expr_has_fvar]; rintro ⟨e, ⟨⟩⟩ m Q X hspec; unfold Func.wp lk_expr_has_fvar_body
  dsimp only [lkExprHasFVarSpec] at hspec
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hED; dsimp only [vals, Arg.val]
      refine lkExprDataSpec_mono hspec ?_
      rintro ⟨d, ⟨⟩⟩ m' hQ; unfold lkDataHasFVar at hQ
      sym =>
        fsteps
        tactic =>
          have h := bv64_bit_to_u32 d 40
          change Q ((((d >>> (40 : Nat)) &&& 1#64).setWidth 32), ()) m'
          rw [h]; exact hQ

theorem lk_expr_has_expr_mvar_wp (Γ : Env) (hED : Γ.Has "lk_expr_data" lkExprDataSpec) :
    ∀ xs m Q X, lkExprHasExprMVarSpec xs m Q X → Func.wp Γ lk_expr_has_expr_mvar.body xs m Q X := by
  dsimp [lk_expr_has_expr_mvar]; rintro ⟨e, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_expr_has_expr_mvar_body
  dsimp only [lkExprHasExprMVarSpec] at hspec
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hED; dsimp only [vals, Arg.val]
      refine lkExprDataSpec_mono hspec ?_
      rintro ⟨d, ⟨⟩⟩ m' hQ; unfold lkDataHasExprMVar at hQ
      sym =>
        fsteps
        tactic =>
          have h := bv64_bit_to_u32 d 41
          change Q ((((d >>> (41 : Nat)) &&& 1#64).setWidth 32), ()) m'
          rw [h]; exact hQ

theorem lk_expr_has_level_mvar_wp (Γ : Env) (hED : Γ.Has "lk_expr_data" lkExprDataSpec) :
    ∀ xs m Q X, lkExprHasLevelMVarSpec xs m Q X →
      Func.wp Γ lk_expr_has_level_mvar.body xs m Q X := by
  dsimp [lk_expr_has_level_mvar]; rintro ⟨e, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_expr_has_level_mvar_body; dsimp only [lkExprHasLevelMVarSpec] at hspec
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hED; dsimp only [vals, Arg.val]
      refine lkExprDataSpec_mono hspec ?_
      rintro ⟨d, ⟨⟩⟩ m' hQ; unfold lkDataHasLevelMVar at hQ
      sym =>
        fsteps
        tactic =>
          have h := bv64_bit_to_u32 d 42
          change Q ((((d >>> (42 : Nat)) &&& 1#64).setWidth 32), ()) m'
          rw [h]; exact hQ

theorem lk_expr_has_level_param_wp (Γ : Env) (hED : Γ.Has "lk_expr_data" lkExprDataSpec) :
    ∀ xs m Q X, lkExprHasLevelParamSpec xs m Q X →
      Func.wp Γ lk_expr_has_level_param.body xs m Q X := by
  dsimp [lk_expr_has_level_param]; rintro ⟨e, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_expr_has_level_param_body; dsimp only [lkExprHasLevelParamSpec] at hspec
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hED; dsimp only [vals, Arg.val]
      refine lkExprDataSpec_mono hspec ?_
      rintro ⟨d, ⟨⟩⟩ m' hQ; unfold lkDataHasLevelParam at hQ
      sym =>
        fsteps
        tactic =>
          have h := bv64_bit_to_u32 d 43
          change Q ((((d >>> (43 : Nat)) &&& 1#64).setWidth 32), ()) m'
          rw [h]; exact hQ

private theorem bv64_has_mvar_iff (d : BitVec 64) :
    (((d >>> (41 : BitVec 64)) &&& 3#64) ≠ 0#64) ↔
      (lkDataHasExprMVar d || lkDataHasLevelMVar d) = true := by
  unfold lkDataHasExprMVar lkDataHasLevelMVar
  have hbit : ∀ (k : Nat), k < 64 → (((d >>> k) &&& 1#64) == 1#64) = d.getLsbD k := fun k _ => by
    have heq : (d >>> k) &&& 1#64 = if d.getLsbD k then 1#64 else 0#64 := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      cases j with
      | zero => cases hx : d.getLsbD k <;> simp [hx]
      | succ m =>
        have h0 : (1#64 : BitVec 64).getLsbD (m + 1) = false :=
          (by decide : ∀ t : Fin 63, (1#64 : BitVec 64).getLsbD (t.val + 1) = false) ⟨m, by omega⟩
        cases d.getLsbD k <;> simp [BitVec.getLsbD_and, h0]
    rw [heq]; cases d.getLsbD k <;> rfl
  rw [hbit 41 (by decide), hbit 42 (by decide)]
  constructor
  · intro hne
    by_cases h41 : d.getLsbD 41 = true
    · simp [h41]
    · by_cases h42 : d.getLsbD 42 = true
      · simp [h42]
      · exfalso; apply hne; apply BitVec.eq_of_getLsbD_eq; intro i hi
        rw [BitVec.getLsbD_zero]
        change (((d >>> (41 : Nat)) &&& 3#64).getLsbD i) = false
        match i with
        | 0 =>
          rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
          simp only [show (41 : Nat) + 0 = 41 from rfl, Bool.eq_false_iff.mpr h41, Bool.false_and]
        | 1 =>
          rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
          simp only [show (41 : Nat) + 1 = 42 from rfl, Bool.eq_false_iff.mpr h42, Bool.false_and]
        | k + 2 =>
          have h3 : (3#64 : BitVec 64).getLsbD (k + 2) = false :=
            (by decide : ∀ t : Fin 62, (3#64 : BitVec 64).getLsbD (t.val + 2) = false) ⟨k, by omega⟩
          simp [BitVec.getLsbD_and, h3]
  · intro hor hz
    simp only [Bool.or_eq_true] at hor
    rcases hor with h41 | h42
    · have h0 := congrArg (fun x : BitVec 64 => x.getLsbD 0) hz
      change (((d >>> (41 : Nat)) &&& 3#64).getLsbD 0) = false at h0
      rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight] at h0
      simp only [show (41 : Nat) + 0 = 41 from rfl, h41] at h0; cases h0
    · have h1 := congrArg (fun x : BitVec 64 => x.getLsbD 1) hz
      change (((d >>> (41 : Nat)) &&& 3#64).getLsbD 1) = false at h1
      rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight] at h1
      simp only [show (41 : Nat) + 1 = 42 from rfl, h42] at h1; cases h1

theorem lk_expr_has_mvar_wp (Γ : Env) (hED : Γ.Has "lk_expr_data" lkExprDataSpec) :
    ∀ xs m Q X, lkExprHasMVarSpec xs m Q X → Func.wp Γ lk_expr_has_mvar.body xs m Q X := by
  dsimp [lk_expr_has_mvar]; rintro ⟨e, ⟨⟩⟩ m Q X hspec; unfold Func.wp lk_expr_has_mvar_body
  dsimp only [lkExprHasMVarSpec] at hspec
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hED; dsimp only [vals, Arg.val]
      refine lkExprDataSpec_mono hspec ?_
      rintro ⟨d, ⟨⟩⟩ m' hQ
      by_cases hm : (lkDataHasExprMVar d || lkDataHasLevelMVar d) = true
      · have hne := (bv64_has_mvar_iff d).mpr hm
        rw [ite_eq_left hm] at hQ; sym => fsteps
      · have hz : ((d >>> (41 : BitVec 64)) &&& 3#64) = 0#64 :=
          Classical.byContradiction (fun hne => hm ((bv64_has_mvar_iff d).mp hne))
        rw [ite_eq_right hm] at hQ; sym => fsteps

theorem lk_expr_loose_bvar_range_wp (Γ : Env) (hED : Γ.Has "lk_expr_data" lkExprDataSpec) :
    ∀ xs m Q X, lkExprLooseBVarRangeSpec xs m Q X →
      Func.wp Γ lk_expr_loose_bvar_range.body xs m Q X := by
  dsimp [lk_expr_loose_bvar_range]; rintro ⟨e, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_expr_loose_bvar_range_body; dsimp only [lkExprLooseBVarRangeSpec] at hspec
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hED; dsimp only [vals, Arg.val]
      refine lkExprDataSpec_mono hspec ?_
      rintro ⟨d, ⟨⟩⟩ m' hQ; unfold lkDataLooseBVarRange at hQ
      have heq : (d >>> (44 : BitVec 64)) = BitVec.ofNat 64 (d >>> (44 : Nat)).toNat :=
        BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)]; rfl)
      sym => fsteps; tactic => exact heq ▸ hQ

theorem lk_expr_has_loose_bvars_wp (Γ : Env) (hED : Γ.Has "lk_expr_data" lkExprDataSpec) :
    ∀ xs m Q X, lkExprHasLooseBVarsSpec xs m Q X →
      Func.wp Γ lk_expr_has_loose_bvars.body xs m Q X := by
  dsimp [lk_expr_has_loose_bvars]; rintro ⟨e, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_expr_has_loose_bvars_body; dsimp only [lkExprHasLooseBVarsSpec] at hspec
  sym =>
    fsteps
    ftactic =>
      apply wp_call_of_spec; apply hED; dsimp only [vals, Arg.val]
      refine lkExprDataSpec_mono hspec ?_
      rintro ⟨d, ⟨⟩⟩ m' hQ; unfold lkDataLooseBVarRange at hQ
      by_cases hnz : (d >>> (44 : Nat)).toNat ≠ 0
      · have hne : (d >>> (44 : BitVec 64)) ≠ 0#64 := fun hz =>
          hnz (by have := congrArg BitVec.toNat hz; exact this)
        rw [ite_eq_left hnz] at hQ; sym => fsteps
      · have hz : (d >>> (44 : BitVec 64)) = 0#64 :=
          BitVec.eq_of_toNat_eq (by change (d >>> (44 : Nat)).toNat = 0; omega)
        rw [ite_eq_right hnz] at hQ; sym => fsteps

private theorem bv8_setWidth32_eq_iff (a b : BitVec 8) :
    a.setWidth 32 = b.setWidth 32 ↔ a = b :=
  ⟨fun h => BitVec.eq_of_toNat_eq (by
    have ht := congrArg BitVec.toNat h
    have ha := a.isLt; have hb := b.isLt
    simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32)] at ht
    exact ht),
   fun h => by subst h; rfl⟩

theorem lk_expr_binder_info_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGetU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec) :
    ∀ xs m Q X, lkExprBinderInfoSpec xs m Q X → Func.wp Γ lk_expr_binder_info.body xs m Q X := by
  dsimp [lk_expr_binder_info]; rintro ⟨e, ⟨⟩⟩ m Q X ⟨hns, hdr, R, hbranch⟩
  unfold Func.wp lk_expr_binder_info_body
  by_cases hbi : hdr.tag = 6#8 ∨ hdr.tag = 7#8
  · rw [ite_eq_left hbi] at hbranch; rcases hbranch with ⟨bi, hm, hQ⟩
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
        rw [ite_eq_right (by rw [hns]; decide)]
        refine ⟨hdr, cell (t := i8) (e + 40#64) bi ⋆ R, sep_cast hm (by ac_rfl), ?_⟩
        have haddr : e + 8#64 + (32#32 : BitVec 32).setWidth 64 = e + 40#64 := by
          rw [BitVec.add_assoc]; rfl
        rcases hbi with h6 | h7
        · have ht6 : hdr.tag.setWidth 32 = 6#32 := by rw [h6]; rfl
          sym =>
            fsteps
            ftactic =>
              apply wp_call_of_spec; apply hGetU8; dsimp only [vals, Arg.val, lkCtorGetU8Spec]
              refine ⟨bi, LeanObjHdr.bytesRep.atPtr e hdr ⋆ R, ?_, hQ⟩
              change (cell (t := i8) (e + 8#64 + (32#32 : BitVec 32).setWidth 64) bi ⋆ _) m
              rw [haddr]; sep_ac hm
        · have ht7 : hdr.tag.setWidth 32 = 7#32 := by rw [h7]; rfl
          have hne6 : hdr.tag.setWidth 32 ≠ 6#32 := by rw [ht7]; decide
          sym =>
            fsteps
            ftactic =>
              apply wp_call_of_spec; apply hGetU8; dsimp only [vals, Arg.val, lkCtorGetU8Spec]
              refine ⟨bi, LeanObjHdr.bytesRep.atPtr e hdr ⋆ R, ?_, hQ⟩
              change (cell (t := i8) (e + 8#64 + (32#32 : BitVec 32).setWidth 64) bi ⋆ _) m
              rw [haddr]; sep_ac hm
  · rw [ite_eq_right hbi] at hbranch; rcases hbranch with ⟨hm, hQ⟩
    have ⟨hne6, hne7⟩ := not_or.mp hbi
    have htne6 : hdr.tag.setWidth 32 ≠ 6#32 := fun h =>
      hne6 ((bv8_setWidth32_eq_iff hdr.tag 6#8).mp h)
    have htne7 : hdr.tag.setWidth 32 ≠ 7#32 := fun h =>
      hne7 ((bv8_setWidth32_eq_iff hdr.tag 7#8).mp h)
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
        rw [ite_eq_right (by rw [hns]; decide)]
        refine ⟨hdr, R, hm, ?_⟩
        sym => fsteps

theorem lk_expr_let_nondep_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGetU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec) :
    ∀ xs m Q X, lkExprLetNondepSpec xs m Q X → Func.wp Γ lk_expr_let_nondep.body xs m Q X := by
  dsimp [lk_expr_let_nondep]; rintro ⟨e, ⟨⟩⟩ m Q X ⟨hns, hdr, R, hbranch⟩
  unfold Func.wp lk_expr_let_nondep_body
  by_cases h8 : hdr.tag = 8#8
  · rw [ite_eq_left h8] at hbranch; rcases hbranch with ⟨nd, hm, hQ⟩
    have ht8 : hdr.tag.setWidth 32 = 8#32 := by rw [h8]; rfl
    have haddr : e + 8#64 + (40#32 : BitVec 32).setWidth 64 = e + 48#64 := by
      rw [BitVec.add_assoc]; rfl
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
        rw [ite_eq_right (by rw [hns]; decide)]
        refine ⟨hdr, cell (t := i8) (e + 48#64) nd ⋆ R, sep_cast hm (by ac_rfl), ?_⟩
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hGetU8; dsimp only [vals, Arg.val, lkCtorGetU8Spec]
            refine ⟨nd, LeanObjHdr.bytesRep.atPtr e hdr ⋆ R, ?_, hQ⟩
            change (cell (t := i8) (e + 8#64 + (40#32 : BitVec 32).setWidth 64) nd ⋆ _) m
            rw [haddr]; sep_ac hm
  · rw [ite_eq_right h8] at hbranch; rcases hbranch with ⟨hm, hQ⟩
    have htne8 : hdr.tag.setWidth 32 ≠ 8#32 := fun h =>
      h8 ((bv8_setWidth32_eq_iff hdr.tag 8#8).mp h)
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
        rw [ite_eq_right (by rw [hns]; decide)]
        refine ⟨hdr, R, hm, ?_⟩
        sym => fsteps

/-! ## 2. `Expr` Constructor WP Proofs (`lk_expr_mk_bvar`, `lk_expr_mk_app`) -/

theorem lk_expr_mk_bvar_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hMix : Γ.Has "lk_mix_hash" lkMixHashSpec)
    (hMkData : Γ.Has "lk_expr_mk_data" lkExprMkDataSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec) :
    ∀ xs m Q X, lkExprMkBVarSpec xs m Q X → Func.wp Γ lk_expr_mk_bvar.body xs m Q X := by
  dsimp [lk_expr_mk_bvar]; rintro ⟨rt, idx, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_expr_mk_bvar_body; dsimp only [lkExprMkBVarSpec] at hspec
  by_cases hns : isTaggedScalar idx = false
  · rw [ite_eq_left hns] at hspec
    have hand0 := (isTaggedScalar_false_iff_and1_eq idx).mp hns
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine lkDecCoreSpec_mono hspec (fun _ m1 hQ1 => ?_)
        sym => fsteps
  · rw [ite_eq_right hns] at hspec
    have hsc : isTaggedScalar idx = true := by cases h : isTaggedScalar idx <;> simp_all
    have hand := (isTaggedScalar_iff_and1_ne idx).mp hsc
    by_cases hge : lkExprMaxBvr ≤ (lkUnbox idx).toNat
    · rw [ite_eq_left hge] at hspec
      have hge_nat : 1048575 ≤ (idx >>> (1 : Nat)).toNat := hge
      have hge' : (0xFFFFF#64 : BitVec 64).ule (idx >>> (1 : BitVec 64)) = true := by
        unfold BitVec.ule; unfold lkExprMaxBvr lkUnbox at hge
        change decide (0xFFFFF ≤ (idx >>> (1 : Nat)).toNat) = true
        exact decide_eq_true hge
      sym => fsteps
    · rw [ite_eq_right hge] at hspec; rcases hspec with ⟨regs, live, rm, R, hm, hQ⟩
      have hlt : (lkUnbox idx).toNat < 0xFFFFF := by unfold lkExprMaxBvr at hge; omega
      have hlt_nat : (idx >>> (1 : Nat)).toNat < 1048575 := hlt
      have hge' : (0xFFFFF#64 : BitVec 64).ule (idx >>> (1 : BitVec 64)) = false := by
        unfold BitVec.ule; unfold lkUnbox at hlt
        change decide (0xFFFFF ≤ (idx >>> (1 : Nat)).toNat) = false
        exact decide_eq_false (by omega)
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
          sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_call_of_spec; apply hMkData; dsimp only [vals, Arg.val, lkExprMkDataSpec]
              have hdata_eq :
                  lkExprMkDataFlags ((lkMixHash 7#64 (idx >>> 1)).setWidth 32)
                    ((idx >>> 1) + 1#64).toNat (0#32 : BitVec 32).toNat 0#32 =
                  (LkExpr.bvar (lkUnbox idx).toNat).data := by
                unfold LkExpr.data lkExprMkData lkExprFlagsWord lkUnbox
                have h1 : ((idx >>> (1 : Nat)) + 1#64).toNat = (idx >>> (1 : Nat)).toNat + 1 := by
                  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by unfold lkUnbox at hlt; omega)]
                have h2 : BitVec.ofNat 64 (idx >>> (1 : Nat)).toNat = idx >>> (1 : Nat) :=
                  BitVec.eq_of_toNat_eq
                    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])
                rw [h1]
                change lkExprMkDataFlags ((lkMixHash 7#64 (idx >>> (1 : Nat))).setWidth 32)
                  ((idx >>> (1 : Nat)).toNat + 1) 0 0#32 =
                  lkExprMkDataFlags
                    ((lkMixHash 7#64 (BitVec.ofNat 64 (idx >>> (1 : Nat)).toNat)).setWidth 32)
                  ((idx >>> (1 : Nat)).toNat + 1) 0 0#32
                rw [h2]
              sym =>
                fsteps_nogrp
                ftactic =>
                  apply wp_call_of_spec; apply hAlloc
                  dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
                  rw [ite_eq_right
                    (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
                  refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
                  rcases hres with ⟨rfl, hoom, hm1⟩ |
                      ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hcap16, hcap_al,
                       hp_fit, hnone, hm1⟩
                  · sym => fsteps; tactic => exact Or.inl ⟨rfl, hoom, hm1⟩
                  · have hcap_ge : 24 ≤ cap := hal_le
                    let rm' : LkRtMeta :=
                      { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
                    change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                      lkRtMetaMem rt rm' ⋆
                      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 1 8) ⋆
                      array64 (p + 8#64) [1#64] ⋆
                      region (p + 16#64) (cap - 16) ⋆ R) m1 at hm1
                    have hsp : region (p + 16#64) (cap - 16) =
                        (region (p + 16#64) 8 ⋆ region (p + 24#64) (cap - 24)) := by
                      rw [region_split_at (a := 8) (by omega) (by omega), addr_off_add]
                      rfl
                    rw [hsp] at hm1
                    obtain ⟨wd, hm2⟩ := sep_ex_l.mp (sep_mono
                      (fun _ hx => region_to_cell_bits (b := 8) hx)
                      (sep_cast hm1 (by ac_rfl) : (region (p + 16#64) 8 ⋆
                        (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                         lkRtMetaMem rt rm' ⋆
                         LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 1 8) ⋆
                         array64 (p + 8#64) [1#64] ⋆
                         region (p + 24#64) (cap - 24) ⋆ R)) m1))
                    change (cell64 (p + 16#64) wd ⋆
                      (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                       lkRtMetaMem rt rm' ⋆
                       LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 1 8) ⋆
                       array64 (p + 8#64) [1#64] ⋆
                       region (p + 24#64) (cap - 24) ⋆ R)) m1 at hm2
                    simp only [array64, sep_emp] at hm2
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
                        have ha0 : p + 8#64 + ((0 : BitVec 32).setWidth 64 <<< 3) = p + 8#64 := by
                          change p + 8#64 + 0#64 = p + 8#64; rw [BitVec.add_zero]
                        refine ⟨1#64, cell64 (p + 16#64) wd ⋆
                          MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                          lkRtMetaMem rt rm' ⋆
                          LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 1 8) ⋆
                          region (p + 24#64) (cap - 24) ⋆ R,
                          by rw [ha0]; sep_ac hm2, fun m2 hm3 => ?_⟩
                        rw [ha0] at hm3
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            apply wp_call_of_spec; apply hSetU64
                            dsimp only [vals, Arg.val, lkCtorSetU64Spec]
                            have ha8 : p + 8#64 + ((8 : BitVec 32).setWidth 64) = p + 16#64 := by
                              rw [BitVec.add_assoc]; rfl
                            refine ⟨wd, cell64 (p + 8#64) idx ⋆
                              MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                              lkRtMetaMem rt rm' ⋆
                              LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 1 8) ⋆
                              region (p + 24#64) (cap - 24) ⋆ R,
                              by rw [ha8]; sep_ac hm3, fun m3 hm4 => ?_⟩
                            rw [ha8] at hm4
                            sym =>
                              fsteps
                              tactic =>
                                right
                                refine ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac,
                                  hnone, ?_⟩
                                rw [← hdata_eq]; sep_ac hm4

theorem lk_expr_mk_app_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hED : Γ.Has "lk_expr_data" lkExprDataSpec)
    (hAppData : Γ.Has "lk_expr_mk_app_data" lkExprMkAppDataSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec) :
    ∀ xs m Q X, lkExprMkAppSpec xs m Q X → Func.wp Γ lk_expr_mk_app.body xs m Q X := by
  dsimp [lk_expr_mk_app]; rintro ⟨rt, fn, arg, ⟨⟩⟩ m Q X
    ⟨fHdr, aHdr, fData, aData, regs, live, rm, R, hfAt, haAt, hm, hOom, hQ⟩
  unfold Func.wp lk_expr_mk_app_body
  obtain ⟨Ff, hmF⟩ := hfAt
  obtain ⟨Fa, hmA⟩ := haAt
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hED; dsimp only [vals, Arg.val, lkExprDataSpec]
      refine ⟨fHdr, fData, Ff, hmF, ?_⟩
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hED; dsimp only [vals, Arg.val, lkExprDataSpec]
          refine ⟨aHdr, aData, Fa, hmA, ?_⟩
          sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_call_of_spec; apply hAppData; dsimp only [vals, Arg.val, lkExprMkAppDataSpec]
              sym =>
                fsteps_nogrp
                ftactic =>
                  apply wp_call_of_spec; apply hAlloc
                  dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
                  rw [ite_eq_right
                    (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
                  refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
                  rcases hres with ⟨rfl, hoom, hm1⟩ |
                      ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hcap16, hcap_al,
                       hp_fit, hnone, hm1⟩
                  · sym =>
                      fsteps_nogrp
                      ftactic =>
                        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                        refine lkDecCoreSpec_mono (hOom m1 hoom hm1)
                          (fun _ m2 hdec2 => ?_)
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                            refine lkDecCoreSpec_mono hdec2
                              (fun _ m3 hQ3 => ?_)
                            clear hQ; sym => fsteps
                  · have hcap_ge : 32 ≤ cap := hal_le
                    let rm' : LkRtMeta :=
                      { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
                    change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                        lkRtMetaMem rt rm' ⋆
                        LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 5 2 8) ⋆
                        array64 (p + 8#64) [1#64, 1#64] ⋆
                        region (p + 24#64) (cap - 24) ⋆ R) m1 at hm1
                    have hsp : region (p + 24#64) (cap - 24) =
                        (region (p + 24#64) 8 ⋆ region (p + 32#64) (cap - 32)) := by
                      rw [region_split_at (a := 8) (by omega) (by omega), addr_off_add]; rfl
                    rw [hsp] at hm1
                    let FKeep := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                      lkRtMetaMem rt rm' ⋆
                      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 5 2 8) ⋆
                      region (p + 32#64) (cap - 32) ⋆ R
                    obtain ⟨wd, hm2⟩ := sep_ex_l.mp (sep_mono
                      (fun _ hx => region_to_cell_bits (b := 8) hx)
                      (sep_cast hm1 (by dsimp only [FKeep]; ac_rfl) : (region (p + 24#64) 8 ⋆
                        (array64 (p + 8#64) [1#64, 1#64] ⋆ FKeep)) m1))
                    change (cell64 (p + 24#64) wd ⋆
                      (array64 (p + 8#64) [1#64, 1#64] ⋆ FKeep)) m1 at hm2
                    simp only [array64, sep_emp] at hm2
                    have h16 : p + 8#64 + 8 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
                    rw [h16] at hm2
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
                        have ha0 : p + 8#64 + ((0 : BitVec 32).setWidth 64 <<< 3) = p + 8#64 := by
                          change p + 8#64 + 0#64 = p + 8#64; rw [BitVec.add_zero]
                        refine ⟨1#64, cell64 (p + 16#64) 1#64 ⋆ cell64 (p + 24#64) wd ⋆ FKeep,
                          by rw [ha0]; sep_ac hm2, fun m2 hm3 => ?_⟩
                        rw [ha0] at hm3
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            apply wp_call_of_spec; apply hSet
                            dsimp only [vals, Arg.val, lkCtorSetSpec]
                            have ha1 :
                                p + 8#64 + ((1 : BitVec 32).setWidth 64 <<< 3) = p + 16#64 := by
                              rw [BitVec.add_assoc]; rfl
                            refine ⟨1#64, cell64 (p + 8#64) fn ⋆ cell64 (p + 24#64) wd ⋆ FKeep,
                              by rw [ha1]; sep_ac hm3, fun m3 hm4 => ?_⟩
                            rw [ha1] at hm4
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                apply wp_call_of_spec; apply hSetU64
                                dsimp only [vals, Arg.val, lkCtorSetU64Spec]
                                have ha2 :
                                    p + 8#64 + ((16 : BitVec 32).setWidth 64) = p + 24#64 := by
                                  rw [BitVec.add_assoc]; rfl
                                refine ⟨wd, cell64 (p + 8#64) fn ⋆ cell64 (p + 16#64) arg ⋆ FKeep,
                                  by rw [ha2]; sep_ac hm4, fun m4 hm5 => ?_⟩
                                rw [ha2] at hm5
                                sym =>
                                  fsteps
                                  tactic =>
                                    refine ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac,
                                      hnone, ?_⟩
                                    dsimp only [FKeep] at hm5; sep_ac hm5

/-! ## 3. 16-Slot `LkReplaceCache` WP Proofs (`is_likely_unshared`, `hash`, `init`, `lookup`) -/

private theorem bv32_setWidth64_eq_iff (a b : BitVec 32) :
    a.setWidth 64 = b.setWidth 64 ↔ a = b := by
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    have h1 := congrArg BitVec.toNat h
    have halt : a.toNat < 2 ^ 64 := by have := a.isLt; omega
    simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt halt,
      Nat.mod_eq_of_lt (by have := b.isLt; omega : b.toNat < 2 ^ 64)] at h1
    exact h1
  · intro h; subst h; rfl

theorem lk_is_likely_unshared_wp (Γ : Env) :
    ∀ xs m Q X, lkIsLikelyUnsharedSpec xs m Q X →
      Func.wp Γ lk_is_likely_unshared.body xs m Q X := by
  dsimp [lk_is_likely_unshared]; rintro ⟨e, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_is_likely_unshared_body; dsimp only [lkIsLikelyUnsharedSpec] at hspec
  by_cases hsc : isTaggedScalar e = true
  · have hand := (isTaggedScalar_iff_and1_ne e).mp hsc
    rw [ite_eq_left hsc] at hspec; sym => fsteps
  · have hand0 := (isTaggedScalar_false_iff_and1_eq e).mp (Bool.eq_false_iff.mpr hsc)
    rw [ite_eq_right hsc] at hspec
    rcases hspec with ⟨hdr, R, hm, hQ⟩
    change (cell64 e hdr.toWord ⋆ R) m at hm
    have hlow := leanObjHdr_toWord_low32 hdr
    by_cases hrc1 : hdr.rc = 1#32
    · have hrc64 : hdr.rc.setWidth 64 = 1#64 := (bv32_setWidth64_eq_iff hdr.rc 1#32).mpr hrc1
      rw [ite_eq_left (Or.inl hrc1)] at hQ; sym => fsteps
    · have hrc64 : hdr.rc.setWidth 64 ≠ 1#64 := fun h =>
        hrc1 ((bv32_setWidth64_eq_iff hdr.rc 1#32).mp h)
      by_cases hrcm : hdr.rc = 0xFFFFFFFF#32
      · have hrcm64 : hdr.rc.setWidth 64 = 0xFFFFFFFF#64 :=
          (bv32_setWidth64_eq_iff hdr.rc 0xFFFFFFFF#32).mpr hrcm
        rw [ite_eq_left (Or.inr hrcm)] at hQ; sym => fsteps
      · have hrcm64 : hdr.rc.setWidth 64 ≠ 0xFFFFFFFF#64 := fun h =>
          hrcm ((bv32_setWidth64_eq_iff hdr.rc 0xFFFFFFFF#32).mp h)
        rw [ite_eq_right (not_or.mpr ⟨hrc1, hrcm⟩)] at hQ; sym => fsteps

theorem lk_rep_hash_wp (Γ : Env) :
    ∀ xs m Q X, lkRepHashSpec xs m Q X → Func.wp Γ lk_rep_hash.body xs m Q X := by
  dsimp [lk_rep_hash]; rintro ⟨key, off, ⟨⟩⟩ m Q X hQ; unfold Func.wp lk_rep_hash_body
  dsimp only [lkRepHashSpec, lkRepHash] at hQ; sym => fsteps

private theorem region24_to_entry {p : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 24 ⋆ F) m) :
    ∃ (e0 : LkRepEntryVal), (e0.atPtr p ⋆ F) m := by
  have hsp : region p 24 =
      (region p 8 ⋆ region (p + 8#64) 4 ⋆ region (p + 12#64) 4 ⋆ region (p + 16#64) 8) := by
    have h1 := region_split (a := p) (n1 := 8) (n2 := 16) (by decide)
    have h2 := region_split (a := p + 8#64) (n1 := 4) (n2 := 12) (by decide)
    have h3 := region_split (a := p + 12#64) (n1 := 4) (n2 := 8) (by decide)
    have ha12 : p + 8#64 + BitVec.ofNat 64 4 = p + 12#64 := by rw [addr_off_add]
    have ha16 : p + 12#64 + BitVec.ofNat 64 4 = p + 16#64 := by rw [addr_off_add]
    rw [ha12] at h2; rw [ha16] at h3
    change region p (8 + 16) = _; rw [h1]
    change region p 8 ⋆ region (p + 8#64) (4 + 12) = _; rw [h2]
    change region p 8 ⋆ (region (p + 8#64) 4 ⋆ region (p + 12#64) (4 + 8)) = _; rw [h3]
    ac_rfl
  rw [hsp] at hm
  obtain ⟨k, hm1⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx)
    (sep_cast hm (by ac_rfl) : (region p 8 ⋆
      (region (p + 8#64) 4 ⋆ region (p + 12#64) 4 ⋆ region (p + 16#64) 8 ⋆ F)) m))
  change (cell64 p k ⋆
    (region (p + 8#64) 4 ⋆ region (p + 12#64) 4 ⋆ region (p + 16#64) 8 ⋆ F)) m at hm1
  obtain ⟨o, hm2⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 4) hx)
    (sep_cast hm1 (by ac_rfl) : (region (p + 8#64) 4 ⋆
      (cell64 p k ⋆ region (p + 12#64) 4 ⋆ region (p + 16#64) 8 ⋆ F)) m))
  change (cell (t := i32) (p + 8#64) o ⋆
    (cell64 p k ⋆ region (p + 12#64) 4 ⋆ region (p + 16#64) 8 ⋆ F)) m at hm2
  obtain ⟨pd, hm3⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 4) hx)
    (sep_cast hm2 (by ac_rfl) : (region (p + 12#64) 4 ⋆
      (cell64 p k ⋆ cell (t := i32) (p + 8#64) o ⋆ region (p + 16#64) 8 ⋆ F)) m))
  change (cell (t := i32) (p + 12#64) pd ⋆
    (cell64 p k ⋆ cell (t := i32) (p + 8#64) o ⋆ region (p + 16#64) 8 ⋆ F)) m at hm3
  obtain ⟨v, hm4⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx)
    (sep_cast hm3 (by ac_rfl) : (region (p + 16#64) 8 ⋆
      (cell64 p k ⋆ cell (t := i32) (p + 8#64) o ⋆ cell (t := i32) (p + 12#64) pd ⋆ F)) m))
  change (cell64 (p + 16#64) v ⋆
    (cell64 p k ⋆ cell (t := i32) (p + 8#64) o ⋆ cell (t := i32) (p + 12#64) pd ⋆ F)) m at hm4
  exact ⟨⟨k, o, pd, v⟩, by unfold LkRepEntryVal.atPtr; sep_ac hm4⟩

private theorem lkRepEntriesMem_append (base : BitVec 64) (xs ys : List LkRepEntryVal) :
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

theorem lkRepEntriesMem_split_at (base : BitVec 64) (slots : List LkRepEntryVal) (idx : Nat)
    (hlt : idx < slots.length) :
    lkRepEntriesMem base slots =
      (lkRepEntriesMem base (slots.take idx) ⋆
       slots[idx].atPtr (base + BitVec.ofNat 64 (idx * 24)) ⋆
       lkRepEntriesMem (base + BitVec.ofNat 64 ((idx + 1) * 24)) (slots.drop (idx + 1))) := by
  have hcat : slots = slots.take idx ++ slots[idx] :: slots.drop (idx + 1) := by
    have h1 := (List.take_append_drop idx slots).symm
    rw [List.drop_eq_getElem_cons hlt] at h1; exact h1
  conv => lhs; rw [hcat]
  rw [lkRepEntriesMem_append, List.length_take_of_le (by omega), lkRepEntriesMem,
    addr_off_add, show idx * 24 + 24 = (idx + 1) * 24 by omega]
  ac_rfl

theorem lk_rep_cache_init_wp (Γ : Env) :
    ∀ xs m Q X, lkRepCacheInitSpec xs m Q X → Func.wp Γ lk_rep_cache_init.body xs m Q X := by
  dsimp [lk_rep_cache_init]; rintro ⟨c, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩
  unfold Func.wp lk_rep_cache_init_body
  have hsp : region c 408 = (region c 384 ⋆ region (c + 384#64) 8 ⋆
      region (c + 392#64) 8 ⋆ region (c + 400#64) 8) := by
    have h1 := region_split (a := c) (n1 := 384) (n2 := 24) (by decide)
    have h2 := region_split (a := c + 384#64) (n1 := 8) (n2 := 16) (by decide)
    have h3 := region_split (a := c + 392#64) (n1 := 8) (n2 := 8) (by decide)
    have h392 : c + 384#64 + BitVec.ofNat 64 8 = c + 392#64 := by rw [addr_off_add]
    have h400 : c + 392#64 + BitVec.ofNat 64 8 = c + 400#64 := by rw [addr_off_add]
    rw [h392] at h2; rw [h400] at h3
    change region c (384 + 24) = _; rw [h1]
    change region c 384 ⋆ region (c + 384#64) (8 + 16) = _; rw [h2]
    change region c 384 ⋆ (region (c + 384#64) 8 ⋆ region (c + 392#64) (8 + 8)) = _; rw [h3]
    ac_rfl
  rw [hsp] at hm
  obtain ⟨we, hm1⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx)
    (sep_cast hm (by ac_rfl) : (region (c + 384#64) 8 ⋆
      (region c 384 ⋆ region (c + 392#64) 8 ⋆ region (c + 400#64) 8 ⋆ R)) m))
  change (cell64 (c + 384#64) we ⋆
    (region c 384 ⋆ region (c + 392#64) 8 ⋆ region (c + 400#64) 8 ⋆ R)) m at hm1
  obtain ⟨wm, hm2⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx)
    (sep_cast hm1 (by ac_rfl) : (region (c + 392#64) 8 ⋆
      (cell64 (c + 384#64) we ⋆ region c 384 ⋆ region (c + 400#64) 8 ⋆ R)) m))
  change (cell64 (c + 392#64) wm ⋆
    (cell64 (c + 384#64) we ⋆ region c 384 ⋆ region (c + 400#64) 8 ⋆ R)) m at hm2
  obtain ⟨wl, hm3⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx)
    (sep_cast hm2 (by ac_rfl) : (region (c + 400#64) 8 ⋆
      (cell64 (c + 384#64) we ⋆ cell64 (c + 392#64) wm ⋆ region c 384 ⋆ R)) m))
  change (cell64 (c + 400#64) wl ⋆
    (cell64 (c + 384#64) we ⋆ cell64 (c + 392#64) wm ⋆ region c 384 ⋆ R)) m at hm3
  let F := cell64 (c + 384#64) we ⋆ cell64 (c + 392#64) wm ⋆ cell64 (c + 400#64) wl ⋆ R
  let emptyEnt : LkRepEntryVal := ⟨0#64, 0#32, 0#32, 1#64⟩
  have hm4 :
      ((lkRepEntriesMem c [] ⋆ region (c + BitVec.ofNat 64 (0 * 24)) ((16 - 0) * 24)) ⋆ F) m := by
    simp only [lkRepEntriesMem, Nat.zero_mul, Nat.sub_zero]
    rw [sep_comm emp, sep_emp]
    change (region (c + 0#64) 384 ⋆ F) m; rw [BitVec.add_zero]; dsimp only [F]; sep_ac hm3
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_record (ts := [i64]) (α := BitVec 64)
        (fun i => (i, ())) (fun i => 16 - i.toNat)
        (fun i => i.toNat ≤ 16)
        (fun i => lkRepEntriesMem c (List.replicate i.toNat emptyEnt) ⋆
          region (c + BitVec.ofNat 64 (i.toNat * 24)) ((16 - i.toNat) * 24)) F
        (fun _L hL => hL 0#64 m (Nat.zero_le _) hm4)
        fun _L i m1 hi_le hm_loop ih => ?_
      simp only [Blocks.get] at hi_le hm_loop ⊢
      by_cases hilt : i.toNat < 16
      · have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have hmul : i * 24#64 = BitVec.ofNat 64 (i.toNat * 24) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_mul, show (24#64 : BitVec 64).toNat = 24 from rfl,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hrem : region (c + BitVec.ofNat 64 (i.toNat * 24)) ((16 - i.toNat) * 24) =
            (region (c + BitVec.ofNat 64 (i.toNat * 24)) 24 ⋆
             region (c + BitVec.ofNat 64 ((i.toNat + 1) * 24)) ((16 - (i.toNat + 1)) * 24)) := by
          rw [region_split_at (a := 24) (by omega) (by omega), addr_off_add,
            show i.toNat * 24 + 24 = (i.toNat + 1) * 24 by omega,
            show (16 - i.toNat) * 24 - 24 = (16 - (i.toNat + 1)) * 24 by omega]
        rw [hrem] at hm_loop
        obtain ⟨e0, hm_ent⟩ := region24_to_entry
          (sep_cast hm_loop (by ac_rfl) : (region (c + BitVec.ofNat 64 (i.toNat * 24)) 24 ⋆
            (lkRepEntriesMem c (List.replicate i.toNat emptyEnt) ⋆
             region (c + BitVec.ofNat 64 ((i.toNat + 1) * 24)) ((16 - (i.toNat + 1)) * 24) ⋆ F)) m1)
        unfold LkRepEntryVal.atPtr at hm_ent
        rw [← hmul] at hm_ent
        clear hm_loop
        have hlt_dec : 16 - (i + 1#64).toNat < 16 - i.toNat := by rw [hi1]; omega
        have hle_inc : (i + 1#64).toNat ≤ 16 := by rw [hi1]; omega
        have hih_next : ∀ m2,
            (lkRepEntriesMem c (List.replicate (i + 1#64).toNat emptyEnt) ⋆
             region (c + BitVec.ofNat 64 ((i + 1#64).toNat * 24)) ((16 - (i + 1#64).toNat) * 24) ⋆
             F) m2 → _L (i + 1#64, ()) m2 :=
          fun m2 hm2 => ih (i + 1#64) m2 hlt_dec hle_inc hm2
        clear ih
        sym =>
          fsteps
          tactic =>
            rename_i hm_post
            have hrep : List.replicate (i.toNat + 1) emptyEnt =
                List.replicate i.toNat emptyEnt ++ [emptyEnt] := by
              rw [List.replicate_succ']
            rw [hi1, hrep, lkRepEntriesMem_append, List.length_replicate,
              lkRepEntriesMem, lkRepEntriesMem, sep_emp, ← hmul]
            unfold LkRepEntryVal.atPtr emptyEnt; dsimp only
            framecalc using hm_post
      · have hi16 : i.toNat = 16 := by omega
        rw [hi16] at hm_loop
        simp only [Nat.sub_self, Nat.zero_mul, region_zero, sep_emp] at hm_loop
        dsimp only [F] at hm_loop
        sym =>
          fsteps
          tactic =>
            rename_i hm_end
            refine sep_mono
              (P := lkRepEntriesMem c (List.replicate 16 emptyEnt) ⋆
                cell64 (c + 384#64) c ⋆ cell64 (c + 392#64) 15#64 ⋆ cell64 (c + 400#64) 0#64)
              (fun _ hA => ⟨List.length_replicate, hA⟩) ?_
            framecalc using hm_end

theorem lk_rep_cache_lookup_wp (Γ : Env) (hHash : Γ.Has "lk_rep_hash" lkRepHashSpec) :
    ∀ xs m Q X, lkRepCacheLookupSpec xs m Q X → Func.wp Γ lk_rep_cache_lookup.body xs m Q X := by
  dsimp [lk_rep_cache_lookup]; rintro ⟨c, key, off, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_rep_cache_lookup_body; dsimp only [lkRepCacheLookupSpec] at hspec
  by_cases hk0 : key = 0#64
  · rw [ite_eq_left hk0] at hspec; subst hk0; sym => fsteps
  · rw [ite_eq_right hk0] at hspec
    rcases hspec with ⟨es, mask, len, slots, R, hcap_eq, hcap_lt, hm, hQ⟩
    have hcap_bv : (mask + 1#64).toNat = slots.length := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]; exact hcap_eq
    have hland_lt : ∀ x : BitVec 64, (x &&& mask).toNat < slots.length := fun x => by
      rw [BitVec.toNat_and]; have hle := Nat.and_le_right (n := x.toNat) (m := mask.toNat); omega
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hHash; dsimp only [vals, Arg.val, lkRepHashSpec]
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
              (fun s => (s.1, s.2, ())) (fun s => slots.length - s.2.toNat)
              (fun s => s.1.toNat < slots.length ∧ s.2.toNat ≤ slots.length ∧
                lkRepProbeLookup slots mask.toNat key off s.1.toNat (slots.length - s.2.toNat) =
                  lkRepProbeLookup slots mask.toNat key off
                    (lkRepHash key off &&& mask).toNat slots.length)
              (fun _ => Eq m) emp
              (fun _L hL => hL (lkRepHash key off &&& mask, 0#64) m
                ⟨hland_lt _, Nat.zero_le _, by simp⟩ (by rw [sep_emp]))
              fun _L ⟨idx, step⟩ m1 ⟨hidx_lt, hstep_le, hprobe_eq⟩ hm1 ih => ?_
            rw [sep_emp] at hm1; subst hm1
            dsimp only [Blocks.get] at hidx_lt hstep_le hprobe_eq ⊢
            by_cases hslt : step.toNat < slots.length
            · have hstep_ult : step.ult (mask + 1#64) = true := by
                unfold BitVec.ult; rw [hcap_bv]; simp [hslt]
              have hrem : slots.length - step.toNat = (slots.length - (step.toNat + 1)) + 1 := by
                omega
              have hget : slots[idx.toNat]? = some slots[idx.toNat] :=
                List.getElem?_eq_getElem hidx_lt
              have hm_sp := hm
              rw [lkRepEntriesMem_split_at es slots idx.toNat hidx_lt] at hm_sp
              unfold LkRepEntryVal.atPtr at hm_sp
              have hmul : idx * 24#64 = BitVec.ofNat 64 (idx.toNat * 24) := by
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_mul, show (24#64 : BitVec 64).toNat = 24 from rfl,
                  BitVec.toNat_ofNat]
              rw [← hmul] at hm_sp
              by_cases hek0 : slots[idx.toNat].key = 0#64
              · rw [hrem] at hprobe_eq
                conv at hprobe_eq => lhs; unfold lkRepProbeLookup
                rw [hget] at hprobe_eq; dsimp only at hprobe_eq
                rw [ite_eq_left hek0] at hprobe_eq
                rw [← hprobe_eq] at hQ
                sym => fsteps
              · by_cases hmatch : slots[idx.toNat].key = key ∧ slots[idx.toNat].offset = off
                · rw [hrem] at hprobe_eq
                  conv at hprobe_eq => lhs; unfold lkRepProbeLookup
                  rw [hget] at hprobe_eq; dsimp only at hprobe_eq
                  rw [ite_eq_right hek0, ite_eq_left hmatch] at hprobe_eq
                  rw [← hprobe_eq] at hQ
                  have hkeq := hmatch.1; have hoeq := hmatch.2
                  sym => fsteps
                · rw [hrem] at hprobe_eq
                  conv at hprobe_eq => lhs; unfold lkRepProbeLookup
                  rw [hget] at hprobe_eq; dsimp only at hprobe_eq
                  rw [ite_eq_right hek0, ite_eq_right hmatch] at hprobe_eq
                  have hstep1 : (step + 1#64).toNat = step.toNat + 1 := by
                    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                      Nat.mod_eq_of_lt (by omega)]
                  have hnext_idx :
                      ((idx + 1#64) &&& mask).toNat = (idx.toNat + 1) &&& mask.toNat := by
                    rw [BitVec.toNat_and, BitVec.toNat_add,
                      show (1#64 : BitVec 64).toNat = 1 from rfl,
                      Nat.mod_eq_of_lt (by omega)]
                  by_cases hkeq : slots[idx.toNat].key = key
                  · have hone : slots[idx.toNat].offset ≠ off := fun ho => hmatch ⟨hkeq, ho⟩
                    sym =>
                      fsteps
                      tactic =>
                        exact ih ((idx + 1#64) &&& mask, step + 1#64) m
                          (by dsimp only; rw [hstep1]; omega)
                          ⟨hland_lt _, by rw [hstep1]; omega,
                           by dsimp only; rw [hstep1, hnext_idx]; exact hprobe_eq⟩
                          (by rw [sep_emp])
                  · sym =>
                      fsteps
                      tactic =>
                        exact ih ((idx + 1#64) &&& mask, step + 1#64) m
                          (by dsimp only; rw [hstep1]; omega)
                          ⟨hland_lt _, by rw [hstep1]; omega,
                           by dsimp only; rw [hstep1, hnext_idx]; exact hprobe_eq⟩
                          (by rw [sep_emp])
            · have hstep_ult : step.ult (mask + 1#64) = false := by
                unfold BitVec.ult; rw [hcap_bv]; simp [hslt]
              have hzero : slots.length - step.toNat = 0 := by omega
              rw [hzero] at hprobe_eq
              conv at hprobe_eq => lhs; unfold lkRepProbeLookup
              rw [← hprobe_eq] at hQ
              sym => fsteps

/-- **End-to-End Two-Zone `replace_cache` Soundness Corollary (`<= std3`):**
Composes the FrameCalc WP theorem `lk_rep_cache_lookup_wp` with `lkRepProbeLookup_sound` and
`twoZoneWf_of_inv` under `LkTwoZoneInv` and `ReplaceCacheInv`! Any non-null cached pointer `res`
returned by `lk_rep_cache_lookup` realizes the exact pure substitution result `f off.toNat e`! -/
theorem lk_rep_cache_lookup_twoZone_sound (Γ : Env) (hHash : Γ.Has "lk_rep_hash" lkRepHashSpec)
    {rt c key es mask len : BitVec 64} {off : BitVec 32}
    {f : Nat → LkExpr → LkExpr} {H_in H_out : LkHeapMap} {P : LkPersistMap}
    {slots : List LkRepEntryVal} {e : LkExpr} {R : Mem 64 → Prop} {m m_in : Mem 64}
    (htz : LkTwoZoneInv rt H_in P m_in)
    (hinv : ReplaceCacheInv f H_in H_out P slots)
    (hreal : e.Realizes H_in P key)
    (hcap_eq : mask.toNat + 1 = slots.length) (hcap_lt : slots.length < 2 ^ 64)
    (hm : (cell64 (c + 384#64) es ⋆ cell64 (c + 392#64) mask ⋆ cell64 (c + 400#64) len ⋆
           lkRepEntriesMem es slots ⋆ R) m) :
    Func.wp Γ lk_rep_cache_lookup.body (c, key, off, ()) m
      (fun (r, ()) m' => m' = m ∧ (r ≠ 0#64 → (f off.toNat e).Realizes H_out P r))
      (fun _ _ _ _ => False) := by
  apply lk_rep_cache_lookup_wp Γ hHash
  dsimp only [lkRepCacheLookupSpec]
  by_cases hk0 : key = 0#64
  · rw [ite_eq_left hk0]; exact ⟨rfl, fun h => absurd rfl h⟩
  · rw [ite_eq_right hk0]
    refine ⟨es, mask, len, slots, R, hcap_eq, hcap_lt, hm, rfl, fun hne => ?_⟩
    exact lkRepProbeLookup_sound (twoZoneWf_of_inv htz) hinv hreal
      mask.toNat (lkRepHash key off &&& mask).toNat slots.length hne

end

end LeanQbe.T.Examples.LeanKernel.Core.ProofsExpr
