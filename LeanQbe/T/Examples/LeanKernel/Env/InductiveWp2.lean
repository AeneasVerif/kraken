/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Std.Alloc.Spec.Slab
public import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
public import LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.Name
public import LeanQbe.T.Examples.LeanKernel.Core.Level
public import LeanQbe.T.Examples.LeanKernel.Core.Expr
public import LeanQbe.T.Examples.LeanKernel.Core.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
public import LeanQbe.T.Examples.LeanKernel.Env.Spec
public import LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
public import LeanQbe.T.Examples.LeanKernel.Env.Inductive
public import LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
public import LeanQbe.T.Examples.LeanKernel.Env.InductiveWp
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
public import LeanQbe.T.Examples.LeanKernel.Spec.Inductive
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# Polymorphic-`Γ` High-Level Validator WP Proofs (`Env/InductiveWp2.lean`)

Architecture-isolated (`0` ISA imports, `0` `Accel/` imports, `XPost := False`, `<= std3`, `0`
`sorry`) FrameCalc WP proofs for the `7` higher-level `Env/Inductive.lean` validators (whose
end-to-end `Func.wp`-to-`Spec/Inductive.lean` soundness bridges & concrete witnesses live in
`InductiveWp3.lean`):
1. `lk_ind_mk_local_decl`, `lk_ind_mk_local_decl_for`, `lk_ind_is_valid_ind_app`,
2. `lk_ind_init_elim_level`, `lk_ind_check_positivity`, `lk_ind_elim_only_at_zero`,
3. `lk_ind_check_no_nested_aux` (full `lean::find_tpl` worklist DFS) + `lkFindNestedPure_sound`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Env.InductiveWp2

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Name LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
open LeanQbe.T.Examples.LeanKernel.Env.Spec LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
open LeanQbe.T.Examples.LeanKernel.Env.Inductive LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.Spec
open scoped LeanQbe.T.FC

-- Architecture & Accel isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / Accel imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let bad := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.Examples.LeanKernel.Accel"
  if !bad.isEmpty then
    throwError "Env.InductiveWp2 leaked forbidden imports: {bad.toList}"

/-! ## 1. Shared Helpers & Local Context / Valid-App Validators (`3` Functions) -/

private theorem bv64_add1_lt2 {i hi : BitVec 64} (hlt : i.toNat < hi.toNat) :
    (i + 1#64).toNat = i.toNat + 1 := by
  have := hi.isLt
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]

private theorem dec_scalar_one2 (rt : BitVec 64) (m : Mem 64) (Q : Post [i32]) (X : XPost)
    (hQ : Q (0#32, ()) m) : lkDecCoreSpec (rt, 1#64, ()) m Q X := by
  right; dsimp only [lkDecNonFreeSpec]
  rw [ite_eq_left (Or.inr (by decide : isTaggedScalar 1#64 = true))]; exact hQ

private theorem lkExprBinderInfoSpec_mono2 : SpecMono lkExprBinderInfoSpec := by
  rintro ⟨e, ⟨⟩⟩ m Q1 Q2 _ _ ⟨hns, hdr, R, hbr⟩ himp; refine ⟨hns, hdr, R, ?_⟩
  by_cases ht : hdr.tag = 6#8 ∨ hdr.tag = 7#8
  · rw [ite_eq_left ht] at hbr ⊢; rcases hbr with ⟨bi, hm, hq⟩; exact ⟨bi, hm, himp _ _ hq⟩
  · rw [ite_eq_right ht] at hbr ⊢; exact ⟨hbr.1, himp _ _ hbr.2⟩

public section

theorem lkLevelMkParamSpec_mono2 : SpecMono lkLevelMkParamSpec := by
  rintro ⟨rt, nm, ⟨⟩⟩ m Q1 Q2 _ _ ⟨nh, regs, live, rm, R, hAt, hm, hOom, hOk⟩ himp
  refine ⟨nh, regs, live, rm, R, hAt, hm, fun m1 ho hm1 => lkDecCoreSpec_mono _ _ _ _ _ _
    (hOom m1 ho hm1) fun _ _ h2 => himp _ _ h2, fun p m' hp => himp _ _ (hOk p m' hp)⟩

theorem lkIndNameInListSpec_mono2 : SpecMono lkIndNameInListSpec :=
  fun _ _ _ _ _ _ ⟨NatAt, nms, tgt, h1, h2, h3, h4, hq⟩ himp =>
    ⟨NatAt, nms, tgt, h1, h2, h3, h4, himp _ _ hq⟩

@[expose] def lkIndMkLocalDeclSpec (S_consume : Spec [i64] [i64])
    (S_fresh : Spec [i64, i64, i64, i64, i64, i32] [i64]) : Spec [i64, i64, i64, i32] [i64] :=
  fun (st, uname, ty, bi, ()) m Q _ =>
    lkCps S_consume (ty, ()) (fun (clean, ()) m1 =>
      ∃ (rt : BitVec 64) (R : Mem 64 → Prop), (cell64 st rt ⋆ R) m1 ∧
        lkCps S_fresh (rt, st + 48#64, st + 32#64, uname, clean, bi, ()) Q m1) m

theorem lk_ind_mk_local_decl_wp (Γ : Env)
    (S_consume : Spec [i64] [i64]) (hConsM : SpecMono S_consume)
    (S_fresh : Spec [i64, i64, i64, i64, i64, i32] [i64]) (hFreshM : SpecMono S_fresh)
    (hConsume : Γ.Has "lk_expr_consume_type_annotations" S_consume)
    (hFresh : Γ.Has "lk_lctx_mk_cdecl_fresh" S_fresh) :
    ∀ xs m Q X, lkIndMkLocalDeclSpec S_consume S_fresh xs m Q X →
      Func.wp Γ lk_ind_mk_local_decl.body xs m Q X := by
  dsimp [lk_ind_mk_local_decl]; rintro ⟨st, uname, ty, bi, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_ind_mk_local_decl_body; dsimp only [lkIndMkLocalDeclSpec] at hspec
  refine wp_call_m hConsume hConsM hspec ?_
  rintro ⟨clean, ⟨⟩⟩ m1 ⟨rt, R, hm1, hFr⟩
  sym => fsteps_nogrp; ftactic => exact wp_call_m hFresh hFreshM hFr fun _ _ hq => hq

@[expose] def lkIndMkLocalDeclForSpec (S_mkLoc : Spec [i64, i64, i64, i32] [i64]) :
    Spec [i64, i64] [i64] :=
  fun (st, piExpr, ()) m Q _ =>
    lkCps lkCtorGetSpec (piExpr, 0#32, ()) (fun (nm, ()) =>
    lkCps lkCtorGetSpec (piExpr, 1#32, ()) (fun (dom, ()) =>
    lkCps lkExprBinderInfoSpec (piExpr, ()) (fun (bi, ()) =>
    lkCps S_mkLoc (st, nm, dom, bi, ()) Q))) m

theorem lk_ind_mk_local_decl_for_wp (Γ : Env)
    (S_mkLoc : Spec [i64, i64, i64, i32] [i64]) (hMkLocM : SpecMono S_mkLoc)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hBi : Γ.Has "lk_expr_binder_info" lkExprBinderInfoSpec)
    (hMkLoc : Γ.Has "lk_ind_mk_local_decl" S_mkLoc) :
    ∀ xs m Q X, lkIndMkLocalDeclForSpec S_mkLoc xs m Q X →
      Func.wp Γ lk_ind_mk_local_decl_for.body xs m Q X := by
  dsimp [lk_ind_mk_local_decl_for]; rintro ⟨st, piE, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_ind_mk_local_decl_for_body; dsimp only [lkIndMkLocalDeclForSpec] at hspec
  refine wp_call_m hGet lkCtorGetSpec_mono hspec ?_; rintro ⟨nm, ⟨⟩⟩ _ h1; dsimp only at h1
  refine wp_call_m hGet lkCtorGetSpec_mono h1 ?_; rintro ⟨dom, ⟨⟩⟩ _ h2; dsimp only at h2
  refine wp_call_m hBi lkExprBinderInfoSpec_mono2 h2 ?_; rintro ⟨bi, ⟨⟩⟩ _ h3; dsimp only at h3
  exact wp_call_m hMkLoc hMkLocM h3 fun _ _ hq => hq

/-- CPS scan chain matching `lk_ind_is_valid_ind_app`. -/
@[expose] def lkIndValidAppScan (S_validI : Spec [i64, i64, i64] [i32])
    (st t sz : BitVec 64) (Keep : Mem 64 → Prop) :
    Nat → BitVec 64 → Mem 64 → Post [i64] → Prop
  | 0, _, m, Q => Keep m ∧ Q (0xFFFFFFFFFFFFFFFE#64, ()) m
  | rem + 1, i, m, Q =>
    Keep m ∧
    lkCps S_validI (st, t, i, ()) (fun (ok, ()) m1 =>
      if ok = 2#32 then Q (0xFFFFFFFFFFFFFFFF#64, ()) m1
      else if ok = 1#32 then Q (i, ()) m1
      else lkIndValidAppScan S_validI st t sz Keep rem (i + 1#64) m1 Q) m

@[expose] def lkIndIsValidIndAppSpec (S_validI : Spec [i64, i64, i64] [i32]) :
    Spec [i64, i64] [i64] :=
  fun (st, t, ()) m Q _ =>
    ∃ (sz : BitVec 64),
      lkIndValidAppScan S_validI st t sz
        (fun m' => ∃ R, (cell64 (st + 176#64) sz ⋆ R) m') sz.toNat 0#64 m Q

theorem lk_ind_is_valid_ind_app_wp (Γ : Env)
    (S_validI : Spec [i64, i64, i64] [i32]) (hValM : SpecMono S_validI)
    (hValI : Γ.Has "lk_ind_is_valid_ind_app_i" S_validI) :
    ∀ xs m Q X, lkIndIsValidIndAppSpec S_validI xs m Q X →
      Func.wp Γ lk_ind_is_valid_ind_app.body xs m Q X := by
  dsimp [lk_ind_is_valid_ind_app]; rintro ⟨st, t, ⟨⟩⟩ m Q X ⟨sz, hScan0⟩
  unfold Func.wp lk_ind_is_valid_ind_app_body
  let Keep : Mem 64 → Prop := fun m' => ∃ R, (cell64 (st + 176#64) sz ⋆ R) m'
  refine wp_while_record (ts := [i64]) (α := BitVec 64)
    (fun i => (i, ())) (fun i => sz.toNat - i.toNat) (fun i => i.toNat ≤ sz.toNat)
    (fun i m1 => lkIndValidAppScan S_validI st t sz Keep (sz.toNat - i.toNat) i m1 Q)
    emp (fun _L hL => hL 0#64 m (Nat.zero_le _) (by simpa [sep_emp, Keep] using hScan0))
    fun _L i m1 hile hInv ih => ?_
  rw [sep_emp] at hInv; dsimp only [Blocks.get] at hile hInv ⊢
  by_cases hilt : i.toNat < sz.toNat
  · have hult : i.ult sz = true := by simp [BitVec.ult, hilt]
    have hrem : sz.toNat - i.toNat = (sz.toNat - (i.toNat + 1)) + 1 := by omega
    have hi1 := bv64_add1_lt2 hilt
    rw [hrem] at hInv; unfold lkIndValidAppScan at hInv; rcases hInv with ⟨⟨R, hmK⟩, hStep⟩
    sym => fsteps; ftactic =>
      refine wp_call_m hValI hValM hStep ?_; rintro ⟨ok, ⟨⟩⟩ m2 h2; dsimp only at h2
      by_cases h2e : ok = 2#32
      · rw [ite_eq_left h2e] at h2; subst h2e; clear ih; sym => fsteps
      rw [ite_eq_right h2e] at h2
      by_cases h1e : ok = 1#32
      · rw [ite_eq_left h1e] at h2; subst h1e; clear ih; sym => fsteps
      rw [ite_eq_right h1e] at h2
      have hgo := ih (i + 1#64) m2 (by rw [hi1]; omega) (by rw [hi1]; omega)
        (by rw [sep_emp, hi1]; exact h2)
      clear ih; sym => fsteps
  · have hult : i.ult sz = false := by simp [BitVec.ult, hilt]
    have hz : sz.toNat - i.toNat = 0 := by omega
    rw [hz] at hInv; unfold lkIndValidAppScan at hInv; rcases hInv with ⟨⟨R, hmK⟩, hQ0⟩
    clear ih; sym => fsteps

/-! ## 2. `lk_ind_init_elim_level` + Freshness & Large-Elim Soundness Bridge -/

/-- Bounded CPS fresh-name search mirroring `lk_ind_init_elim_level` and `lkIndFindFreshElimGo`. -/
@[expose] def lkIndFreshElimLoop (S_append : Spec [i64, i64, i64] [i64])
    (st rt uBase : BitVec 64) (lps : List LkName)
    (Keep : Mem 64 → Prop) :
    Nat → BitVec 64 → BitVec 64 → Nat → Mem 64 →
    (BitVec 64 → LkName → Mem 64 → Prop) → (Mem 64 → Prop) → Prop
  | 0, _, _, _, _, _, _ => False
  | fuel + 1, uCur, idx, k, m, Qok, Qoom =>
    Keep m ∧
    ∃ (NatAt : BitVec 64 → Nat → Prop) (lpsPtr : BitVec 64) (pool : BitVec 64)
      (R : Mem 64 → Prop),
      (cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 72#64) lpsPtr ⋆ R) m ∧
      LkNatPairCompat NatAt m ∧ LkNameMemDet NatAt m ∧
      lkNameListMemAt NatAt m lps lpsPtr ∧ lkNameMemAt NatAt m (lkIndElimCand k) uCur ∧
      if lps.contains (lkIndElimCand k) then
        idx.toNat = k + 1 ∧ idx.toNat + 1 < 2 ^ 64 ∧
        lkCps S_append (rt, uBase, idx, ()) (fun (nu, ()) m1 =>
          if nu = 0#64 then
            lkCps lkDecCoreSpec (rt, uCur, ()) (fun _ =>
              lkCps lkDecCoreSpec (rt, uBase, ()) (fun _ m2 => Qoom m2)) m1
          else
            lkCps lkDecCoreSpec (rt, uCur, ()) (fun _ m2 =>
              lkIndFreshElimLoop S_append st rt uBase lps Keep fuel nu (idx + 1#64) (k + 1) m2
                Qok Qoom) m1) m
      else Qok uCur (lkIndElimCand k) m

@[expose] def lkIndInitElimLevelSpec
    (S_elim : Spec [i64] [i32]) (S_mkU : Spec [i64] [i64])
    (S_append : Spec [i64, i64, i64] [i64]) : Spec [i64] [i32] :=
  fun (st, ()) m Q _ =>
    lkCps S_elim (st, ()) (fun (zonly, ()) m1 =>
      if zonly = 2#32 then Q (14#32, ()) m1
      else if zonly ≠ 0#32 then
        ∃ (rt oldElim : BitVec 64) (R1 : Mem 64 → Prop),
          (cell64 st rt ⋆ cell64 (st + 128#64) oldElim ⋆ R1) m1 ∧
          lkCps lkDecCoreSpec (rt, oldElim, ()) (fun _ m2 =>
            ∃ (old2 : BitVec 64) (R2 : Mem 64 → Prop),
              (cell64 (st + 128#64) old2 ⋆ R2) m2 ∧
              ∀ m3, (cell64 (st + 128#64) 1#64 ⋆ R2) m3 → Q (0#32, ()) m3) m1
      else
        ∃ (rt : BitVec 64) (R1 : Mem 64 → Prop), (cell64 st rt ⋆ R1) m1 ∧
        lkCps S_mkU (rt, ()) (fun (uBase, ()) m2 =>
          if uBase = 0#64 then Q (1#32, ()) m2
          else
            (∃ R2, (cell64 st rt ⋆ R2) m2) ∧
            lkCps lkIncSpec (uBase, ()) (fun () m3 =>
              ∃ (lps : List LkName),
                lkIndFreshElimLoop S_append st rt uBase lps
                  (fun m' => ∃ Rk, (cell64 st rt ⋆ Rk) m')
                  (lps.length + 1) uBase 1#64 0 m3
                  (fun uFinal _ m4 =>
                    (∃ R4, (cell64 st rt ⋆ R4) m4) ∧
                    lkCps lkLevelMkParamSpec (rt, uFinal, ()) (fun (lvl, ()) m5 =>
                      if lvl = 0#64 then
                        lkCps lkDecCoreSpec (rt, uBase, ()) (fun _ m6 => Q (1#32, ()) m6) m5
                      else
                        ∃ (oldElim : BitVec 64) (R5 : Mem 64 → Prop),
                          (cell64 st rt ⋆ cell64 (st + 128#64) oldElim ⋆ R5) m5 ∧
                          lkCps lkDecCoreSpec (rt, oldElim, ()) (fun _ m6 =>
                            ∃ (old6 : BitVec 64) (R6 : Mem 64 → Prop),
                              (cell64 (st + 128#64) old6 ⋆ R6) m6 ∧
                              ∀ m7, (cell64 (st + 128#64) lvl ⋆ R6) m7 →
                                lkCps lkDecCoreSpec (rt, uBase, ()) (fun _ m8 =>
                                  Q (0#32, ()) m8) m7) m5) m4)
                  (fun mO => Q (1#32, ()) mO)) m2) m1) m

theorem lk_ind_init_elim_level_wp (Γ : Env)
    (S_elim : Spec [i64] [i32]) (hElimM : SpecMono S_elim)
    (S_mkU : Spec [i64] [i64]) (hMkUM : SpecMono S_mkU)
    (S_append : Spec [i64, i64, i64] [i64]) (hAppM : SpecMono S_append)
    (hElim : Γ.Has "lk_ind_elim_only_at_zero" S_elim)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hLZero : Γ.Has "lk_level_zero" lkLevelZeroSpec)
    (hMkU : Γ.Has "lk_ind_mk_u_name" S_mkU)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hInList : Γ.Has "lk_ind_name_in_list" lkIndNameInListSpec)
    (hAppend : Γ.Has "lk_name_append_index_after" S_append)
    (hMkParam : Γ.Has "lk_level_mk_param" lkLevelMkParamSpec) :
    ∀ xs m Q X, lkIndInitElimLevelSpec S_elim S_mkU S_append xs m Q X →
      Func.wp Γ lk_ind_init_elim_level.body xs m Q X := by
  dsimp [lk_ind_init_elim_level]; rintro ⟨st, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_ind_init_elim_level_body; dsimp only [lkIndInitElimLevelSpec] at hspec
  refine wp_call_m hElim hElimM hspec ?_; rintro ⟨zonly, ⟨⟩⟩ m1 h1; dsimp only at h1
  by_cases hz2 : zonly = 2#32
  · rw [ite_eq_left hz2] at h1; subst hz2; sym => fsteps
  rw [ite_eq_right hz2] at h1
  by_cases hz0 : zonly ≠ 0#32
  · rw [ite_eq_left hz0] at h1; rcases h1 with ⟨rt, oldElim, R1, hm1, hDecP⟩
    sym => fsteps_nogrp; ftactic =>
      refine wp_call_m hDec lkDecCoreSpec_mono hDecP fun _ m2 ⟨old2, R2, hm2, hQ2⟩ => ?_
      apply wp_call_of_spec; apply hLZero; dsimp only [vals, Arg.val, lkLevelZeroSpec]
      sym => fsteps; tactic => rename_i hm3; framecalc using hm3
  rw [ite_eq_right hz0] at h1; have hz0' : zonly = 0#32 := Decidable.of_not_not hz0; subst hz0'
  rcases h1 with ⟨rt, R1, hm1, hMkUS⟩
  sym => fsteps_nogrp; ftactic =>
    refine wp_call_m hMkU hMkUM hMkUS ?_; rintro ⟨uBase, ⟨⟩⟩ m2 h2; dsimp only at h2
    by_cases hu0 : uBase = 0#64
    · rw [ite_eq_left hu0] at h2; subst hu0; sym => fsteps
    rw [ite_eq_right hu0] at h2; rcases h2 with ⟨⟨R2, hm2⟩, hIncS⟩
    sym => fsteps_nogrp; ftactic =>
      refine wp_call_m hInc lkIncSpec_mono hIncS fun () m3 ⟨lps, hLoop0⟩ => ?_
      let Keep : Mem 64 → Prop := fun m' => ∃ Rk, (cell64 st rt ⋆ Rk) m'
      have hK3 : Keep m3 := hLoop0.1
      rcases hK3 with ⟨R3, hm3⟩
      let Qok : BitVec 64 → LkName → Mem 64 → Prop := fun uFinal _ m4 =>
        (∃ R4, (cell64 st rt ⋆ R4) m4) ∧
        lkCps lkLevelMkParamSpec (rt, uFinal, ()) (fun (lvl, ()) m5 =>
          if lvl = 0#64 then
            lkCps lkDecCoreSpec (rt, uBase, ()) (fun _ m6 => Q (1#32, ()) m6) m5
          else
            ∃ oldElim R5, (cell64 st rt ⋆ cell64 (st + 128#64) oldElim ⋆ R5) m5 ∧
            lkCps lkDecCoreSpec (rt, oldElim, ()) (fun _ m6 =>
              ∃ old6 R6, (cell64 (st + 128#64) old6 ⋆ R6) m6 ∧
              ∀ m7, (cell64 (st + 128#64) lvl ⋆ R6) m7 →
                lkCps lkDecCoreSpec (rt, uBase, ()) (fun _ m8 => Q (0#32, ()) m8) m7) m5) m4
      sym => fsteps_nogrp; ftactic =>
        refine wp_while_record (ts := [i64, i64, i64])
          (α := BitVec 64 × BitVec 64 × Nat × Nat)
          (fun s => (rt, s.1, s.2.1, ())) (fun s => s.2.2.1) (fun _ => True)
          (fun s m4 => lkIndFreshElimLoop S_append st rt uBase lps Keep s.2.2.1
            s.1 s.2.1 s.2.2.2 m4 Qok (fun mO => Q (1#32, ()) mO))
          emp (fun _L hL => hL (uBase, 1#64, lps.length + 1, 0) m3 trivial
            (by rw [sep_emp]; exact hLoop0))
          fun _L ⟨uCur, idx, fuel, k⟩ m4 _ hInv ih => ?_
        rw [sep_emp] at hInv; dsimp only [Blocks.get] at hInv ⊢
        cases fuel with
        | zero => exact False.elim hInv
        | succ f =>
          rcases hInv with ⟨⟨Rk, hmK⟩, NatAt, lpsPtr, pool, Rp, hmP, hC, hD, hLps, hCur, hBr⟩
          clear hmK
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hInList; dsimp only [vals, Arg.val, lkIndNameInListSpec]
            refine ⟨NatAt, lps, lkIndElimCand k, hC, hD, hLps, hCur, ?_⟩
            by_cases hmem : lps.contains (lkIndElimCand k) = true
            · rw [ite_eq_left hmem] at hBr ⊢
              rcases hBr with ⟨_, _, hAppS⟩
              sym => fsteps_nogrp; ftactic =>
                refine wp_call_m hAppend hAppM hAppS ?_; rintro ⟨nu, ⟨⟩⟩ m5 h5; dsimp only at h5
                by_cases hnu0 : nu = 0#64
                · rw [ite_eq_left hnu0] at h5; subst hnu0; clear ih
                  sym => fsteps_nogrp; ftactic =>
                    refine wp_call_m hDec lkDecCoreSpec_mono h5 fun _ _ h6 => ?_
                    exact wp_call_m hDec lkDecCoreSpec_mono h6 fun _ _ hq => by sym => fsteps
                · rw [ite_eq_right hnu0] at h5
                  sym => fsteps_nogrp; ftactic =>
                    refine wp_call_m hDec lkDecCoreSpec_mono h5 fun _ m6 hNext => ?_
                    have hgo := ih (nu, idx + 1#64, f, k + 1) m6 (by dsimp only; omega) trivial
                      (by rw [sep_emp]; exact hNext)
                    clear ih; sym => fsteps
            · rw [ite_eq_right hmem] at hBr ⊢
              rcases hBr with ⟨⟨R4, hm4⟩, hParamS⟩
              clear ih hmP
              sym => fsteps_nogrp; ftactic =>
                refine wp_call_m hMkParam lkLevelMkParamSpec_mono2 hParamS ?_
                rintro ⟨lvl, ⟨⟩⟩ m5 h5; dsimp only at h5
                by_cases hl0 : lvl = 0#64
                · rw [ite_eq_left hl0] at h5; subst hl0
                  sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; apply hDec; refine dec_scalar_one2 rt m5 _ _ ?_
                    exact wp_call_m hDec lkDecCoreSpec_mono h5 fun _ _ hq => by sym => fsteps
                · rw [ite_eq_right hl0] at h5
                  rcases h5 with ⟨oldElim, R5, hm5, hDecO⟩
                  sym => fsteps_nogrp; ftactic =>
                    refine wp_call_m hDec lkDecCoreSpec_mono hDecO
                      fun _ m6 ⟨old6, R6, hm6, hAfter⟩ => ?_
                    sym => fsteps_nogrp; ftactic =>
                      rename_i hm7
                      apply wp_call_of_spec; apply hDec; refine dec_scalar_one2 rt _ _ _ ?_
                      refine wp_call_m hDec lkDecCoreSpec_mono (hAfter _ (by framecalc using hm7))
                        fun _ _ hq => by sym => fsteps

/-! ## 3. `lk_ind_check_positivity` -/

/-- Shared RAII exit sequence (`lk_dec(rt, cur)` + `ScopedLctx::~ScopedLctx()` + `ret rc`). -/
@[expose] def lkIndPosExit (rt lctx savedHd savedNum cur : BitVec 64) (rc : BitVec 32)
    (Q : Post [i32]) (m : Mem 64) : Prop :=
  lkCps lkDecCoreSpec (rt, cur, ()) (fun _ m1 =>
    ∃ (curHd curNum : BitVec 64) (R : Mem 64 → Prop),
      (cell64 lctx curHd ⋆ cell64 (lctx + 8#64) curNum ⋆ R) m1 ∧
      ∀ m2, (cell64 lctx savedHd ⋆ cell64 (lctx + 8#64) savedNum ⋆ R) m2 →
        lkCps lkDecCoreSpec (rt, curHd, ()) (fun _ m3 => Q (rc, ()) m3) m2) m

/-- Bounded CPS trace of `lk_ind_check_positivity`'s `while (1)` loop. -/
@[expose] def lkIndPosLoop
    (S_whnf : Spec [i64, i64] [i64]) (S_hasOcc : Spec [i64, i64] [i32])
    (S_mkLoc : Spec [i64, i64] [i64]) (S_inst1 : Spec [i64, i64, i64] [i64])
    (S_validApp : Spec [i64, i64] [i64])
    (st rt savedHd savedNum : BitVec 64) :
    Nat → BitVec 64 → Mem 64 → Post [i32] → Prop
  | 0, _, _, _ => False
  | fuel + 1, cur, m, Q =>
    let exitWith (c : BitVec 64) (rc : BitVec 32) (m' : Mem 64) :=
      lkIndPosExit rt (st + 48#64) savedHd savedNum c rc Q m'
    lkCps S_whnf (st, cur, ()) (fun (w, ()) m1 =>
      if w = 0#64 then exitWith cur 14#32 m1
      else
        lkCps lkDecCoreSpec (rt, cur, ()) (fun _ =>
        lkCps S_hasOcc (st, w, ()) (fun (ho, ()) m2 =>
          if ho = 2#32 then exitWith w 1#32 m2
          else if ho = 0#32 then exitWith w 0#32 m2
          else
            lkCps lkObjTagSpec (w, ()) (fun (tag, ()) m3 =>
              if tag = 7#32 then
                lkCps lkCtorGetSpec (w, 1#32, ()) (fun (dom, ()) =>
                lkCps S_hasOcc (st, dom, ()) (fun (dho, ()) m4 =>
                  if dho = 2#32 then exitWith w 1#32 m4
                  else if dho ≠ 0#32 then exitWith w 12#32 m4
                  else
                    lkCps S_mkLoc (st, w, ()) (fun (loc, ()) m5 =>
                      if loc = 0#64 then exitWith w 1#32 m5
                      else
                        (∃ R5, (cell64 st rt ⋆ R5) m5) ∧
                        lkCps lkCtorGetSpec (w, 2#32, ()) (fun (body, ()) m6 =>
                          (∃ R6, (cell64 st rt ⋆ R6) m6) ∧
                          lkCps S_inst1 (rt, body, loc, ()) (fun (nxt, ()) m7 =>
                            if nxt = 0#64 then
                              lkCps lkDecCoreSpec (rt, loc, ()) (fun _ m8 => exitWith w 1#32 m8) m7
                            else
                              lkCps lkDecCoreSpec (rt, w, ()) (fun _ =>
                              lkCps lkDecCoreSpec (rt, loc, ()) (fun _ m8 =>
                                lkIndPosLoop S_whnf S_hasOcc S_mkLoc S_inst1 S_validApp
                                  st rt savedHd savedNum fuel nxt m8 Q)) m7) m6) m5) m4)) m3
              else
                lkCps S_validApp (st, w, ()) (fun (vid, ()) m4 =>
                  if vid = 0xFFFFFFFFFFFFFFFF#64 then exitWith w 1#32 m4
                  else if vid ≠ 0xFFFFFFFFFFFFFFFE#64 then exitWith w 0#32 m4
                  else exitWith w 12#32 m4) m3) m2)) m1) m

@[expose] def lkIndCheckPositivitySpec
    (S_whnf : Spec [i64, i64] [i64]) (S_hasOcc : Spec [i64, i64] [i32])
    (S_mkLoc : Spec [i64, i64] [i64]) (S_inst1 : Spec [i64, i64, i64] [i64])
    (S_validApp : Spec [i64, i64] [i64]) : Spec [i64, i64] [i32] :=
  fun (st, t, ()) m Q _ =>
    ∃ (rt savedHd savedNum : BitVec 64) (R0 : Mem 64 → Prop),
      (cell64 st rt ⋆ cell64 (st + 48#64) savedHd ⋆ cell64 (st + 56#64) savedNum ⋆ R0) m ∧
      lkCps lkIncSpec (savedHd, ()) (fun () =>
      lkCps lkIncSpec (t, ()) (fun () m2 =>
        (∃ R2, (cell64 st rt ⋆ R2) m2) ∧
        ∃ fuel : Nat, lkIndPosLoop S_whnf S_hasOcc S_mkLoc S_inst1 S_validApp
          st rt savedHd savedNum fuel t m2 Q)) m

private theorem lk_ind_pos_exit_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec) {st rt savedHd savedNum cur : BitVec 64}
    {rc : BitVec 32} {m0 : Mem 64}
    (hEx : lkIndPosExit rt (st + 48#64) savedHd savedNum cur rc Q m0) :
    wp Γ Q X
      (Expr.call "lk_dec" (as := [i64, i64]) (bs := [i32])
        (Arg.var (t := i64) rt, Arg.var (t := i64) cur, ()) fun _ =>
        Expr.load i64 (Arg.var (t := i64) (st + 48#64)) fun curHd =>
          Expr.store (t := i64) (Arg.var (t := i64) savedHd) (Arg.var (t := i64) (st + 48#64))
            (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var (t := i64) (st + 48#64), Arg.imm 8, ()))
              fun p =>
              Expr.store (t := i64) (Arg.var (t := i64) savedNum) (Arg.var (t := i64) p.fst)
                (Expr.call "lk_dec" (as := [i64, i64]) (bs := [i32])
                  (Arg.var (t := i64) rt, Arg.var (t := i64) curHd, ()) fun _ =>
                  Expr.ret (rs := [i32]) (Arg.imm (t := i32) rc, ())))) m0 := by
  refine wp_call_m hDec lkDecCoreSpec_mono hEx fun _ m1 ⟨curHd, curNum, R1, hm1, hAfter⟩ => ?_
  sym => fsteps_nogrp; ftactic =>
    rename_i hm2
    exact wp_call_m hDec lkDecCoreSpec_mono (hAfter _ (by framecalc using hm2))
      fun _ _ hq => by sym => fsteps

theorem lk_ind_check_positivity_wp (Γ : Env)
    (S_whnf : Spec [i64, i64] [i64]) (hWhnfM : SpecMono S_whnf)
    (S_hasOcc : Spec [i64, i64] [i32]) (hOccM : SpecMono S_hasOcc)
    (S_mkLoc : Spec [i64, i64] [i64]) (hMkLocM : SpecMono S_mkLoc)
    (S_inst1 : Spec [i64, i64, i64] [i64]) (hInstM : SpecMono S_inst1)
    (S_validApp : Spec [i64, i64] [i64]) (hValM : SpecMono S_validApp)
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hWhnf : Γ.Has "lk_ind_tc_whnf" S_whnf) (hOcc : Γ.Has "lk_ind_has_ind_occ" S_hasOcc)
    (hMkLoc : Γ.Has "lk_ind_mk_local_decl_for" S_mkLoc)
    (hInst : Γ.Has "lk_expr_instantiate1" S_inst1)
    (hVal : Γ.Has "lk_ind_is_valid_ind_app" S_validApp) :
    ∀ xs m Q X, lkIndCheckPositivitySpec S_whnf S_hasOcc S_mkLoc S_inst1 S_validApp xs m Q X →
      Func.wp Γ lk_ind_check_positivity.body xs m Q X := by
  dsimp [lk_ind_check_positivity]
  rintro ⟨st, t, ⟨⟩⟩ m Q X ⟨rt, savedHd, savedNum, R0, hm0, hIncS⟩
  unfold Func.wp lk_ind_check_positivity_body
  have hExit := @lk_ind_pos_exit_wp Γ Q X hDec st rt savedHd savedNum
  sym => fsteps_nogrp; ftactic =>
    refine wp_call_m hInc lkIncSpec_mono hIncS fun () _ h1 => ?_
    refine wp_call_m hInc lkIncSpec_mono h1 fun () m2 ⟨⟨R2, hm2⟩, fuel0, hLoop0⟩ => ?_
    sym => fsteps_nogrp; ftactic =>
      refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × Nat)
        (fun s => (rt, s.1, ())) (fun s => s.2) (fun _ => True)
        (fun s m3 => lkIndPosLoop S_whnf S_hasOcc S_mkLoc S_inst1 S_validApp
          st rt savedHd savedNum s.2 s.1 m3 Q)
        emp (fun _L hL => hL (t, fuel0) m2 trivial (by rw [sep_emp]; exact hLoop0))
        fun _L ⟨cur, fuel⟩ m3 _ hInv ih => ?_
      rw [sep_emp] at hInv; dsimp only [Blocks.get] at hInv ⊢
      cases fuel with
      | zero => exact False.elim hInv
      | succ f =>
        sym => fsteps_nogrp; ftactic =>
          refine wp_call_m hWhnf hWhnfM hInv ?_; rintro ⟨w, ⟨⟩⟩ m4 h4; dsimp only at h4
          by_cases hw0 : w = 0#64
          · rw [ite_eq_left hw0] at h4; subst hw0; clear ih
            sym => fsteps_nogrp; ftactic => exact hExit h4
          rw [ite_eq_right hw0] at h4
          sym => fsteps_nogrp; ftactic =>
            refine wp_call_m hDec lkDecCoreSpec_mono h4 fun _ _ h5 => ?_
            refine wp_call_m hOcc hOccM h5 ?_; rintro ⟨ho, ⟨⟩⟩ m5 h6; dsimp only at h6
            by_cases hho2 : ho = 2#32
            · rw [ite_eq_left hho2] at h6; subst hho2; clear ih
              sym => fsteps_nogrp; ftactic => exact hExit h6
            rw [ite_eq_right hho2] at h6
            by_cases hho0 : ho = 0#32
            · rw [ite_eq_left hho0] at h6; subst hho0; clear ih
              sym => fsteps_nogrp; ftactic => exact hExit h6
            rw [ite_eq_right hho0] at h6
            sym => fsteps_nogrp; ftactic =>
              refine wp_call_m hTag lkObjTagSpec_mono h6 ?_
              rintro ⟨tag, ⟨⟩⟩ m6 h7; dsimp only at h7
              by_cases ht7 : tag = 7#32
              · rw [ite_eq_left ht7] at h7; subst ht7
                sym => fsteps_nogrp; ftactic =>
                  refine wp_call_m hGet lkCtorGetSpec_mono h7 ?_
                  rintro ⟨dom, ⟨⟩⟩ _ h8; dsimp only at h8
                  refine wp_call_m hOcc hOccM h8 ?_; rintro ⟨dho, ⟨⟩⟩ m7 h9; dsimp only at h9
                  by_cases hd2 : dho = 2#32
                  · rw [ite_eq_left hd2] at h9; subst hd2; clear ih
                    sym => fsteps_nogrp; ftactic => exact hExit h9
                  rw [ite_eq_right hd2] at h9
                  by_cases hd0 : dho ≠ 0#32
                  · rw [ite_eq_left hd0] at h9; clear ih
                    sym => fsteps_nogrp; ftactic => exact hExit h9
                  rw [ite_eq_right hd0] at h9; have hd0' : dho = 0#32 := Decidable.of_not_not hd0
                  subst hd0'
                  sym => fsteps_nogrp; ftactic =>
                    refine wp_call_m hMkLoc hMkLocM h9 ?_
                    rintro ⟨loc, ⟨⟩⟩ m8 h10; dsimp only at h10
                    by_cases hl0 : loc = 0#64
                    · rw [ite_eq_left hl0] at h10; subst hl0; clear ih
                      sym => fsteps_nogrp; ftactic => exact hExit h10
                    rw [ite_eq_right hl0] at h10; rcases h10 with ⟨⟨R8, hm8⟩, hGetB⟩
                    sym => fsteps_nogrp; ftactic =>
                      refine wp_call_m hGet lkCtorGetSpec_mono hGetB ?_
                      rintro ⟨body, ⟨⟩⟩ m9 ⟨⟨R9, hm9⟩, hInstS⟩; clear hm8
                      sym => fsteps_nogrp; ftactic =>
                        refine wp_call_m hInst hInstM hInstS ?_
                        rintro ⟨nxt, ⟨⟩⟩ m10 h11; dsimp only at h11
                        by_cases hn0 : nxt = 0#64
                        · rw [ite_eq_left hn0] at h11; subst hn0; clear ih
                          sym => fsteps_nogrp; ftactic =>
                            refine wp_call_m hDec lkDecCoreSpec_mono h11 fun _ _ hEx => hExit hEx
                        rw [ite_eq_right hn0] at h11
                        sym => fsteps_nogrp; ftactic =>
                          refine wp_call_m hDec lkDecCoreSpec_mono h11 fun _ _ h12 => ?_
                          refine wp_call_m hDec lkDecCoreSpec_mono h12 fun _ m11 hNext => ?_
                          exact ih (nxt, f) m11 (by dsimp only; omega) trivial
                            (by rw [sep_emp]; exact hNext)
              · rw [ite_eq_right ht7] at h7; clear ih
                sym => fsteps_nogrp; ftactic =>
                  refine wp_call_m hVal hValM h7 ?_; rintro ⟨vid, ⟨⟩⟩ m7 h8; dsimp only at h8
                  by_cases hvo : vid = 0xFFFFFFFFFFFFFFFF#64
                  · rw [ite_eq_left hvo] at h8; subst hvo
                    sym => fsteps_nogrp; ftactic => exact hExit h8
                  rw [ite_eq_right hvo] at h8
                  by_cases hvn : vid ≠ 0xFFFFFFFFFFFFFFFE#64
                  · rw [ite_eq_left hvn] at h8; sym => fsteps_nogrp; ftactic => exact hExit h8
                  rw [ite_eq_right hvn] at h8
                  have hvn' : vid = 0xFFFFFFFFFFFFFFFE#64 := Decidable.of_not_not hvn; subst hvn'
                  sym => fsteps_nogrp; ftactic => exact hExit h8

theorem lkIndPosExit_mono {rt lctx sH sN cur : BitVec 64} {rc : BitVec 32} {m : Mem 64}
    {Q1 Q2 : Post [i32]} (h : lkIndPosExit rt lctx sH sN cur rc Q1 m)
    (himp : ∀ m', Q1 (rc, ()) m' → Q2 (rc, ()) m') :
    lkIndPosExit rt lctx sH sN cur rc Q2 m :=
  lkCps_mono lkDecCoreSpec_mono h fun _ _ ⟨cH, cN, R, hm, hA⟩ =>
    ⟨cH, cN, R, hm, fun m2 hm2 => lkCps_mono lkDecCoreSpec_mono (hA m2 hm2) fun _ m3 => himp m3⟩

/-! ## 4. `lk_ind_elim_only_at_zero` -/

/-- Exact CPS contract for an inlined `lean::ScopedObjVec::~ScopedObjVec()` destructor. -/
@[expose] def lkScopedObjVecDtor (rt v : BitVec 64) (Q : Mem 64 → Prop) (m : Mem 64) : Prop :=
  if v = 0#64 then Q m
  else
    ∃ (data sz cap : BitVec 64),
      if data = 0#64 then
        (∃ R, (lkIndObjVecMem v 0#64 sz cap ⋆ R) m) ∧
        lkCps c0MheapFreeSpec (rt, v, ()) (fun () m1 => Q m1) m
      else
        ∃ (xs : List (BitVec 64)),
          xs.length = sz.toNat ∧ sz.toNat * 8 < 2 ^ 64 ∧
          lkIndDecListKeep rt
            (fun m' => ∃ Rk, (lkIndObjVecMem v data sz cap ⋆ lkU64Array data xs ⋆ Rk) m')
            xs m fun m1 =>
              lkCps c0MheapFreeSpec (rt, data, ()) (fun () =>
                lkCps c0MheapFreeSpec (rt, v, ()) (fun () m2 => Q m2)) m1

/-- 1-`ScopedObjVec` + `own_t` + `ScopedLctx` RAII exit sequence for `lk_ind_elim_only_at_zero`. -/
@[expose] def lkElimExit1 (rt lctx savedHd savedNum chkV curT : BitVec 64) (rc : BitVec 32)
    (Q : Post [i32]) (m : Mem 64) : Prop :=
  lkScopedObjVecDtor rt chkV (lkIndPosExit rt lctx savedHd savedNum curT rc Q) m

/-- 2-`ScopedObjVec` (`rargs`, `to_check`) + `own_t` + `ScopedLctx` RAII exit sequence. -/
@[expose] def lkElimExit2 (rt lctx savedHd savedNum rargsV chkV curT : BitVec 64) (rc : BitVec 32)
    (Q : Post [i32]) (m : Mem 64) : Prop :=
  lkScopedObjVecDtor rt rargsV (lkElimExit1 rt lctx savedHd savedNum chkV curT rc Q) m

/-- Inner return-arg scan (`for j < rargs->size: lk_expr_eqv(arg, rargs[j])`). -/
@[expose] def lkElimInnerScan (S_eqv : Spec [i64, i64, i64, i64] [i32])
    (rt pool arg : BitVec 64) (Keep : Mem 64 → Prop) :
    List (BitVec 64) → Mem 64 → (BitVec 32 → Mem 64 → Prop) → (Mem 64 → Prop) → Prop
  | [], m, Qfound, _ => Keep m ∧ Qfound 0#32 m
  | r :: rest, m, Qfound, Qoom =>
    Keep m ∧
    lkCps S_eqv (rt, pool, arg, r, ()) (fun (eq, ()) m1 =>
      if eq = 2#32 then Qoom m1
      else if eq = 1#32 then Qfound 1#32 m1
      else lkElimInnerScan S_eqv rt pool arg Keep rest m1 Qfound Qoom) m

/-- Outer non-Prop field scan (`for k < to_check->size`). -/
@[expose] def lkElimOuterScan (S_eqv : Spec [i64, i64, i64, i64] [i32])
    (rt pool : BitVec 64) (rargsXs : List (BitVec 64)) (Keep : Mem 64 → Prop) :
    List (BitVec 64) → Mem 64 → (BitVec 32 → Mem 64 → Prop) → Prop
  | [], m, Qres => Keep m ∧ Qres 0#32 m
  | arg :: rest, m, Qres =>
    Keep m ∧
    lkElimInnerScan S_eqv rt pool arg Keep rargsXs m
      (fun found m1 =>
        if found = 0#32 then Qres 1#32 m1
        else lkElimOuterScan S_eqv rt pool rargsXs Keep rest m1 Qres)
      (fun mO => Qres 2#32 mO)

/-- Post-field-check instantiation step of `lk_ind_elim_only_at_zero`'s binder-peeling loop. -/
@[expose] def lkElimAfterField (S_inst1 : Spec [i64, i64, i64] [i64])
    (st rt savedHd savedNum chkV curT fv : BitVec 64) (Q : Post [i32])
    (Qnext : BitVec 64 → Mem 64 → Prop) (m3 : Mem 64) : Prop :=
  (∃ R3, (cell64 st rt ⋆ R3) m3) ∧
  lkCps lkCtorGetSpec (curT, 2#32, ()) (fun (body, ()) m4 =>
    (∃ R4, (cell64 st rt ⋆ R4) m4) ∧
    lkCps S_inst1 (rt, body, fv, ()) (fun (nxt, ()) m5 =>
      if nxt = 0#64 then
        lkCps lkDecCoreSpec (rt, fv, ()) (fun _ m6 =>
          lkElimExit1 rt (st + 48#64) savedHd savedNum chkV curT 2#32 Q m6) m5
      else
        lkCps lkDecCoreSpec (rt, curT, ()) (fun _ =>
        lkCps lkDecCoreSpec (rt, fv, ()) (fun _ m6 => Qnext nxt m6)) m5) m4) m3

/-- One `ForallE` body step of `lk_ind_elim_only_at_zero`'s binder-peeling loop. -/
@[expose] def lkElimPeelStep
    (S_mkLoc : Spec [i64, i64] [i64]) (S_ensTy : Spec [i64, i64] [i64])
    (S_pushB : Spec [i64, i64, i64] [i32]) (S_inst1 : Spec [i64, i64, i64] [i64])
    (st rt savedHd savedNum chkV curT i : BitVec 64) (Q : Post [i32])
    (Qnext : BitVec 64 → Mem 64 → Prop) (m1 : Mem 64) : Prop :=
  let ex1 (rc : BitVec 32) (m' : Mem 64) :=
    lkElimExit1 rt (st + 48#64) savedHd savedNum chkV curT rc Q m'
  lkCps S_mkLoc (st, curT, ()) (fun (fv, ()) m2 =>
    if fv = 0#64 then ex1 2#32 m2
    else
      ∃ (np : BitVec 64) (R2 : Mem 64 → Prop),
        (cell64 st rt ⋆ cell64 (st + 80#64) np ⋆ R2) m2 ∧
      let afterF := lkElimAfterField S_inst1 st rt savedHd savedNum chkV curT fv Q Qnext
      if i.ult np = false then
        lkCps lkCtorGetSpec (curT, 1#32, ()) (fun (dom, ()) =>
        lkCps S_ensTy (st, dom, ()) (fun (s, ()) m3 =>
          if s = 0#64 then lkCps lkDecCoreSpec (rt, fv, ()) (fun _ m4 => ex1 2#32 m4) m3
          else
            (∃ R3, (cell64 st rt ⋆ R3) m3) ∧
            lkCps lkCtorGetSpec (s, 0#32, ()) (fun (sl, ()) m4 =>
              (∃ R4, (cell64 st rt ⋆ R4) m4) ∧
              lkCps lkLevelNormalizesToZeroSpec (rt, sl, ()) (fun (nz, ()) m5 =>
                (∃ R5, (cell64 st rt ⋆ R5) m5) ∧
                lkCps lkDecCoreSpec (rt, s, ()) (fun _ m6 =>
                  if nz = 2#32 then
                    lkCps lkDecCoreSpec (rt, fv, ()) (fun _ m7 => ex1 2#32 m7) m6
                  else if nz = 0#32 then
                    (∃ R6, (cell64 st rt ⋆ R6) m6) ∧
                    lkCps S_pushB (rt, chkV, fv, ()) (fun (ok, ()) m7 =>
                      if ok = 0#32 then
                        lkCps lkDecCoreSpec (rt, fv, ()) (fun _ m8 => ex1 2#32 m8) m7
                      else afterF m7) m6
                  else afterF m6) m5) m4) m3)) m2
      else afterF m2) m1

/-- Binder-peeling loop of `lk_ind_elim_only_at_zero`. -/
@[expose] def lkElimPeelLoop
    (S_mkLoc : Spec [i64, i64] [i64]) (S_ensTy : Spec [i64, i64] [i64])
    (S_pushB : Spec [i64, i64, i64] [i32]) (S_inst1 : Spec [i64, i64, i64] [i64])
    (st rt savedHd savedNum chkV : BitVec 64) :
    Nat → BitVec 64 → BitVec 64 → Mem 64 → Post [i32] → (BitVec 64 → Mem 64 → Prop) → Prop
  | 0, curT, _, m, _, Qdone =>
    lkCps lkObjTagSpec (curT, ()) (fun (tag, ()) m1 => tag ≠ 7#32 ∧ Qdone curT m1) m
  | fuel + 1, curT, i, m, Q, Qdone =>
    lkCps lkObjTagSpec (curT, ()) (fun (tag, ()) m1 =>
      if tag ≠ 7#32 then Qdone curT m1
      else lkElimPeelStep S_mkLoc S_ensTy S_pushB S_inst1 st rt savedHd savedNum chkV curT i Q
        (fun nxt m6 => lkElimPeelLoop S_mkLoc S_ensTy S_pushB S_inst1
          st rt savedHd savedNum chkV fuel nxt (i + 1#64) m6 Q Qdone) m1) m

/-- Post-loop Phase 2 of `lk_ind_elim_only_at_zero`: return-arg extraction + nested scan. -/
@[expose] def lkElimPhase2
    (S_getApp : Spec [i64, i64, i64] [i64]) (S_eqv : Spec [i64, i64, i64, i64] [i32])
    (st rt savedHd savedNum chkV : BitVec 64) (Q : Post [i32]) (curT : BitVec 64)
    (m4 : Mem 64) : Prop :=
  (∃ R5, (cell64 st rt ⋆ R5) m4) ∧
  lkCps lkIndObjVecNewSpec (rt, ()) (fun (rargsV, ()) m5 =>
    if rargsV = 0#64 then
      lkElimExit1 rt (st + 48#64) savedHd savedNum chkV curT 2#32 Q m5
    else
      (∃ R6, (cell64 st rt ⋆ R6) m5) ∧
      lkCps S_getApp (rt, curT, rargsV, ()) (fun (hd, ()) m6 =>
        if hd = 0#64 then
          lkElimExit2 rt (st + 48#64) savedHd savedNum rargsV chkV curT 2#32 Q m6
        else
          ∃ (pool chkD chkSz chkC raD raSz raC : BitVec 64) (chkXs raXs : List (BitVec 64)),
            chkXs.length = chkSz.toNat ∧ chkSz.toNat * 8 < 2 ^ 64 ∧
            raXs.length = raSz.toNat ∧ raSz.toNat * 8 < 2 ^ 64 ∧
            lkElimOuterScan S_eqv rt pool raXs
              (fun m' => ∃ Rk, (cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
                lkIndObjVecMem chkV chkD chkSz chkC ⋆ lkU64Array chkD chkXs ⋆
                lkIndObjVecMem rargsV raD raSz raC ⋆ lkU64Array raD raXs ⋆ Rk) m')
              chkXs m6 fun rc m7 =>
                lkElimExit2 rt (st + 48#64) savedHd savedNum rargsV chkV curT rc Q m7) m5) m4

/-- Full CPS contract for `lk_ind_elim_only_at_zero` (`inductive.cpp:510-565`). -/
@[expose] def lkIndElimOnlyAtZeroSpec
    (S_mkLoc : Spec [i64, i64] [i64]) (S_ensTy : Spec [i64, i64] [i64])
    (S_pushB : Spec [i64, i64, i64] [i32]) (S_inst1 : Spec [i64, i64, i64] [i64])
    (S_getApp : Spec [i64, i64, i64] [i64]) (S_eqv : Spec [i64, i64, i64, i64] [i32]) :
    Spec [i64] [i32] :=
  fun (st, ()) m Q _ =>
    ∃ (isNotZ : BitVec 32) (indSz : BitVec 64) (R0 : Mem 64 → Prop),
      (cell (t := i32) (st + 120#64) isNotZ ⋆ cell64 (st + 176#64) indSz ⋆ R0) m ∧
      if isNotZ ≠ 0#32 then Q (0#32, ()) m
      else if (1#64 : BitVec 64).ult indSz = true then Q (1#32, ()) m
      else
        ∃ (indData it0 : BitVec 64) (R1 : Mem 64 → Prop),
          (cell64 (st + 168#64) indData ⋆ cell64 indData it0 ⋆ R1) m ∧
          lkCps (lkFieldGetSpec 2) (it0, ()) (fun (ctors, ()) =>
          lkCps lkListLenSpec (ctors, ()) (fun (nCt, ()) m1 =>
            if (1#64 : BitVec 64).ult nCt = true then Q (1#32, ()) m1
            else if nCt = 0#64 then Q (0#32, ()) m1
            else
              ∃ (rt savedHd savedNum : BitVec 64) (R2 : Mem 64 → Prop),
                (cell64 st rt ⋆ cell64 (st + 48#64) savedHd ⋆
                 cell64 (st + 56#64) savedNum ⋆ R2) m1 ∧
                lkCps lkIncSpec (savedHd, ()) (fun () =>
                lkCps lkCtorGetSpec (ctors, 0#32, ()) (fun (c0, ()) =>
                lkCps (lkFieldGetSpec 1) (c0, ()) (fun (t0, ()) =>
                lkCps lkIncSpec (t0, ()) (fun () m2 =>
                  (∃ R3, (cell64 st rt ⋆ R3) m2) ∧
                  lkCps lkIndObjVecNewSpec (rt, ()) (fun (chkV, ()) m3 =>
                    if chkV = 0#64 then
                      lkIndPosExit rt (st + 48#64) savedHd savedNum t0 2#32 Q m3
                    else
                      (∃ R4, (cell64 st rt ⋆ R4) m3) ∧
                      ∃ fuel : Nat,
                        lkElimPeelLoop S_mkLoc S_ensTy S_pushB S_inst1
                          st rt savedHd savedNum chkV fuel t0 0#64 m3 Q
                          (lkElimPhase2 S_getApp S_eqv st rt savedHd savedNum chkV Q)) m2)))) m1)) m

theorem lkIndObjVecNewSpec_mono2 : SpecMono lkIndObjVecNewSpec := by
  rintro ⟨rt, ⟨⟩⟩ m Q1 Q2 _ _ ⟨regs, live, R, hm, hk⟩ himp
  refine ⟨regs, live, R, hm, fun raw m1 hres => ?_⟩
  have h1 := hk raw m1 hres; dsimp only at h1 ⊢
  by_cases hr0 : raw = 0#64
  · rw [ite_eq_left hr0] at h1 ⊢; exact himp _ _ h1
  · rw [ite_eq_right hr0] at h1 ⊢; rcases h1 with ⟨R1, hm1, hk1⟩
    exact ⟨R1, hm1, fun m2 hm2 => himp _ _ (hk1 m2 hm2)⟩

theorem lkLevelNormalizesToZeroSpec_mono2 : SpecMono lkLevelNormalizesToZeroSpec := by
  rintro ⟨rt, u, ⟨⟩⟩ m Q1 Q2 _ _ ⟨NatAt, lu, regs, live, mR, hm, hlu, hQ⟩ himp
  exact ⟨NatAt, lu, regs, live, mR, hm, hlu,
    fun res r' m' hg hm' hr => himp _ _ (hQ res r' m' hg hm' hr)⟩

end

private theorem scoped_objvec_dtor_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec) (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    {rt v : BitVec 64} {m : Mem 64} {Qafter : Mem 64 → Prop}
    {k_after : Expr Val Cont [i32]}
    (hDtor : lkScopedObjVecDtor rt v Qafter m)
    (hCont : ∀ m', Qafter m' → wp Γ Q X k_after m') :
    wp Γ Q X
      (Expr.group (sig := [[]])
        (fun _ => Blocks.cons (fun _ => k_after) Blocks.nil)
        (fun Js =>
          Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i64 Ty.bool (by decide))
            (Arg.var (t := i64) v, Arg.imm 0, ())) fun p =>
          Expr.jnz (Arg.var p.fst)
            (Expr.group (sig := [[]])
              (fun _ => Blocks.cons
                (fun _ => Expr.call "c0_mheap_free" (as := [i64, i64]) (bs := [])
                  (Arg.var (t := i64) rt, Arg.var (t := i64) v, ()) fun _ =>
                  Expr.jump Js.fst ()) Blocks.nil)
              (fun Js1 =>
                Expr.load i64 (Arg.var (t := i64) v) fun ld =>
                Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i64 Ty.bool (by decide))
                  (Arg.var ld, Arg.imm 0, ())) fun p1 =>
                Expr.jnz (Arg.var p1.fst)
                  (Expr.group (sig := [[i64]])
                    (fun Js2 => Blocks.cons
                      (fun p2 =>
                        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var (t := i64) v, Arg.imm 8, ()))
                          fun p3 =>
                        Expr.load i64 (Arg.var p3.fst) fun ldSz =>
                        Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i64 Ty.bool (by decide))
                          (Arg.var p2.fst, Arg.var ldSz, ())) fun p4 =>
                        Expr.jnz (Arg.var p4.fst)
                          (Expr.load i64 (Arg.var (t := i64) v) fun ldD =>
                            Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p2.fst, Arg.imm 8, ()))
                              fun p5 =>
                            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ldD, Arg.var p5.fst, ()))
                              fun p6 =>
                            Expr.load i64 (Arg.var p6.fst) fun ldE =>
                            Expr.call "lk_dec" (as := [i64, i64]) (bs := [i32])
                              (Arg.var (t := i64) rt, Arg.var ldE, ()) fun _ =>
                            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p2.fst, Arg.imm 1, ()))
                              fun p7 => Expr.jump Js2.fst (Arg.var p7.fst, ()))
                          (Expr.load i64 (Arg.var (t := i64) v) fun ldD =>
                            Expr.call "c0_mheap_free" (as := [i64, i64]) (bs := [])
                              (Arg.var (t := i64) rt, Arg.var ldD, ()) fun _ =>
                              Expr.jump Js1.fst ())) Blocks.nil)
                    (fun Js2 => Expr.jump Js2.fst (Arg.imm 0, ())))
                  (Expr.jump Js1.fst ())))
            (Expr.jump Js.fst ()))) m := by
  dsimp only [lkScopedObjVecDtor] at hDtor
  refine wp_join_state0 (α := Unit) (fun _ m' => Qafter m')
    (fun _J _ m' hq => hCont m' hq) (fun J hJ => ?_)
  by_cases hv0 : v = 0#64
  · rw [ite_eq_left hv0] at hDtor; subst hv0
    have hJ' : J () m := hJ () m hDtor; clear hJ; sym => fsteps
  rw [ite_eq_right hv0] at hDtor; rcases hDtor with ⟨data, sz, cap, hbr⟩
  sym => fsteps_nogrp; ftactic =>
    refine wp_join_state0 (α := Unit)
      (fun _ m' => lkCps c0MheapFreeSpec (rt, v, ()) (fun () m1 => Qafter m1) m')
      (fun _J1 _ m' hFrV => wp_call_m hFree c0MheapFreeSpec_mono hFrV fun () m1 hq => hJ () m1 hq)
      (fun J1 hJ1 => ?_)
    by_cases hd0 : data = 0#64
    · rw [ite_eq_left hd0] at hbr; subst hd0; rcases hbr with ⟨⟨R, hm⟩, hFrV⟩
      unfold lkIndObjVecMem at hm
      have hJ1' : J1 () m := hJ1 () m hFrV; clear hJ1; sym => fsteps
    rw [ite_eq_right hd0] at hbr; rcases hbr with ⟨xs, hlen, hfit, hCh⟩
    let Keep : Mem 64 → Prop := fun m' =>
      ∃ Rk, (lkIndObjVecMem v data sz cap ⋆ lkU64Array data xs ⋆ Rk) m'
    have hK0 : Keep m := by cases xs with | nil => exact hCh.1 | cons _ _ => exact hCh.1
    rcases hK0 with ⟨R0, hm0⟩; unfold lkIndObjVecMem at hm0
    sym => fsteps_nogrp; ftactic =>
      refine wp_while_record (ts := [i64]) (α := BitVec 64)
        (fun i => (i, ())) (fun i => sz.toNat - i.toNat) (fun i => i.toNat ≤ sz.toNat)
        (fun i m1 => lkIndDecListKeep rt Keep (xs.drop i.toNat) m1 fun m2 =>
          lkCps c0MheapFreeSpec (rt, data, ()) (fun () =>
            lkCps c0MheapFreeSpec (rt, v, ()) (fun () m3 => Qafter m3)) m2)
        emp (fun _L hL => hL 0#64 m (Nat.zero_le _) (by simpa [sep_emp, Keep] using hCh))
        fun _L i m1 hile hInv ih => ?_
      rw [sep_emp] at hInv; dsimp only [Blocks.get] at hile hInv ⊢
      by_cases hilt : i.toNat < sz.toNat
      · have hult : i.ult sz = true := by simp [BitVec.ult, hilt]
        have hi1 := bv64_add1_lt2 hilt
        have hdp : xs.drop i.toNat = (xs[i.toNat]'(by omega)) :: xs.drop (i.toNat + 1) :=
          List.drop_eq_getElem_cons (by omega)
        rw [hdp] at hInv; unfold lkIndDecListKeep at hInv; rcases hInv with ⟨⟨Rk, hmK⟩, hStep⟩
        have hm8 := bv64_mul8_ofNat i (by omega)
        have hsp := lkU64Array_split data xs i.toNat (by omega)
        have hmEl : (lkIndObjVecMem v data sz cap ⋆
            cell64 (data + i * 8#64) (xs[i.toNat]'(by omega)) ⋆
            (lkU64Array data (xs.take i.toNat) ⋆
             lkU64Array (data + BitVec.ofNat 64 ((i.toNat + 1) * 8))
               (xs.drop (i.toNat + 1)) ⋆ Rk)) m1 := by
          rw [hm8]; rw [hsp] at hmK; framecalc using hmK
        unfold lkIndObjVecMem at hmEl; clear hmK
        sym => fsteps; ftactic =>
          refine wp_call_m hDec lkDecCoreSpec_mono hStep fun _ m2 hNext => ?_
          have hgo := ih (i + 1#64) m2 (by rw [hi1]; omega) (by rw [hi1]; omega)
            (by rw [sep_emp, hi1]; exact hNext)
          clear ih; sym => fsteps
      · have hult : i.ult sz = false := by simp [BitVec.ult, hilt]
        have hdnil : xs.drop i.toNat = [] := List.drop_eq_nil_of_le (by omega)
        rw [hdnil] at hInv; unfold lkIndDecListKeep at hInv; rcases hInv with ⟨⟨Rk, hmK⟩, hFrD⟩
        unfold lkIndObjVecMem at hmK; clear ih
        sym => fsteps_nogrp; ftactic =>
          exact wp_call_m hFree c0MheapFreeSpec_mono hFrD fun () m2 hFrV => hJ1 () m2 hFrV

public section

theorem lk_ind_elim_only_at_zero_wp (Γ : Env)
    (S_mkLoc : Spec [i64, i64] [i64]) (hMkLocM : SpecMono S_mkLoc)
    (S_ensTy : Spec [i64, i64] [i64]) (hEnsM : SpecMono S_ensTy)
    (S_pushB : Spec [i64, i64, i64] [i32]) (hPushM : SpecMono S_pushB)
    (S_inst1 : Spec [i64, i64, i64] [i64]) (hInstM : SpecMono S_inst1)
    (S_getApp : Spec [i64, i64, i64] [i64]) (hAppM : SpecMono S_getApp)
    (S_eqv : Spec [i64, i64, i64, i64] [i32]) (hEqvM : SpecMono S_eqv)
    (hCtors : Γ.Has "lk_indtype_ctors" (lkFieldGetSpec 2))
    (hLen : Γ.Has "lk_list_len" lkListLenSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hCtorTy : Γ.Has "lk_ctor_decl_type" (lkFieldGetSpec 1))
    (hOvNew : Γ.Has "lk_ind_objvec_new" lkIndObjVecNewSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hNormZ : Γ.Has "lk_level_normalizes_to_zero" lkLevelNormalizesToZeroSpec)
    (hMkLoc : Γ.Has "lk_ind_mk_local_decl_for" S_mkLoc)
    (hEnsTy : Γ.Has "lk_ind_tc_ensure_type" S_ensTy)
    (hPushB : Γ.Has "lk_ind_objvec_push_borrowed" S_pushB)
    (hInst : Γ.Has "lk_expr_instantiate1" S_inst1)
    (hGetApp : Γ.Has "lk_ind_get_app_args" S_getApp)
    (hEqv : Γ.Has "lk_expr_eqv" S_eqv) :
    ∀ xs m Q X, lkIndElimOnlyAtZeroSpec S_mkLoc S_ensTy S_pushB S_inst1 S_getApp S_eqv xs m Q X →
      Func.wp Γ lk_ind_elim_only_at_zero.body xs m Q X := by
  dsimp [lk_ind_elim_only_at_zero]
  rintro ⟨st, ⟨⟩⟩ m Q X ⟨isNotZ, indSz, R0, hm0, hSpec⟩
  unfold Func.wp lk_ind_elim_only_at_zero_body
  by_cases hnz : isNotZ ≠ 0#32
  · rw [ite_eq_left hnz] at hSpec; sym => fsteps
  rw [ite_eq_right hnz] at hSpec; have hnz0 : isNotZ = 0#32 := Decidable.of_not_not hnz; subst hnz0
  by_cases hsz : (1#64 : BitVec 64).ult indSz = true
  · rw [ite_eq_left hsz] at hSpec; sym => fsteps
  rw [ite_eq_right hsz] at hSpec
  have hszF : (1#64 : BitVec 64).ult indSz = false := Bool.eq_false_iff.mpr hsz
  rcases hSpec with ⟨indData, it0, R1, hm1, hCtS⟩
  sym => fsteps_nogrp; ftactic =>
    clear hm0
    sym => fsteps_nogrp; ftactic =>
      refine wp_call_m hCtors (lkFieldGetSpec_mono 2) hCtS ?_
      rintro ⟨ctors, ⟨⟩⟩ _ h1; dsimp only at h1
      refine wp_call_m hLen lkListLenSpec_mono h1 ?_; rintro ⟨nCt, ⟨⟩⟩ m1 h2; dsimp only at h2
      by_cases hgt1 : (1#64 : BitVec 64).ult nCt = true
      · rw [ite_eq_left hgt1] at h2; sym => fsteps
      rw [ite_eq_right hgt1] at h2
      have hgt1F : (1#64 : BitVec 64).ult nCt = false := Bool.eq_false_iff.mpr hgt1
      by_cases hnc0 : nCt = 0#64
      · rw [ite_eq_left hnc0] at h2; subst hnc0; sym => fsteps
      rw [ite_eq_right hnc0] at h2
      rcases h2 with ⟨rt, savedHd, savedNum, R2, hm2, hInc1⟩
      have hExit0 := @lk_ind_pos_exit_wp Γ Q X hDec st rt savedHd savedNum
      sym => fsteps_nogrp; ftactic =>
        refine wp_call_m hInc lkIncSpec_mono hInc1 fun () _ h3 => ?_
        refine wp_call_m hGet lkCtorGetSpec_mono h3 ?_; rintro ⟨c0, ⟨⟩⟩ _ h4; dsimp only at h4
        refine wp_call_m hCtorTy (lkFieldGetSpec_mono 1) h4 ?_
        rintro ⟨t0, ⟨⟩⟩ _ h5; dsimp only at h5
        refine wp_call_m hInc lkIncSpec_mono h5 fun () m2 ⟨⟨R3, hm3⟩, hOvNewS⟩ => ?_
        sym => fsteps_nogrp; ftactic =>
          refine wp_call_m hOvNew lkIndObjVecNewSpec_mono2 hOvNewS ?_
          rintro ⟨chkV, ⟨⟩⟩ m3 h6; dsimp only at h6
          by_cases hchk0 : chkV = 0#64
          · rw [ite_eq_left hchk0] at h6; subst hchk0
            sym => fsteps_nogrp; ftactic => exact hExit0 h6
          rw [ite_eq_right hchk0] at h6; rcases h6 with ⟨⟨R4, hm4⟩, fuel0, hLoop0⟩
          let Qdone := lkElimPhase2 S_getApp S_eqv st rt savedHd savedNum chkV Q
          sym => fsteps_nogrp; ftactic =>
            refine wp_while_record (ts := [i64, i64, i64])
              (α := BitVec 64 × BitVec 64 × Nat)
              (fun s => (rt, s.1, s.2.1, ())) (fun s => s.2.2) (fun _ => True)
              (fun s m4 => lkElimPeelLoop S_mkLoc S_ensTy S_pushB S_inst1
                st rt savedHd savedNum chkV s.2.2 s.1 s.2.1 m4 Q Qdone)
              emp (fun _L hL => hL (t0, 0#64, fuel0) m3 trivial (by rw [sep_emp]; exact hLoop0))
              fun _L ⟨curT, i, fuel⟩ m4 _ hInv ih => ?_
            rw [sep_emp] at hInv; dsimp only [Blocks.get] at hInv ⊢
            have hStepTag : lkCps lkObjTagSpec (curT, ()) (fun (tag, ()) m5 =>
                if tag ≠ 7#32 then Qdone curT m5
                else ∃ f, fuel = f + 1 ∧
                  lkElimPeelStep S_mkLoc S_ensTy S_pushB S_inst1 st rt savedHd savedNum chkV
                    curT i Q (fun nxt m6 => lkElimPeelLoop S_mkLoc S_ensTy S_pushB S_inst1
                      st rt savedHd savedNum chkV f nxt (i + 1#64) m6 Q Qdone) m5) m4 := by
              cases fuel with
              | zero =>
                exact lkCps_mono lkObjTagSpec_mono hInv fun ⟨tag, ⟨⟩⟩ m5 ⟨hne, hq⟩ => by
                  dsimp only; rw [ite_eq_left hne]; exact hq
              | succ f =>
                exact lkCps_mono lkObjTagSpec_mono hInv fun ⟨tag, ⟨⟩⟩ m5 h => by
                  dsimp only at h ⊢
                  by_cases hne : tag ≠ 7#32
                  · rw [ite_eq_left hne] at h ⊢; exact h
                  · rw [ite_eq_right hne] at h ⊢; exact ⟨f, rfl, h⟩
            refine wp_call_m hTag lkObjTagSpec_mono hStepTag ?_
            rintro ⟨tag, ⟨⟩⟩ m5 h5; dsimp only at h5
            by_cases hne7 : tag ≠ 7#32
            · rw [ite_eq_left hne7] at h5
              sym => fsteps_nogrp; ftactic =>
                rcases h5 with ⟨⟨R5, hm5⟩, hRaNew⟩; clear ih
                sym => fsteps_nogrp; ftactic =>
                  refine wp_call_m hOvNew lkIndObjVecNewSpec_mono2 hRaNew ?_
                  rintro ⟨rargsV, ⟨⟩⟩ m6 hRa; dsimp only at hRa
                  by_cases hra0 : rargsV = 0#64
                  · rw [ite_eq_left hra0] at hRa; subst hra0
                    sym => fsteps_nogrp; ftactic =>
                      exact scoped_objvec_dtor_wp hDec hFree hRa fun _ hEx => hExit0 hEx
                  rw [ite_eq_right hra0] at hRa; rcases hRa with ⟨⟨R6, hm6⟩, hGetAppS⟩
                  sym => fsteps_nogrp; ftactic =>
                    refine wp_call_m hGetApp hAppM hGetAppS ?_
                    rintro ⟨hd, ⟨⟩⟩ m7 hHd; dsimp only at hHd
                    by_cases hhd0 : hd = 0#64
                    · rw [ite_eq_left hhd0] at hHd; subst hhd0
                      sym => fsteps_nogrp; ftactic =>
                        exact scoped_objvec_dtor_wp hDec hFree hHd fun _ h1 =>
                          scoped_objvec_dtor_wp hDec hFree h1 fun _ hEx => hExit0 hEx
                    rw [ite_eq_right hhd0] at hHd
                    rcases hHd with ⟨pool, chkD, chkSz, chkC, raD, raSz, raC, chkXs, raXs,
                      hlc, hfc, hlr, hfr, hOut0⟩
                    let KeepS : Mem 64 → Prop := fun m' =>
                      ∃ Rk, (cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
                        lkIndObjVecMem chkV chkD chkSz chkC ⋆ lkU64Array chkD chkXs ⋆
                        lkIndObjVecMem rargsV raD raSz raC ⋆ lkU64Array raD raXs ⋆ Rk) m'
                    sym => fsteps_nogrp; ftactic =>
                      refine wp_while_record (ts := [i64]) (α := BitVec 64)
                        (fun k => (k, ())) (fun k => chkSz.toNat - k.toNat)
                        (fun k => k.toNat ≤ chkSz.toNat)
                        (fun k m8 => lkElimOuterScan S_eqv rt pool raXs KeepS (chkXs.drop k.toNat)
                          m8 fun rc m9 => lkElimExit2 rt (st + 48#64) savedHd savedNum
                            rargsV chkV curT rc Q m9)
                        emp (fun _L2 hL2 => hL2 0#64 m7 (Nat.zero_le _)
                          (by simpa [sep_emp, KeepS] using hOut0))
                        fun _L2 k m8 hkle hInvO ihO => ?_
                      rw [sep_emp] at hInvO; dsimp only [Blocks.get] at hkle hInvO ⊢
                      by_cases hklt : k.toNat < chkSz.toNat
                      · have hultK : k.ult chkSz = true := by simp [BitVec.ult, hklt]
                        have hk1 := bv64_add1_lt2 hklt
                        have hdpK : chkXs.drop k.toNat =
                            (chkXs[k.toNat]'(by omega)) :: chkXs.drop (k.toNat + 1) :=
                          List.drop_eq_getElem_cons (by omega)
                        rw [hdpK] at hInvO; unfold lkElimOuterScan at hInvO
                        rcases hInvO with ⟨⟨Rk, hmK⟩, hIn0⟩
                        have hm8K := bv64_mul8_ofNat k (by omega)
                        have hspK := lkU64Array_split chkD chkXs k.toNat (by omega)
                        have hmKEl : (cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
                            lkIndObjVecMem chkV chkD chkSz chkC ⋆
                            cell64 (chkD + k * 8#64) (chkXs[k.toNat]'(by omega)) ⋆
                            (lkU64Array chkD (chkXs.take k.toNat) ⋆
                             lkU64Array (chkD + BitVec.ofNat 64 ((k.toNat + 1) * 8))
                               (chkXs.drop (k.toNat + 1)) ⋆
                             lkIndObjVecMem rargsV raD raSz raC ⋆
                             lkU64Array raD raXs ⋆ Rk)) m8 := by
                          rw [hm8K]; rw [hspK] at hmK; framecalc using hmK
                        unfold lkIndObjVecMem at hmKEl; clear hmK
                        let arg := chkXs[k.toNat]'(by omega)
                        sym => fsteps_nogrp; ftactic =>
                          refine wp_join_state (ts := [i32, i64]) (α := BitVec 32 × BitVec 64)
                            (fun s => (s.1, s.2, ()))
                            (fun s m9 =>
                              if s.1 = 0#32 then
                                lkElimExit2 rt (st + 48#64) savedHd savedNum
                                  rargsV chkV curT 1#32 Q m9
                              else lkElimOuterScan S_eqv rt pool raXs KeepS
                                (chkXs.drop (k.toNat + 1)) m9 fun rc m10 =>
                                  lkElimExit2 rt (st + 48#64) savedHd savedNum
                                    rargsV chkV curT rc Q m10)
                            (fun _Jf ⟨found, _j⟩ m9 hFound => ?_) (fun Jf hJf => ?_)
                          · dsimp only [Blocks.get] at hFound ⊢
                            by_cases hf0 : found = 0#32
                            · rw [ite_eq_left hf0] at hFound; subst hf0; clear ihO
                              sym => fsteps_nogrp; ftactic =>
                                exact scoped_objvec_dtor_wp hDec hFree hFound fun _ h1 =>
                                  scoped_objvec_dtor_wp hDec hFree h1 fun _ hEx => hExit0 hEx
                            · rw [ite_eq_right hf0] at hFound
                              have hgoO := ihO (k + 1#64) m9 (by rw [hk1]; omega)
                                (by rw [hk1]; omega) (by rw [sep_emp, hk1]; exact hFound)
                              clear ihO; sym => fsteps
                          · refine wp_while_record (ts := [i64])
                              (α := BitVec 64) (fun j => (j, ()))
                              (fun j => raSz.toNat - j.toNat) (fun j => j.toNat ≤ raSz.toNat)
                              (fun j m9 => lkElimInnerScan S_eqv rt pool arg KeepS
                                (raXs.drop j.toNat) m9
                                (fun found m10 =>
                                  if found = 0#32 then
                                    lkElimExit2 rt (st + 48#64) savedHd savedNum
                                      rargsV chkV curT 1#32 Q m10
                                  else lkElimOuterScan S_eqv rt pool raXs KeepS
                                    (chkXs.drop (k.toNat + 1)) m10 fun rc m11 =>
                                      lkElimExit2 rt (st + 48#64) savedHd savedNum
                                        rargsV chkV curT rc Q m11)
                                (fun mO =>
                                  lkElimExit2 rt (st + 48#64) savedHd savedNum
                                    rargsV chkV curT 2#32 Q mO))
                              emp (fun _L3 hL3 => hL3 0#64 m8 (Nat.zero_le _)
                                (by simpa [sep_emp] using hIn0))
                              fun _L3 j m9 hjle hInvI ihI => ?_
                            rw [sep_emp] at hInvI; dsimp only [Blocks.get] at hjle hInvI ⊢
                            by_cases hjlt : j.toNat < raSz.toNat
                            · have hultJ : j.ult raSz = true := by simp [BitVec.ult, hjlt]
                              have hj1 := bv64_add1_lt2 hjlt
                              have hdpJ : raXs.drop j.toNat =
                                  (raXs[j.toNat]'(by omega)) :: raXs.drop (j.toNat + 1) :=
                                List.drop_eq_getElem_cons (by omega)
                              rw [hdpJ] at hInvI; unfold lkElimInnerScan at hInvI
                              rcases hInvI with ⟨⟨Rj, hmJ⟩, hEqvS⟩
                              have hm8J := bv64_mul8_ofNat j (by omega)
                              have hspJ := lkU64Array_split raD raXs j.toNat (by omega)
                              have hmJEl : (cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
                                  lkIndObjVecMem rargsV raD raSz raC ⋆
                                  cell64 (raD + j * 8#64) (raXs[j.toNat]'(by omega)) ⋆
                                  (lkU64Array raD (raXs.take j.toNat) ⋆
                                   lkU64Array (raD + BitVec.ofNat 64 ((j.toNat + 1) * 8))
                                     (raXs.drop (j.toNat + 1)) ⋆
                                   lkIndObjVecMem chkV chkD chkSz chkC ⋆
                                   lkU64Array chkD chkXs ⋆ Rj)) m9 := by
                                rw [hm8J]; rw [hspJ] at hmJ; framecalc using hmJ
                              unfold lkIndObjVecMem at hmJEl; clear hmJ
                              sym => fsteps; ftactic =>
                                refine wp_call_m hEqv hEqvM hEqvS ?_
                                rintro ⟨eq, ⟨⟩⟩ m10 hEq; dsimp only at hEq
                                by_cases he2 : eq = 2#32
                                · rw [ite_eq_left he2] at hEq; subst he2; clear ihO ihI hJf
                                  sym => fsteps_nogrp; ftactic =>
                                    exact scoped_objvec_dtor_wp hDec hFree hEq fun _ h1 =>
                                      scoped_objvec_dtor_wp hDec hFree h1 fun _ hEx => hExit0 hEx
                                rw [ite_eq_right he2] at hEq
                                by_cases he1 : eq = 1#32
                                · rw [ite_eq_left he1] at hEq; subst he1
                                  have hJf' : Jf (1#32, j, ()) m10 := hJf (1#32, j) m10 hEq
                                  clear ihO ihI hJf; sym => fsteps
                                rw [ite_eq_right he1] at hEq
                                have hgoI := ihI (j + 1#64) m10 (by rw [hj1]; omega)
                                  (by rw [hj1]; omega) (by rw [sep_emp, hj1]; exact hEq)
                                clear ihI; sym => fsteps
                            · have hultJ : j.ult raSz = false := by simp [BitVec.ult, hjlt]
                              have hdnilJ : raXs.drop j.toNat = [] :=
                                List.drop_eq_nil_of_le (by omega)
                              rw [hdnilJ] at hInvI; unfold lkElimInnerScan at hInvI
                              rcases hInvI with ⟨⟨Rj, hmJ⟩, hNotFound⟩
                              unfold lkIndObjVecMem at hmJ
                              have hJf' : Jf (0#32, j, ()) m9 := hJf (0#32, j) m9 hNotFound
                              clear ihI hJf; sym => fsteps
                      · have hultK : k.ult chkSz = false := by simp [BitVec.ult, hklt]
                        have hdnilK : chkXs.drop k.toNat = [] := List.drop_eq_nil_of_le (by omega)
                        rw [hdnilK] at hInvO; unfold lkElimOuterScan at hInvO
                        rcases hInvO with ⟨⟨Rk, hmK⟩, hOk⟩
                        unfold lkIndObjVecMem at hmK; clear ihO
                        sym => fsteps_nogrp; ftactic =>
                          exact scoped_objvec_dtor_wp hDec hFree hOk fun _ h1 =>
                            scoped_objvec_dtor_wp hDec hFree h1 fun _ hEx => hExit0 hEx
            · rw [ite_eq_right hne7] at h5
              have ht7 : tag = 7#32 := Decidable.of_not_not hne7; subst ht7
              rcases h5 with ⟨f, rfl, hMkLocS⟩
              sym => fsteps_nogrp; ftactic =>
                refine wp_call_m hMkLoc hMkLocM hMkLocS ?_
                rintro ⟨fv, ⟨⟩⟩ m6 h6; dsimp only at h6
                by_cases hfv0 : fv = 0#64
                · rw [ite_eq_left hfv0] at h6; subst hfv0; clear ih
                  sym => fsteps_nogrp; ftactic =>
                    exact scoped_objvec_dtor_wp hDec hFree h6 fun _ hEx => hExit0 hEx
                rw [ite_eq_right hfv0] at h6
                rcases h6 with ⟨np, R2', hm2', hBrField⟩
                let afterF := lkElimAfterField S_inst1 st rt savedHd savedNum chkV curT fv Q
                  (fun nxt m10 => lkElimPeelLoop S_mkLoc S_ensTy S_pushB S_inst1
                    st rt savedHd savedNum chkV f nxt (i + 1#64) m10 Q Qdone)
                sym => fsteps_nogrp; ftactic =>
                  refine wp_join_state0 (α := Unit) (fun _ m7 => afterF m7)
                    (fun _Jaf _ m7 ⟨⟨R3, hm3'⟩, hGetB⟩ => ?_) (fun Jaf hJaf => ?_)
                  · sym => fsteps_nogrp; ftactic =>
                      refine wp_call_m hGet lkCtorGetSpec_mono hGetB ?_
                      rintro ⟨body, ⟨⟩⟩ m8 ⟨⟨R4, hm4'⟩, hInstS⟩; clear hm3'
                      sym => fsteps_nogrp; ftactic =>
                        refine wp_call_m hInst hInstM hInstS ?_
                        rintro ⟨nxt, ⟨⟩⟩ m9 h9; dsimp only at h9
                        by_cases hn0 : nxt = 0#64
                        · rw [ite_eq_left hn0] at h9; subst hn0; clear ih
                          sym => fsteps_nogrp; ftactic =>
                            refine wp_call_m hDec lkDecCoreSpec_mono h9 fun _ _ hEx => ?_
                            exact scoped_objvec_dtor_wp hDec hFree hEx fun _ hEx0 => hExit0 hEx0
                        rw [ite_eq_right hn0] at h9
                        sym => fsteps_nogrp; ftactic =>
                          refine wp_call_m hDec lkDecCoreSpec_mono h9 fun _ _ h10 => ?_
                          sym => fsteps_nogrp; ftactic =>
                            refine wp_call_m hDec lkDecCoreSpec_mono h10 fun _ m11 hNext => ?_
                            exact ih (nxt, i + 1#64, f) m11 (by dsimp only; omega) trivial
                              (by rw [sep_emp]; exact hNext)
                  · by_cases hge : i.ult np = false
                    · rw [ite_eq_left hge] at hBrField
                      have hultF : i.ult np = false := hge
                      sym => fsteps_nogrp; ftactic =>
                        refine wp_call_m hGet lkCtorGetSpec_mono hBrField ?_
                        rintro ⟨dom, ⟨⟩⟩ _ hDom; dsimp only at hDom
                        refine wp_call_m hEnsTy hEnsM hDom ?_
                        rintro ⟨s, ⟨⟩⟩ m7 hs; dsimp only at hs
                        by_cases hs0 : s = 0#64
                        · rw [ite_eq_left hs0] at hs; subst hs0; clear ih hJaf
                          sym => fsteps_nogrp; ftactic =>
                            refine wp_call_m hDec lkDecCoreSpec_mono hs fun _ _ hEx => ?_
                            exact scoped_objvec_dtor_wp hDec hFree hEx fun _ hEx0 => hExit0 hEx0
                        rw [ite_eq_right hs0] at hs; rcases hs with ⟨⟨R3, hm3'⟩, hGetS⟩
                        clear hm2'
                        sym => fsteps_nogrp; ftactic =>
                          refine wp_call_m hGet lkCtorGetSpec_mono hGetS ?_
                          rintro ⟨sl, ⟨⟩⟩ m8 ⟨⟨R4, hm4'⟩, hNormS⟩; clear hm3'
                          sym => fsteps_nogrp; ftactic =>
                            refine wp_call_m hNormZ lkLevelNormalizesToZeroSpec_mono2 hNormS ?_
                            rintro ⟨nz, ⟨⟩⟩ m9 ⟨⟨R5, hm5'⟩, hDecS⟩; clear hm4'
                            sym => fsteps_nogrp; ftactic =>
                              refine wp_call_m hDec lkDecCoreSpec_mono hDecS fun _ m10 h10 => ?_
                              by_cases hnz2 : nz = 2#32
                              · rw [ite_eq_left hnz2] at h10; subst hnz2; clear ih hJaf
                                sym => fsteps_nogrp; ftactic =>
                                  refine wp_call_m hDec lkDecCoreSpec_mono h10 fun _ _ hEx => ?_
                                  exact scoped_objvec_dtor_wp hDec hFree hEx
                                    fun _ hEx0 => hExit0 hEx0
                              rw [ite_eq_right hnz2] at h10
                              sym => fsteps_nogrp; ftactic =>
                                refine wp_join_state0 (α := Unit) (fun _ m' => afterF m')
                                  (fun _Jnz _ m' hf => hJaf () m' hf) (fun Jnz hJnz => ?_)
                                by_cases hnz0 : nz = 0#32
                                · rw [ite_eq_left hnz0] at h10; subst hnz0
                                  rcases h10 with ⟨⟨R6, hm6'⟩, hPushS⟩; clear hm5'
                                  sym => fsteps_nogrp; ftactic =>
                                    refine wp_call_m hPushB hPushM hPushS ?_
                                    rintro ⟨ok, ⟨⟩⟩ m11 h11; dsimp only at h11
                                    by_cases hok0 : ok = 0#32
                                    · rw [ite_eq_left hok0] at h11; subst hok0; clear ih hJaf hJnz
                                      sym => fsteps_nogrp; ftactic =>
                                        refine wp_call_m hDec lkDecCoreSpec_mono h11
                                          fun _ _ hEx => ?_
                                        exact scoped_objvec_dtor_wp hDec hFree hEx
                                          fun _ hEx0 => hExit0 hEx0
                                    rw [ite_eq_right hok0] at h11
                                    have hJ' : Jnz () m11 := hJnz () m11 h11
                                    clear hJnz hJaf; sym => fsteps
                                · rw [ite_eq_right hnz0] at h10
                                  have hJ' : Jnz () m10 := hJnz () m10 h10
                                  clear hJnz hJaf; sym => fsteps
                    · rw [ite_eq_right hge] at hBrField
                      have hultT : i.ult np = true := by revert hge; cases i.ult np <;> decide
                      have hJ' : Jaf () m6 := hJaf () m6 hBrField
                      clear hJaf; sym => fsteps

theorem lkScopedObjVecDtor_mono {rt v : BitVec 64} {m : Mem 64} {Q1 Q2 : Mem 64 → Prop}
    (h : lkScopedObjVecDtor rt v Q1 m) (himp : ∀ m', Q1 m' → Q2 m') :
    lkScopedObjVecDtor rt v Q2 m := by
  have hDec : ∀ K xs m' (Qa Qb : Mem 64 → Prop), lkIndDecListKeep rt K xs m' Qa →
      (∀ m'', Qa m'' → Qb m'') → lkIndDecListKeep rt K xs m' Qb := by
    intro K xs; induction xs with
    | nil => intro m' _ _ ⟨hk, hq⟩ hi; exact ⟨hk, hi _ hq⟩
    | cons _ _ ih =>
      intro m' _ _ ⟨hk, hs⟩ hi
      exact ⟨hk, lkCps_mono lkDecCoreSpec_mono hs fun _ m1 h1 => ih m1 _ _ h1 hi⟩
  dsimp only [lkScopedObjVecDtor] at h ⊢
  by_cases hv : v = 0#64; · rw [ite_eq_left hv] at h ⊢; exact himp _ h
  rw [ite_eq_right hv] at h ⊢; rcases h with ⟨d, s, c, hb⟩; refine ⟨d, s, c, ?_⟩
  by_cases hd : d = 0#64
  · rw [ite_eq_left hd] at hb ⊢
    exact ⟨hb.1, lkCps_mono c0MheapFreeSpec_mono hb.2 fun () m1 => himp m1⟩
  · rw [ite_eq_right hd] at hb ⊢; rcases hb with ⟨xs, h1, h2, hch⟩
    exact ⟨xs, h1, h2, hDec _ _ _ _ _ hch fun m1 hf =>
      lkCps_mono c0MheapFreeSpec_mono hf fun () _ hf2 =>
        lkCps_mono c0MheapFreeSpec_mono hf2 fun () m2 => himp m2⟩

/-! ## 5. `lk_ind_check_no_nested_aux` + Pure DAG-Memoization Soundness -/

/-- Contiguous array of 16-byte `(cur, off)` worklist frames for `lean::find_tpl`. -/
@[expose] def lkPair64Arr (base : BitVec 64) : List (BitVec 64 × BitVec 64) → Mem 64 → Prop
  | [] => emp
  | (a, b) :: rest => cell64 base a ⋆ cell64 (base + 8#64) b ⋆ lkPair64Arr (base + 16#64) rest

/-- Reserved nested-inductive prefix name `_nested`. -/
@[expose] def lkNestedPrefixName : LkName := .str .anonymous lkNestedBytes

/-- Pure structural check matching `lk_ind_check_no_nested_aux` (`inductive.cpp:1210-1221`). -/
@[expose] def lkExprHasNestedAux : LkExpr → Bool
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .lit _ => false
  | .const n _ => lkNestedPrefixName.isPrefixOf n
  | .app f a => lkExprHasNestedAux f || lkExprHasNestedAux a
  | .lam _ ty body _ | .forallE _ ty body _ => lkExprHasNestedAux ty || lkExprHasNestedAux body
  | .letE _ ty val body _ =>
    lkExprHasNestedAux ty || lkExprHasNestedAux val || lkExprHasNestedAux body
  | .mdata _ e => lkExprHasNestedAux e
  | .proj s _ e => lkNestedPrefixName.isPrefixOf s || lkExprHasNestedAux e

/-- Strict node count of an `LkExpr` (decreases on every direct child). -/
@[expose] def lkExprNodeSize : LkExpr → Nat
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const _ _ | .lit _ => 1
  | .app f a => 1 + lkExprNodeSize f + lkExprNodeSize a
  | .lam _ ty body _ | .forallE _ ty body _ => 1 + lkExprNodeSize ty + lkExprNodeSize body
  | .letE _ ty val body _ =>
    1 + lkExprNodeSize ty + lkExprNodeSize val + lkExprNodeSize body
  | .mdata _ e | .proj _ _ e => 1 + lkExprNodeSize e

/-- Local predicate match of `check_no_nested_aux` on a single `LkExpr` node. -/
@[expose] def lkExprNestedHitHere : LkExpr → Bool
  | .const n _ | .proj n _ _ => lkNestedPrefixName.isPrefixOf n
  | _ => false

/-- Direct children pushed by `lean::find_tpl` onto the DFS stack (with offset deltas). -/
@[expose] def lkExprFindChildFrames (off : Nat) : LkExpr → List (LkExpr × Nat)
  | .mdata _ e | .proj _ _ e => [(e, off)]
  | .app f a => [(f, off), (a, off)]
  | .lam _ ty body _ | .forallE _ ty body _ => [(ty, off), (body, off + 1)]
  | .letE _ ty val body _ => [(ty, off), (val, off), (body, off + 1)]
  | _ => []

/-- Pure memoized worklist DFS model of `lk_ind_check_no_nested_aux`'s inlined `find_tpl`. -/
@[expose] def lkFindNestedPure (seen : List (LkExpr × Nat)) :
    Nat → List (LkExpr × Nat) → Option Bool
  | _, [] => some false
  | 0, _ :: _ => none
  | fuel + 1, (cur, off) :: rest =>
    if (cur, off) ∈ seen then lkFindNestedPure seen fuel rest
    else if lkExprNestedHitHere cur then some true
    else lkFindNestedPure ((cur, off) :: seen) fuel (lkExprFindChildFrames off cur ++ rest)

/-- CPS contract for the inlined `check_no_nested_aux` node predicate (`Const`/`Proj`). -/
@[expose] def lkNestedPredCps (pool pfx cur : BitVec 64) (Qhit : Bool → Mem 64 → Prop)
    (m : Mem 64) : Prop :=
  lkCps lkObjTagSpec (cur, ()) (fun (t, ()) m1 =>
    if t = 4#32 ∨ t = 11#32 then
      lkCps lkCtorGetSpec (cur, 0#32, ()) (fun (nm, ()) =>
        lkCps lkNameIsPrefixOfSpec (pool, pfx, nm, ()) (fun (r, ()) m2 =>
          Qhit (decide (r ≠ 0#32)) m2)) m1
    else Qhit false m1) m

/-- Post-`find_tpl` teardown (`free(stk)`, `lk_pset_destroy(ps)`, `free(ps)`, `lk_dec(pfx)`). -/
@[expose] def lkNestedLoopExit (S_psetDest : Spec [i64, i64] [])
    (rt pfx ps stk found : BitVec 64) (oom : BitVec 32) (Q : Post [i32]) (m : Mem 64) : Prop :=
  lkCps c0MheapFreeSpec (rt, stk, ()) (fun () =>
  lkCps S_psetDest (rt, ps, ()) (fun () =>
  lkCps c0MheapFreeSpec (rt, ps, ()) (fun () =>
    let fnd := if oom ≠ 0#32 then 2#64 else found
    let rc := if fnd = 2#64 then 1#32 else if fnd ≠ 0#64 then 6#32 else 0#32
    lkCps lkDecCoreSpec (rt, pfx, ()) (fun _ m1 => Q (rc, ()) m1)))) m

/-- Push 1/2/3 child `(expr, off)` frames for `tag` in `lean::find_tpl`, then continue via `K`. -/
@[expose] def lkNestedPushChildren (cur off : BitVec 64) (tag : BitVec 32)
    (cap' stk' top1 : BitVec 64) (slots' : List (BitVec 64 × BitVec 64))
    (K : BitVec 64 → List (BitVec 64 × BitVec 64) → Mem 64 → Prop) (m4 : Mem 64) : Prop :=
  top1.toNat + 3 ≤ cap'.toNat ∧ cap'.toNat ≤ 0x01000000 ∧ slots'.length = cap'.toNat ∧
  (∃ R4, (lkPair64Arr stk' slots' ⋆ R4) m4) ∧
  if tag = 10#32 then
    lkCps lkCtorGetSpec (cur, 1#32, ()) (fun (c1, ()) m5 =>
      ∃ R5, (lkPair64Arr stk' slots' ⋆ R5) m5 ∧
      let s1 := slots'.set top1.toNat (c1, off)
      ∀ m6, (lkPair64Arr stk' s1 ⋆ R5) m6 → K (top1 + 1#64) s1 m6) m4
  else if tag = 11#32 then
    lkCps lkCtorGetSpec (cur, 2#32, ()) (fun (c2, ()) m5 =>
      ∃ R5, (lkPair64Arr stk' slots' ⋆ R5) m5 ∧
      let s1 := slots'.set top1.toNat (c2, off)
      ∀ m6, (lkPair64Arr stk' s1 ⋆ R5) m6 → K (top1 + 1#64) s1 m6) m4
  else if tag = 5#32 then
    lkCps lkCtorGetSpec (cur, 1#32, ()) (fun (c1, ()) m5 =>
      ∃ R5, (lkPair64Arr stk' slots' ⋆ R5) m5 ∧
      let s1 := slots'.set top1.toNat (c1, off)
      ∀ m6, (lkPair64Arr stk' s1 ⋆ R5) m6 →
        lkCps lkCtorGetSpec (cur, 0#32, ()) (fun (c0, ()) m7 =>
          ∃ R7, (lkPair64Arr stk' s1 ⋆ R7) m7 ∧
          let s2 := s1.set (top1.toNat + 1) (c0, off)
          ∀ m8, (lkPair64Arr stk' s2 ⋆ R7) m8 → K (top1 + 2#64) s2 m8) m6) m4
  else if tag = 6#32 ∨ tag = 7#32 then
    lkCps lkCtorGetSpec (cur, 2#32, ()) (fun (c2, ()) m5 =>
      ∃ R5, (lkPair64Arr stk' slots' ⋆ R5) m5 ∧
      let s1 := slots'.set top1.toNat (c2, off + 1#64)
      ∀ m6, (lkPair64Arr stk' s1 ⋆ R5) m6 →
        lkCps lkCtorGetSpec (cur, 1#32, ()) (fun (c1, ()) m7 =>
          ∃ R7, (lkPair64Arr stk' s1 ⋆ R7) m7 ∧
          let s2 := s1.set (top1.toNat + 1) (c1, off)
          ∀ m8, (lkPair64Arr stk' s2 ⋆ R7) m8 → K (top1 + 2#64) s2 m8) m6) m4
  else if tag = 8#32 then
    lkCps lkCtorGetSpec (cur, 3#32, ()) (fun (c3, ()) m5 =>
      ∃ R5, (lkPair64Arr stk' slots' ⋆ R5) m5 ∧
      let s1 := slots'.set top1.toNat (c3, off + 1#64)
      ∀ m6, (lkPair64Arr stk' s1 ⋆ R5) m6 →
        lkCps lkCtorGetSpec (cur, 2#32, ()) (fun (c2, ()) m7 =>
          ∃ R7, (lkPair64Arr stk' s1 ⋆ R7) m7 ∧
          let s2 := s1.set (top1.toNat + 1) (c2, off)
          ∀ m8, (lkPair64Arr stk' s2 ⋆ R7) m8 →
            lkCps lkCtorGetSpec (cur, 1#32, ()) (fun (c1, ()) m9 =>
              ∃ R9, (lkPair64Arr stk' s2 ⋆ R9) m9 ∧
              let s3 := s2.set (top1.toNat + 2) (c1, off)
              ∀ m10, (lkPair64Arr stk' s3 ⋆ R9) m10 → K (top1 + 3#64) s3 m10) m8) m6) m4
  else K top1 slots' m4

/-- Post-cache step of `lean::find_tpl`: `pred`, leaf/lit skip, optional grow, and child push. -/
@[expose] def lkNestedAfterCache (S_psetDest : Spec [i64, i64] [])
    (rt pool pfx ps cur off : BitVec 64) (tag : BitVec 32)
    (cap stk top1 : BitVec 64) (slots : List (BitVec 64 × BitVec 64))
    (Q : Post [i32])
    (Knext : BitVec 64 → BitVec 64 → BitVec 64 → List (BitVec 64 × BitVec 64) → Mem 64 → Prop)
    (m2 : Mem 64) : Prop :=
  let exitWith (s fnd : BitVec 64) (oom : BitVec 32) (m' : Mem 64) :=
    lkNestedLoopExit S_psetDest rt pfx ps s fnd oom Q m'
  lkNestedPredCps pool pfx cur (fun hit m3 =>
    if hit then exitWith stk cur 0#32 m3
    else if tag.ule 4#32 = true ∨ tag = 9#32 then Knext cap stk top1 slots m3
    else if cap.ult (top1 + 3#64) = true then
      let ncap := (cap <<< (1 : Nat)) + 3#64
      if ncap.ule cap = true ∨ (0x01000000#64 : BitVec 64).ult ncap = true then
        exitWith stk 0#64 1#32 m3
      else
        lkCps c0MheapReallocSpec (rt, stk, ncap <<< (4 : Nat), ()) (fun (np, ()) m4 =>
          if np = 0#64 then exitWith stk 0#64 1#32 m4
          else ∃ slots', lkNestedPushChildren cur off tag ncap np top1 slots'
            (Knext ncap np) m4) m3
    else lkNestedPushChildren cur off tag cap stk top1 slots (Knext cap stk) m3) m2

/-- Bounded CPS worklist trace of `lk_ind_check_no_nested_aux`'s inlined `lean::find_tpl`. -/
@[expose] def lkNestedFindLoop (S_psetIns : Spec [i64, i64, i64, i64] [i32])
    (S_psetDest : Spec [i64, i64] []) (rt pool pfx ps : BitVec 64) :
    Nat → BitVec 64 → BitVec 64 → BitVec 64 → List (BitVec 64 × BitVec 64) →
    Mem 64 → Post [i32] → Prop
  | fuel, cap, stk, top, slots, m, Q =>
    let exitWith (s fnd : BitVec 64) (oom : BitVec 32) (m' : Mem 64) :=
      lkNestedLoopExit S_psetDest rt pfx ps s fnd oom Q m'
    if top = 0#64 then exitWith stk 0#64 0#32 m
    else
      match fuel with
      | 0 => False
      | fuel' + 1 =>
        let top1 := top - 1#64
        top.toNat ≤ cap.toNat ∧ cap.toNat ≤ 0x01000000 ∧ slots.length = cap.toNat ∧
        (∃ R, (lkPair64Arr stk slots ⋆ R) m) ∧
        let cur := (slots.getD top1.toNat (0#64, 0#64)).1
        let off := (slots.getD top1.toNat (0#64, 0#64)).2
        let Knext c s t sl m' :=
          lkNestedFindLoop S_psetIns S_psetDest rt pool pfx ps fuel' c s t sl m' Q
        lkCps lkObjTagSpec (cur, ()) (fun (tag, ()) m1 =>
          if tag = 4#32 ∨ tag = 0#32 ∨ tag = 3#32 then
            lkNestedPredCps pool pfx cur (fun hit m2 =>
              if hit then exitWith stk cur 0#32 m2
              else Knext cap stk top1 slots m2) m1
          else
            let afterC := lkNestedAfterCache S_psetDest rt pool pfx ps cur off tag cap stk
              top1 slots Q Knext
            lkCps lkIsLikelyUnsharedSpec (cur, ()) (fun (unsh, ()) m2 =>
              if unsh = 0#32 then
                lkCps S_psetIns (rt, ps, cur, off, ()) (fun (ins, ()) m3 =>
                  if ins = 2#32 then exitWith stk 0#64 1#32 m3
                  else if ins = 0#32 then Knext cap stk top1 slots m3
                  else afterC m3) m2
              else afterC m2) m1) m

/-- Full CPS contract for `lk_ind_check_no_nested_aux` (`inductive.cpp:1210-1221`). -/
@[expose] def lkIndCheckNoNestedAuxSpec
    (S_mkNested : Spec [i64] [i64]) (S_psetInit : Spec [i64] [])
    (S_psetIns : Spec [i64, i64, i64, i64] [i32]) (S_psetDest : Spec [i64, i64] []) :
    Spec [i64, i64, i64] [i32] :=
  fun (rt, pool, e, ()) m Q _ =>
    lkCps S_mkNested (rt, ()) (fun (pfx, ()) m1 =>
      if pfx = 0#64 then Q (1#32, ()) m1
      else
        lkCps c0MheapMallocSpec (rt, 24#64, ()) (fun (ps, ()) m2 =>
          if ps = 0#64 then
            lkCps lkDecCoreSpec (rt, pfx, ()) (fun _ m3 => Q (1#32, ()) m3) m2
          else
            lkCps S_psetInit (ps, ()) (fun () =>
            lkCps c0MheapMallocSpec (rt, 512#64, ()) (fun (stk, ()) m3 =>
              if stk = 0#64 then
                lkCps S_psetDest (rt, ps, ()) (fun () =>
                lkCps c0MheapFreeSpec (rt, ps, ()) (fun () =>
                lkCps lkDecCoreSpec (rt, pfx, ()) (fun _ m4 => Q (1#32, ()) m4))) m3
              else
                ∃ (slots0 : List (BitVec 64 × BitVec 64)) (R0 : Mem 64 → Prop),
                  slots0.length = 32 ∧ (lkPair64Arr stk slots0 ⋆ R0) m3 ∧
                  ∀ m4, (lkPair64Arr stk (slots0.set 0 (e, 0#64)) ⋆ R0) m4 →
                    ∃ fuel : Nat, lkNestedFindLoop S_psetIns S_psetDest rt pool pfx ps fuel
                      32#64 stk 1#64 (slots0.set 0 (e, 0#64)) m4 Q)) m2) m1) m

end

private theorem bv64_pair_fst (k : BitVec 64) (hk : k.toNat * 16 + 8 < 2 ^ 64) :
    (k <<< (1 : BitVec 64)) * 8#64 = BitVec.ofNat 64 (k.toNat * 16) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 from rfl,
    show (8#64 : BitVec 64).toNat = 8 from rfl]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private theorem bv64_pair_snd (k : BitVec 64) (hk : k.toNat * 16 + 8 < 2 ^ 64) :
    ((k <<< (1 : BitVec 64)) + 1#64) * 8#64 = BitVec.ofNat 64 (k.toNat * 16) + 8#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 from rfl,
    show (1#64 : BitVec 64).toNat = 1 from rfl, show (8#64 : BitVec 64).toNat = 8 from rfl]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private theorem lkPair64Arr_append (base : BitVec 64) (xs ys : List (BitVec 64 × BitVec 64)) :
    lkPair64Arr base (xs ++ ys) =
      (lkPair64Arr base xs ⋆ lkPair64Arr (base + BitVec.ofNat 64 (xs.length * 16)) ys) := by
  induction xs generalizing base with
  | nil => simp [lkPair64Arr, emp_sep]
  | cons p xs' ih =>
    rcases p with ⟨a, b⟩
    simp only [List.cons_append, lkPair64Arr, List.length_cons]
    rw [ih (base + 16#64), BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
      ← BitVec.ofNat_add, show 16 + xs'.length * 16 = (xs'.length + 1) * 16 by omega]
    ac_rfl

private theorem lkPair64Arr_split (base : BitVec 64) (xs : List (BitVec 64 × BitVec 64))
    (i : Nat) (hi : i < xs.length) :
    lkPair64Arr base xs =
      (cell64 (base + BitVec.ofNat 64 (i * 16)) (xs[i]'hi).1 ⋆
       cell64 (base + BitVec.ofNat 64 (i * 16) + 8#64) (xs[i]'hi).2 ⋆
       lkPair64Arr base (xs.take i) ⋆
       lkPair64Arr (base + BitVec.ofNat 64 ((i + 1) * 16)) (xs.drop (i + 1))) := by
  have heq : xs = xs.take i ++ ((xs[i]'hi) :: xs.drop (i + 1)) := by
    have h1 := (List.take_append_drop i xs).symm
    rw [List.drop_eq_getElem_cons hi] at h1; exact h1
  conv => lhs; rw [heq]
  rw [lkPair64Arr_append, List.length_take_of_le (by omega)]
  simp only [lkPair64Arr]
  rw [show base + BitVec.ofNat 64 (i * 16) + 16#64 = base + BitVec.ofNat 64 ((i + 1) * 16) by
    rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
      ← BitVec.ofNat_add, show i * 16 + 16 = (i + 1) * 16 by omega]]
  ac_rfl

private theorem lkPair64Arr_set (base : BitVec 64) (xs : List (BitVec 64 × BitVec 64))
    (i : Nat) (hi : i < xs.length) (v : BitVec 64 × BitVec 64) :
    lkPair64Arr base (xs.set i v) =
      (cell64 (base + BitVec.ofNat 64 (i * 16)) v.1 ⋆
       cell64 (base + BitVec.ofNat 64 (i * 16) + 8#64) v.2 ⋆
       lkPair64Arr base (xs.take i) ⋆
       lkPair64Arr (base + BitVec.ofNat 64 ((i + 1) * 16)) (xs.drop (i + 1))) := by
  have hlen : (xs.set i v).length = xs.length := List.length_set
  rw [lkPair64Arr_split base (xs.set i v) i (by omega), List.getElem_set_self]
  have ht : (xs.set i v).take i = xs.take i := by
    apply List.ext_getElem (by simp); intro j hj1 _
    simp only [List.getElem_take, List.getElem_set_ne (by simp at hj1; omega : i ≠ j)]
  have hd : (xs.set i v).drop (i + 1) = xs.drop (i + 1) := by
    apply List.ext_getElem (by simp); intro j _ _
    simp only [List.getElem_drop, List.getElem_set_ne (by omega : i ≠ i + 1 + j)]
  rw [ht, hd]

private theorem lkNameIsPrefixOfSpec_mono2 : SpecMono lkNameIsPrefixOfSpec :=
  fun _ _ _ _ _ _ ⟨NatAt, np, nn, hc, hd, hp, hn, hq⟩ himp =>
    ⟨NatAt, np, nn, hc, hd, hp, hn, himp _ _ hq⟩

private theorem lkIsLikelyUnsharedSpec_mono2 : SpecMono lkIsLikelyUnsharedSpec := by
  rintro ⟨o, ⟨⟩⟩ m Q1 Q2 _ _ h himp; dsimp only [lkIsLikelyUnsharedSpec] at h ⊢
  by_cases hs : isTaggedScalar o = true
  · rw [ite_eq_left hs] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right hs] at h ⊢; rcases h with ⟨hdr, R, hm, hq⟩; exact ⟨hdr, R, hm, himp _ _ hq⟩

private theorem nested_pred_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hPfx : Γ.Has "lk_name_is_prefix_of" lkNameIsPrefixOfSpec)
    {pool pfx cur : BitVec 64} {m : Mem 64} {J : Cont [Ty.bool]} {Qhit : Bool → Mem 64 → Prop}
    (hPred : lkNestedPredCps pool pfx cur Qhit m)
    (hJ : ∀ b m', Qhit b m' → J (b, ()) m') :
    wp Γ Q X
      (Expr.call "lk_obj_tag" (as := [i64]) (bs := [i32]) (Arg.var (t := i64) cur, ()) fun p =>
        Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i32 Ty.bool (by decide))
          (Arg.var p.fst, Arg.imm 4, ())) fun p1 =>
        Expr.jnz (Arg.var p1.fst)
          (Expr.call "lk_ctor_get" (as := [i64, i32]) (bs := [i64])
            (Arg.var (t := i64) cur, Arg.imm 0, ()) fun p2 =>
            Expr.call "lk_name_is_prefix_of" (as := [i64, i64, i64]) (bs := [i32])
              (Arg.var (t := i64) pool, Arg.var (t := i64) pfx, Arg.var p2.fst, ()) fun p3 =>
              Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i32 Ty.bool (by decide))
                (Arg.var p3.fst, Arg.imm 0, ())) fun p4 =>
                Expr.jump J (Arg.var p4.fst, ()))
          (Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i32 Ty.bool (by decide))
            (Arg.var p.fst, Arg.imm 11, ())) fun p2 =>
            Expr.jnz (Arg.var p2.fst)
              (Expr.call "lk_ctor_get" (as := [i64, i32]) (bs := [i64])
                (Arg.var (t := i64) cur, Arg.imm 0, ()) fun p3 =>
                Expr.call "lk_name_is_prefix_of" (as := [i64, i64, i64]) (bs := [i32])
                  (Arg.var (t := i64) pool, Arg.var (t := i64) pfx, Arg.var p3.fst, ()) fun p4 =>
                  Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i32 Ty.bool (by decide))
                    (Arg.var p4.fst, Arg.imm 0, ())) fun p5 =>
                    Expr.jump J (Arg.var p5.fst, ()))
              (Expr.jump J (Arg.imm false, ())))) m := by
  refine wp_call_m hTag lkObjTagSpec_mono hPred ?_; rintro ⟨t, ⟨⟩⟩ m1 h1; dsimp only at h1
  by_cases ht4 : t = 4#32
  · rw [ite_eq_left (Or.inl ht4)] at h1; subst ht4
    sym => fsteps_nogrp; ftactic =>
      refine wp_call_m hGet lkCtorGetSpec_mono h1 ?_; rintro ⟨nm, ⟨⟩⟩ _ h2; dsimp only at h2
      refine wp_call_m hPfx lkNameIsPrefixOfSpec_mono2 h2 ?_; rintro ⟨r, ⟨⟩⟩ m2 h3; dsimp only at h3
      have hJ' : J (decide (r ≠ 0#32), ()) m2 := hJ _ _ h3; clear hJ; sym => fsteps
  · by_cases ht11 : t = 11#32
    · rw [ite_eq_left (Or.inr ht11)] at h1; subst ht11
      sym => fsteps_nogrp; ftactic =>
        refine wp_call_m hGet lkCtorGetSpec_mono h1 ?_; rintro ⟨nm, ⟨⟩⟩ _ h2; dsimp only at h2
        refine wp_call_m hPfx lkNameIsPrefixOfSpec_mono2 h2 ?_
        rintro ⟨r, ⟨⟩⟩ m2 h3; dsimp only at h3
        have hJ' : J (decide (r ≠ 0#32), ()) m2 := hJ _ _ h3; clear hJ; sym => fsteps
    · rw [ite_eq_right (not_or.mpr ⟨ht4, ht11⟩)] at h1
      have hJ' : J (false, ()) m1 := hJ false m1 h1; clear hJ; sym => fsteps

private theorem push_pair_step {stk k : BitVec 64} {slots : List (BitVec 64 × BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hk : k.toNat < slots.length) (hfit : k.toNat * 16 + 8 < 2 ^ 64)
    (hm : (lkPair64Arr stk slots ⋆ R) m) :
    (cell64 (stk + (k <<< (1 : BitVec 64)) * 8#64) (slots[k.toNat]'hk).1 ⋆
     cell64 (stk + ((k <<< (1 : BitVec 64)) + 1#64) * 8#64) (slots[k.toNat]'hk).2 ⋆
     (lkPair64Arr stk (slots.take k.toNat) ⋆
      lkPair64Arr (stk + BitVec.ofNat 64 ((k.toNat + 1) * 16)) (slots.drop (k.toNat + 1)) ⋆ R))
      m := by
  rw [bv64_pair_fst k hfit, bv64_pair_snd k hfit, ← BitVec.add_assoc]
  rw [lkPair64Arr_split stk slots k.toNat hk] at hm; framecalc using hm

private theorem fold_pair_step {stk k c o : BitVec 64} {slots : List (BitVec 64 × BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hk : k.toNat < slots.length) (hfit : k.toNat * 16 + 8 < 2 ^ 64)
    (hm : (cell64 (stk + (k <<< (1 : BitVec 64)) * 8#64) c ⋆
      cell64 (stk + ((k <<< (1 : BitVec 64)) + 1#64) * 8#64) o ⋆
      (lkPair64Arr stk (slots.take k.toNat) ⋆
       lkPair64Arr (stk + BitVec.ofNat 64 ((k.toNat + 1) * 16)) (slots.drop (k.toNat + 1)) ⋆ R))
      m) :
    (lkPair64Arr stk (slots.set k.toNat (c, o)) ⋆ R) m := by
  rw [lkPair64Arr_set stk slots k.toNat hk (c, o)]
  rw [bv64_pair_fst k hfit, bv64_pair_snd k hfit, ← BitVec.add_assoc] at hm
  framecalc using hm

private theorem bv64_add_small {k : BitVec 64} {n : Nat} (hk : k.toNat + n < 2 ^ 64) :
    (k + BitVec.ofNat 64 n).toNat = k.toNat + n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

private theorem nested_push_ctor_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    {stk k cur o addr1 : BitVec 64} {idx : BitVec 32} {slots : List (BitVec 64 × BitVec 64)}
    {m : Mem 64} {cont : Tup Val [i64] → Expr Val Cont [i32]}
    (hAddr : addr1 = stk + (k <<< (1 : BitVec 64)) * 8#64)
    (hk : k.toNat < slots.length) (hfit : k.toNat * 16 + 8 < 2 ^ 64)
    (hCall : lkCps lkCtorGetSpec (cur, idx, ()) (fun (c, ()) m1 =>
      ∃ R, (lkPair64Arr stk slots ⋆ R) m1 ∧
      ∀ m2, (lkPair64Arr stk (slots.set k.toNat (c, o)) ⋆ R) m2 →
        wp Γ Q X (cont (k + 1#64, ())) m2) m) :
    wp Γ Q X
      (Expr.call "lk_ctor_get" (as := [i64, i32]) (bs := [i64])
        (Arg.var (t := i64) cur, Arg.imm idx, ()) fun pc =>
       Expr.store (t := i64) (Arg.var pc.fst) (Arg.var (t := i64) addr1)
         (Expr.let_ (Op.mk (OpCode.shl i64) (Arg.var (t := i64) k, Arg.imm 1, ())) fun p4 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p4.fst, Arg.imm 1, ())) fun p5 =>
          Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p5.fst, Arg.imm 8, ())) fun p6 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var (t := i64) stk, Arg.var p6.fst, ())) fun p7 =>
          Expr.store (t := i64) (Arg.var (t := i64) o) (Arg.var p7.fst)
            (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var (t := i64) k, Arg.imm 1, ())) fun p8 =>
              cont p8))) m := by
  subst hAddr
  refine wp_call_m hGet lkCtorGetSpec_mono hCall ?_
  rintro ⟨c, ⟨⟩⟩ m1 ⟨R, hm1, hAfter⟩
  have hmP := push_pair_step (k := k) hk hfit hm1; clear hm1
  sym => fsteps_nogrp; ftactic =>
    rename_i m2 hm2
    exact hAfter m2 (fold_pair_step hk hfit (by framecalc using hm2))

private theorem nested_push_ctor_off1_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    {stk k cur o addr1 : BitVec 64} {idx : BitVec 32} {slots : List (BitVec 64 × BitVec 64)}
    {m : Mem 64} {cont : Tup Val [i64] → Expr Val Cont [i32]}
    (hAddr : addr1 = stk + (k <<< (1 : BitVec 64)) * 8#64)
    (hk : k.toNat < slots.length) (hfit : k.toNat * 16 + 8 < 2 ^ 64)
    (hCall : lkCps lkCtorGetSpec (cur, idx, ()) (fun (c, ()) m1 =>
      ∃ R, (lkPair64Arr stk slots ⋆ R) m1 ∧
      ∀ m2, (lkPair64Arr stk (slots.set k.toNat (c, o + 1#64)) ⋆ R) m2 →
        wp Γ Q X (cont (k + 1#64, ())) m2) m) :
    wp Γ Q X
      (Expr.call "lk_ctor_get" (as := [i64, i32]) (bs := [i64])
        (Arg.var (t := i64) cur, Arg.imm idx, ()) fun pc =>
       Expr.store (t := i64) (Arg.var pc.fst) (Arg.var (t := i64) addr1)
         (Expr.let_ (Op.mk (OpCode.shl i64) (Arg.var (t := i64) k, Arg.imm 1, ())) fun p4 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p4.fst, Arg.imm 1, ())) fun p5 =>
          Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p5.fst, Arg.imm 8, ())) fun p6 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var (t := i64) stk, Arg.var p6.fst, ())) fun p7 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var (t := i64) o, Arg.imm 1, ())) fun po =>
          Expr.store (t := i64) (Arg.var po.fst) (Arg.var p7.fst)
            (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var (t := i64) k, Arg.imm 1, ())) fun p8 =>
              cont p8))) m := by
  subst hAddr
  refine wp_call_m hGet lkCtorGetSpec_mono hCall ?_
  rintro ⟨c, ⟨⟩⟩ m1 ⟨R, hm1, hAfter⟩
  have hmP := push_pair_step (k := k) hk hfit hm1; clear hm1
  sym => fsteps_nogrp; ftactic =>
    rename_i m2 hm2
    exact hAfter m2 (fold_pair_step hk hfit (by framecalc using hm2))

private theorem nested_cache_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {S_psetIns : Spec [i64, i64, i64, i64] [i32]} (hInsM : SpecMono S_psetIns)
    (hUnsh : Γ.Has "lk_is_likely_unshared" lkIsLikelyUnsharedSpec)
    (hPIns : Γ.Has "lk_pset_insert" S_psetIns)
    {rt ps cap stk top1 cur off : BitVec 64} {m : Mem 64}
    {Je : Cont [i64, i64, i64, i64, i32]} {L : Cont [i64, i64, i64]} {Jc : Cont [i32]}
    {Qoom Qskip Qok : Mem 64 → Prop}
    (hStep : lkCps lkIsLikelyUnsharedSpec (cur, ()) (fun (unsh, ()) m2 =>
      if unsh = 0#32 then
        lkCps S_psetIns (rt, ps, cur, off, ()) (fun (ins, ()) m3 =>
          if ins = 2#32 then Qoom m3 else if ins = 0#32 then Qskip m3 else Qok m3) m2
      else Qok m2) m)
    (hOom : ∀ m', Qoom m' → Je (cap, stk, top1, 0#64, 1#32, ()) m')
    (hSkip : ∀ m', Qskip m' → L (cap, stk, top1, ()) m')
    (hOk : ∀ m', Qok m' → Jc (0#32, ()) m') :
    wp Γ Q X
      (Expr.call "lk_is_likely_unshared" (as := [i64]) (bs := [i32]) (Arg.var (t := i64) cur, ())
        fun p =>
        Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i32 Ty.bool (by decide))
          (Arg.var p.fst, Arg.imm 0, ())) fun p1 =>
        Expr.jnz (Arg.var p1.fst)
          (Expr.call "lk_pset_insert" (as := [i64, i64, i64, i64]) (bs := [i32])
            (Arg.var (t := i64) rt, Arg.var (t := i64) ps,
             Arg.var (t := i64) cur, Arg.var (t := i64) off, ()) fun p2 =>
            Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i32 Ty.bool (by decide))
              (Arg.var p2.fst, Arg.imm 2, ())) fun p3 =>
            Expr.jnz (Arg.var p3.fst)
              (Expr.jump Je (Arg.var (t := i64) cap, Arg.var (t := i64) stk,
                Arg.var (t := i64) top1, Arg.imm 0, Arg.imm 1, ()))
              (Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i32 Ty.bool (by decide))
                (Arg.var p2.fst, Arg.imm 0, ())) fun p4 =>
                Expr.jnz (Arg.var p4.fst)
                  (Expr.jump L (Arg.var (t := i64) cap, Arg.var (t := i64) stk,
                    Arg.var (t := i64) top1, ()))
                  (Expr.jump Jc (Arg.imm 0, ()))))
          (Expr.jump Jc (Arg.imm 0, ()))) m := by
  refine wp_call_m hUnsh lkIsLikelyUnsharedSpec_mono2 hStep ?_
  rintro ⟨unsh, ⟨⟩⟩ m7 h7; dsimp only at h7
  by_cases hu0 : unsh = 0#32
  · rw [ite_eq_left hu0] at h7; subst hu0
    sym => fsteps_nogrp; ftactic =>
      refine wp_call_m hPIns hInsM h7 ?_; rintro ⟨ins, ⟨⟩⟩ m8 h8; dsimp only at h8
      by_cases hi2 : ins = 2#32
      · rw [ite_eq_left hi2] at h8; subst hi2
        have hJe' := hOom m8 h8; clear hOom hSkip hOk; sym => fsteps
      rw [ite_eq_right hi2] at h8
      by_cases hi0 : ins = 0#32
      · rw [ite_eq_left hi0] at h8; subst hi0
        have hL' := hSkip m8 h8; clear hOom hSkip hOk; sym => fsteps
      rw [ite_eq_right hi0] at h8
      have hJc' := hOk m8 h8; clear hOom hSkip hOk; sym => fsteps
  · rw [ite_eq_right hu0] at h7
    have hJc' := hOk m7 h7; clear hOom hSkip hOk; sym => fsteps

private theorem nested_grow_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    {rt cap stk top1 : BitVec 64} {m : Mem 64}
    {Je : Cont [i64, i64, i64, i64, i32]} {Jg : Cont [i64, i64, i32]}
    {Qoom : Mem 64 → Prop} {Qgrow : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hStep :
      if cap.ult (top1 + 3#64) = true then
        let ncap := (cap <<< (1 : Nat)) + 3#64
        if ncap.ule cap = true ∨ (0x01000000#64 : BitVec 64).ult ncap = true then Qoom m
        else lkCps c0MheapReallocSpec (rt, stk, ncap <<< (4 : Nat), ()) (fun (np, ()) m4 =>
          if np = 0#64 then Qoom m4 else Qgrow ncap np m4) m
      else Qgrow cap stk m)
    (hOom : ∀ m', Qoom m' → Je (cap, stk, top1, 0#64, 1#32, ()) m')
    (hGrow : ∀ c' s' m', Qgrow c' s' m' → Jg (c', s', 0#32, ()) m') :
    wp Γ Q X
      (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var (t := i64) top1, Arg.imm 3, ())) fun p1 =>
       Expr.let_ (Op.mk (OpCode.cmp CmpOp.ugt i64 Ty.bool (by decide))
         (Arg.var p1.fst, Arg.var (t := i64) cap, ())) fun p2 =>
       Expr.jnz (Arg.var p2.fst)
         (Expr.let_ (Op.mk (OpCode.shl i64) (Arg.var (t := i64) cap, Arg.imm 1, ())) fun p3 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p3.fst, Arg.imm 3, ())) fun p4 =>
          Expr.let_ (Op.mk (OpCode.cmp CmpOp.ule i64 Ty.bool (by decide))
            (Arg.var p4.fst, Arg.var (t := i64) cap, ())) fun p5 =>
          Expr.jnz (Arg.var p5.fst)
            (Expr.jump Je (Arg.var (t := i64) cap, Arg.var (t := i64) stk,
              Arg.var (t := i64) top1, Arg.imm 0, Arg.imm 1, ()))
            (Expr.let_ (Op.mk (OpCode.cmp CmpOp.ugt i64 Ty.bool (by decide))
              (Arg.var p4.fst, Arg.imm 0x01000000#64, ())) fun p6 =>
             Expr.jnz (Arg.var p6.fst)
               (Expr.jump Je (Arg.var (t := i64) cap, Arg.var (t := i64) stk,
                 Arg.var (t := i64) top1, Arg.imm 0, Arg.imm 1, ()))
               (Expr.let_ (Op.mk (OpCode.shl i64) (Arg.var p4.fst, Arg.imm 4, ())) fun p7 =>
                Expr.call "c0_mheap_realloc" (as := [i64, i64, i64]) (bs := [i64])
                  (Arg.var (t := i64) rt, Arg.var (t := i64) stk, Arg.var p7.fst, ()) fun p8 =>
                Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool (by decide))
                  (Arg.var p8.fst, Arg.imm 0, ())) fun p9 =>
                Expr.jnz (Arg.var p9.fst)
                  (Expr.jump Je (Arg.var (t := i64) cap, Arg.var (t := i64) stk,
                    Arg.var (t := i64) top1, Arg.imm 0, Arg.imm 1, ()))
                  (Expr.jump Jg (Arg.var p4.fst, Arg.var p8.fst, Arg.var (t := i32) 0#32, ())))))
         (Expr.jump Jg (Arg.var (t := i64) cap, Arg.var (t := i64) stk,
           Arg.var (t := i32) 0#32, ()))) m := by
  by_cases hgr : cap.ult (top1 + 3#64) = true
  · rw [ite_eq_left hgr] at hStep
    by_cases h1 : ((cap <<< (1 : Nat)) + 3#64).ule cap = true
    · rw [ite_eq_left (Or.inl h1)] at hStep
      have hJe' := hOom m hStep; clear hOom hGrow; sym => fsteps
    have h1F : ((cap <<< (1 : Nat)) + 3#64).ule cap = false := Bool.eq_false_iff.mpr h1
    by_cases h2 : (0x01000000#64 : BitVec 64).ult ((cap <<< (1 : Nat)) + 3#64) = true
    · rw [ite_eq_left (Or.inr h2)] at hStep
      have hJe' := hOom m hStep; clear hOom hGrow; sym => fsteps
    have h2F : (0x01000000#64 : BitVec 64).ult ((cap <<< (1 : Nat)) + 3#64) = false :=
      Bool.eq_false_iff.mpr h2
    have hno : ¬ (((cap <<< (1 : Nat)) + 3#64).ule cap = true ∨
        (0x01000000#64 : BitVec 64).ult ((cap <<< (1 : Nat)) + 3#64) = true) :=
      not_or.mpr ⟨h1, h2⟩
    rw [ite_eq_right hno] at hStep
    sym => fsteps_nogrp; ftactic =>
      refine wp_call_m hRealloc c0MheapReallocSpec_mono hStep ?_
      rintro ⟨np, ⟨⟩⟩ m4 h4; dsimp only at h4
      by_cases hnp0 : np = 0#64
      · rw [ite_eq_left hnp0] at h4; subst hnp0
        have hJe' := hOom m4 h4; clear hOom hGrow; sym => fsteps
      rw [ite_eq_right hnp0] at h4
      have hJg' := hGrow ((cap <<< (1 : Nat)) + 3#64) np m4 h4; clear hOom hGrow; sym => fsteps
  · rw [ite_eq_right hgr] at hStep
    have hgrF : cap.ult (top1 + 3#64) = false := Bool.eq_false_iff.mpr hgr
    have hJg' := hGrow cap stk m hStep; clear hOom hGrow; sym => fsteps

public section

theorem lk_ind_check_no_nested_aux_wp (Γ : Env)
    (S_mkNested : Spec [i64] [i64]) (hMkM : SpecMono S_mkNested)
    (S_psetInit : Spec [i64] []) (hInitM : SpecMono S_psetInit)
    (S_psetIns : Spec [i64, i64, i64, i64] [i32]) (hInsM : SpecMono S_psetIns)
    (S_psetDest : Spec [i64, i64] []) (hDestM : SpecMono S_psetDest)
    (hMk : Γ.Has "lk_ind_mk_nested_name" S_mkNested)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hPInit : Γ.Has "lk_pset_init" S_psetInit)
    (hPIns : Γ.Has "lk_pset_insert" S_psetIns)
    (hPDest : Γ.Has "lk_pset_destroy" S_psetDest)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hUnsh : Γ.Has "lk_is_likely_unshared" lkIsLikelyUnsharedSpec)
    (hPfx : Γ.Has "lk_name_is_prefix_of" lkNameIsPrefixOfSpec) :
    ∀ xs m Q X, lkIndCheckNoNestedAuxSpec S_mkNested S_psetInit S_psetIns S_psetDest xs m Q X →
      Func.wp Γ lk_ind_check_no_nested_aux.body xs m Q X := by
  dsimp [lk_ind_check_no_nested_aux]; rintro ⟨rt, pool, e, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_ind_check_no_nested_aux_body
  dsimp only [lkIndCheckNoNestedAuxSpec] at hspec
  refine wp_call_m hMk hMkM hspec ?_; rintro ⟨pfx, ⟨⟩⟩ m1 h1; dsimp only at h1
  by_cases hp0 : pfx = 0#64
  · rw [ite_eq_left hp0] at h1; subst hp0; sym => fsteps
  rw [ite_eq_right hp0] at h1
  sym => fsteps_nogrp; ftactic =>
    refine wp_join_state1 (α := BitVec 64) (t := i64) (fun x => x)
      (fun found m' =>
        let rc := if found = 2#64 then 1#32 else if found ≠ 0#64 then 6#32 else 0#32
        lkCps lkDecCoreSpec (rt, pfx, ()) (fun _ m2 => Q (rc, ()) m2) m')
      (fun _Jf found m' hF => ?_) (fun Jf hJf => ?_)
    · by_cases hf2 : found = 2#64
      · rw [ite_eq_left hf2] at hF; subst hf2
        sym => fsteps_nogrp; ftactic =>
          exact wp_call_m hDec lkDecCoreSpec_mono hF fun _ _ hq => by sym => fsteps
      · rw [ite_eq_right hf2] at hF
        sym => fsteps_nogrp; ftactic =>
          refine wp_join_state1 (α := BitVec 32) (t := i32) (fun x => x)
            (fun rc m2 => lkCps lkDecCoreSpec (rt, pfx, ()) (fun _ m3 => Q (rc, ()) m3) m2)
            (fun _Jr _ m2 hD => wp_call_m hDec lkDecCoreSpec_mono hD fun _ _ hq => by sym => fsteps)
            (fun Jr hJr => ?_)
          by_cases hf0 : found ≠ 0#64
          · rw [ite_eq_left hf0] at hF; have hJr' := hJr 6#32 m' hF; clear hJr; sym => fsteps
          · rw [ite_eq_right hf0] at hF; have hJr' := hJr 0#32 m' hF; clear hJr; sym => fsteps
    · refine wp_call_m hMalloc c0MheapMallocSpec_mono h1 ?_; rintro ⟨ps, ⟨⟩⟩ m2 h2; dsimp only at h2
      by_cases hps0 : ps = 0#64
      · rw [ite_eq_left hps0] at h2; subst hps0
        have hJf' := hJf 2#64 m2 (by simpa using h2); clear hJf; sym => fsteps
      rw [ite_eq_right hps0] at h2
      sym => fsteps_nogrp; ftactic =>
        refine wp_call_m hPInit hInitM h2 fun () _ h3 => ?_
        sym => fsteps_nogrp; ftactic =>
          refine wp_call_m hMalloc c0MheapMallocSpec_mono h3 ?_
          rintro ⟨stk0, ⟨⟩⟩ m3 h4; dsimp only at h4
          by_cases hs0 : stk0 = 0#64
          · rw [ite_eq_left hs0] at h4; subst hs0
            sym => fsteps_nogrp; ftactic =>
              refine wp_call_m hPDest hDestM h4 fun () _ h5 => ?_
              refine wp_call_m hFree c0MheapFreeSpec_mono h5 fun () m4 h6 => ?_
              exact hJf 2#64 m4 (by simpa using h6)
          rw [ite_eq_right hs0] at h4; rcases h4 with ⟨slots0, R0, hsl0, hm3, hAfter0⟩
          have hmInit := push_pair_step (k := 0#64) (by simp [hsl0]) (by decide) hm3
          clear hm3
          sym => fsteps_nogrp; ftactic =>
            rename_i m4 hm4
            have hm4' : (lkPair64Arr stk0 (slots0.set 0 (e, 0#64)) ⋆ R0) m4 :=
              fold_pair_step (k := 0#64) (by simp [hsl0]) (by decide) (by framecalc using hm4)
            obtain ⟨fuel0, hLoop0⟩ := hAfter0 m4 hm4'; clear hm4 hAfter0
            refine wp_join_state (ts := [i64, i64, i64, i64, i32])
              (α := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32)
              (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2, ()))
              (fun s m' => lkNestedLoopExit S_psetDest rt pfx ps s.2.1 s.2.2.2.1 s.2.2.2.2 Q m')
              (fun _Je ⟨_, stkE, _, fndE, oomE⟩ m' hEx => ?_) (fun Je hJe => ?_)
            · dsimp only [Blocks.get, lkNestedLoopExit] at hEx ⊢
              refine wp_call_m hFree c0MheapFreeSpec_mono hEx fun () _ h5 => ?_
              refine wp_call_m hPDest hDestM h5 fun () _ h6 => ?_
              refine wp_call_m hFree c0MheapFreeSpec_mono h6 fun () m5 h7 => ?_
              refine wp_join_state1 (α := BitVec 64) (t := i64) (fun x => x)
                (fun r m6 =>
                  let rc := if r = 2#64 then 1#32 else if r ≠ 0#64 then 6#32 else 0#32
                  lkCps lkDecCoreSpec (rt, pfx, ()) (fun _ m7 => Q (rc, ()) m7) m6)
                (fun _Jr r m6 hR => hJf r m6 hR) (fun Jr hJr => ?_)
              by_cases hoo : oomE ≠ 0#32
              · rw [ite_eq_left hoo] at h7; have hJr' := hJr 2#64 m5 h7
                clear hJr hJf; sym => fsteps
              · rw [ite_eq_right hoo] at h7; have hJr' := hJr fndE m5 h7
                clear hJr hJf; sym => fsteps
            · refine wp_while_record (ts := [i64, i64, i64])
                (α := BitVec 64 × BitVec 64 × BitVec 64 × Nat × List (BitVec 64 × BitVec 64))
                (fun s => (s.1, s.2.1, s.2.2.1, ())) (fun s => s.2.2.2.1) (fun _ => True)
                (fun s m' => lkNestedFindLoop S_psetIns S_psetDest rt pool pfx ps s.2.2.2.1
                  s.1 s.2.1 s.2.2.1 s.2.2.2.2 m' Q)
                emp (fun _L hL => hL (32#64, stk0, 1#64, fuel0, slots0.set 0 (e, 0#64)) m4 trivial
                  (by rw [sep_emp]; exact hLoop0))
                fun _L ⟨cap, stk, top, fuel, slots⟩ m5 _ hInv ih => ?_
              rw [sep_emp] at hInv; dsimp only [Blocks.get] at hInv ⊢
              unfold lkNestedFindLoop at hInv
              by_cases ht0 : top = 0#64
              · rw [ite_eq_left ht0] at hInv; subst ht0
                have hJe' := hJe (cap, stk, 0#64, 0#64, 0#32) m5 hInv
                clear ih hJe hJf; sym => fsteps
              rw [ite_eq_right ht0] at hInv
              cases fuel with
              | zero => exact False.elim hInv
              | succ fuel' =>
                rcases hInv with ⟨htLe, hcBd, hslLen, ⟨Rs, hmS⟩, hTagS⟩
                have htPos : 0 < top.toNat := by
                  cases Nat.eq_zero_or_pos top.toNat with
                  | inl hz => exact absurd (BitVec.eq_of_toNat_eq hz) ht0
                  | inr hp => exact hp
                have hugt : (0#64 : BitVec 64).ult top = true := by simp [BitVec.ult, htPos]
                have ht1 : (top - 1#64).toNat = top.toNat - 1 := by
                  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
                    show (1#64 : BitVec 64).toNat = 1 from rfl]
                have ht1Lt : (top - 1#64).toNat < slots.length := by omega
                have hfit1 : (top - 1#64).toNat * 16 + 8 < 2 ^ 64 := by omega
                have hmPop := push_pair_step (k := top - 1#64) ht1Lt hfit1 hmS
                have hgetD : slots.getD (top - 1#64).toNat (0#64, 0#64) =
                    slots[(top - 1#64).toNat]'ht1Lt := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht1Lt, Option.getD_some]
                rw [hgetD] at hTagS
                let top1 := top - 1#64
                let cur := (slots[top1.toNat]'ht1Lt).1
                let off := (slots[top1.toNat]'ht1Lt).2
                let Knext c s t sl m' :=
                  lkNestedFindLoop S_psetIns S_psetDest rt pool pfx ps fuel' c s t sl m' Q
                clear hmS
                sym => fsteps_nogrp; ftactic =>
                  refine wp_call_m hTag lkObjTagSpec_mono hTagS ?_
                  rintro ⟨tag, ⟨⟩⟩ m6 h6; dsimp only at h6
                  refine wp_join_state0 (α := Unit)
                    (fun _ m' => lkNestedPredCps pool pfx cur (fun hit m2 =>
                      if hit then lkNestedLoopExit S_psetDest rt pfx ps stk cur 0#32 Q m2
                      else Knext cap stk top1 slots m2) m')
                    (fun _Jlf _ m' hPred => ?_) (fun Jlf hJlf => ?_)
                  · refine wp_join_state1 (α := Bool) (t := Ty.bool) (fun b => b)
                      (fun hit m2 =>
                        if hit then lkNestedLoopExit S_psetDest rt pfx ps stk cur 0#32 Q m2
                        else Knext cap stk top1 slots m2)
                      (fun _Jp hit m2 hH => ?_)
                      (fun Jp hJp => nested_pred_wp hTag hGet hPfx hPred hJp)
                    cases hit with
                    | true =>
                      have hJe' := hJe (cap, stk, top1, cur, 0#32) m2 hH
                      clear ih hJe hJf; sym => fsteps
                    | false =>
                      have hgo := ih (cap, stk, top1, fuel', slots) m2 (by dsimp only; omega)
                        trivial (by rw [sep_emp]; exact hH)
                      clear ih hJe hJf; sym => fsteps
                  · by_cases hleaf : tag = 4#32 ∨ tag = 0#32 ∨ tag = 3#32
                    · rw [ite_eq_left hleaf] at h6
                      have hJlf' := hJlf () m6 h6; clear hJlf ih hJe hJf
                      rcases hleaf with rfl | rfl | rfl <;> (sym => fsteps)
                    rw [ite_eq_right hleaf] at h6
                    have ⟨ht4, ht0', ht3⟩ : tag ≠ 4#32 ∧ tag ≠ 0#32 ∧ tag ≠ 3#32 :=
                      ⟨fun h => hleaf (Or.inl h), fun h => hleaf (Or.inr (Or.inl h)),
                       fun h => hleaf (Or.inr (Or.inr h))⟩
                    sym => fsteps_nogrp; ftactic =>
                      refine wp_join_state1 (α := Unit) (t := i32) (fun _ => 0#32)
                        (fun _ m' => lkNestedAfterCache S_psetDest rt pool pfx ps cur off tag
                          cap stk top1 slots Q Knext m')
                        (fun _Jc _ m' hAC => ?_) (fun Jc hJc => ?_)
                      · dsimp only [lkNestedAfterCache] at hAC
                        refine wp_join_state1 (α := Bool) (t := Ty.bool) (fun b => b)
                          (fun hit m3 =>
                            if hit then lkNestedLoopExit S_psetDest rt pfx ps stk cur 0#32 Q m3
                            else if tag.ule 4#32 = true ∨ tag = 9#32 then
                              Knext cap stk top1 slots m3
                            else if cap.ult (top1 + 3#64) = true then
                              let ncap := (cap <<< (1 : Nat)) + 3#64
                              if ncap.ule cap = true ∨
                                  (0x01000000#64 : BitVec 64).ult ncap = true then
                                lkNestedLoopExit S_psetDest rt pfx ps stk 0#64 1#32 Q m3
                              else
                                lkCps c0MheapReallocSpec (rt, stk, ncap <<< (4 : Nat), ())
                                  (fun (np, ()) m4 =>
                                    if np = 0#64 then
                                      lkNestedLoopExit S_psetDest rt pfx ps stk 0#64 1#32 Q m4
                                    else ∃ slots', lkNestedPushChildren cur off tag ncap np top1
                                      slots' (Knext ncap np) m4) m3
                            else lkNestedPushChildren cur off tag cap stk top1 slots
                              (Knext cap stk) m3)
                          (fun _Jp hit m3 hH => ?_)
                          (fun Jp hJp => nested_pred_wp hTag hGet hPfx hAC hJp)
                        cases hit with
                        | true =>
                          have hJe' := hJe (cap, stk, top1, cur, 0#32) m3 hH
                          clear ih hJe hJf; sym => fsteps
                        | false =>
                          simp only [Bool.false_eq_true, ↓reduceIte] at hH
                          by_cases hskip : tag.ule 4#32 = true ∨ tag = 9#32
                          · rw [ite_eq_left hskip] at hH
                            have hgo := ih (cap, stk, top1, fuel', slots) m3
                              (by dsimp only; omega) trivial (by rw [sep_emp]; exact hH)
                            clear ih hJe hJf
                            rcases hskip with hle4 | rfl
                            · sym => fsteps
                            · sym => fsteps
                          rw [ite_eq_right hskip] at hH
                          have ⟨hgt4, hne9⟩ := not_or.mp hskip
                          have hgt4F : tag.ule 4#32 = false := Bool.eq_false_iff.mpr hgt4
                          sym => fsteps_nogrp; ftactic =>
                            refine wp_join_state (ts := [i64, i64, i32])
                              (α := BitVec 64 × BitVec 64 × List (BitVec 64 × BitVec 64))
                              (fun s => (s.1, s.2.1, 0#32, ()))
                              (fun s m4 => lkNestedPushChildren cur off tag s.1 s.2.1 top1 s.2.2
                                (Knext s.1 s.2.1) m4)
                              (fun _Jg ⟨cap', stk', slots'⟩ m4 hPush => ?_) (fun Jg hJg => ?_)
                            · dsimp only [Blocks.get, lkNestedPushChildren] at hPush ⊢
                              rcases hPush with ⟨ht3Le, hcBd', hslLen', _, hBrPush⟩
                              have ht1Lt' : top1.toNat < slots'.length := by omega
                              have hf0 : top1.toNat * 16 + 8 < 2 ^ 64 := by omega
                              have ht1p1 : (top1 + 1#64).toNat = top1.toNat + 1 :=
                                bv64_add_small (n := 1) (by omega)
                              have ht1p2 : (top1 + 1#64 + 1#64).toNat = top1.toNat + 2 := by
                                rw [BitVec.add_assoc,
                                  show (1#64 : BitVec 64) + 1#64 = 2#64 from rfl]
                                exact bv64_add_small (n := 2) (by omega)
                              have hf1 : (top1 + 1#64).toNat * 16 + 8 < 2 ^ 64 := by omega
                              have hf2 : (top1 + 1#64 + 1#64).toNat * 16 + 8 < 2 ^ 64 := by omega
                              let DoneP (xs : Tup Val [i64]) (m' : Mem 64) : Prop :=
                                ∃ sl', Knext cap' stk' xs.1 sl' m'
                              refine wp_join_group DoneP
                                (fun _ ⟨nt, ⟨⟩⟩ m' ⟨sl', hk⟩ =>
                                  ih (cap', stk', nt, fuel', sl') m' (by dsimp only; omega)
                                    trivial (by rw [sep_emp]; exact hk))
                                (fun Jd hJd => ?_)
                              by_cases ht10 : tag = 10#32
                              · rw [ite_eq_left ht10] at hBrPush; subst ht10
                                sym => fsteps_nogrp; ftactic =>
                                  refine nested_push_ctor_wp (stk := stk') (k := top1)
                                    (cur := cur) (o := off) hGet ?_ ht1Lt' hf0 ?_
                                  · rfl
                                  · exact lkCps_mono lkCtorGetSpec_mono hBrPush
                                      fun ⟨c1, ⟨⟩⟩ m5 ⟨R5, hm5, hA⟩ =>
                                      ⟨R5, hm5, fun m6 hm6 =>
                                        hJd (top1 + 1#64, ()) m6 ⟨_, hA m6 hm6⟩⟩
                              rw [ite_eq_right ht10] at hBrPush
                              sym => fsteps_nogrp; ftactic =>
                                refine wp_join_group DoneP (fun _ xs m' h => hJd xs m' h)
                                  fun Jd hJd => ?_
                                by_cases ht11 : tag = 11#32
                                · rw [ite_eq_left ht11] at hBrPush; subst ht11
                                  sym => fsteps_nogrp; ftactic =>
                                    refine nested_push_ctor_wp (stk := stk') (k := top1)
                                      (cur := cur) (o := off) hGet ?_ ht1Lt' hf0 ?_
                                    · rfl
                                    · exact lkCps_mono lkCtorGetSpec_mono hBrPush
                                        fun ⟨c2, ⟨⟩⟩ m5 ⟨R5, hm5, hA⟩ =>
                                        ⟨R5, hm5, fun m6 hm6 =>
                                          hJd (top1 + 1#64, ()) m6 ⟨_, hA m6 hm6⟩⟩
                                rw [ite_eq_right ht11] at hBrPush
                                sym => fsteps_nogrp; ftactic =>
                                  refine wp_join_group DoneP (fun _ xs m' h => hJd xs m' h)
                                    fun Jd hJd => ?_
                                  by_cases ht5 : tag = 5#32
                                  · rw [ite_eq_left ht5] at hBrPush; subst ht5
                                    sym => fsteps_nogrp; ftactic =>
                                      refine nested_push_ctor_wp (stk := stk') (k := top1)
                                        (cur := cur) (o := off) hGet ?_ ht1Lt' hf0 ?_
                                      · rfl
                                      · refine lkCps_mono lkCtorGetSpec_mono hBrPush
                                          fun ⟨c1, ⟨⟩⟩ m5 ⟨R5, hm5, hA1⟩ =>
                                          ⟨R5, hm5, fun m6 hm6 => ?_⟩
                                        have h1Lt : (top1 + 1#64).toNat <
                                            (slots'.set top1.toNat (c1, off)).length := by
                                          simp [ht1p1]; omega
                                        sym => fsteps_nogrp; ftactic =>
                                          refine nested_push_ctor_wp (stk := stk')
                                            (k := top1 + 1#64) (cur := cur) (o := off)
                                            hGet ?_ h1Lt hf1 ?_
                                          · rfl
                                          · refine lkCps_mono lkCtorGetSpec_mono (hA1 m6 hm6)
                                              fun ⟨c0, ⟨⟩⟩ m7 ⟨R7, hm7, hA2⟩ =>
                                              ⟨R7, hm7, fun m8 hm8 => ?_⟩
                                            rw [ht1p1] at hm8
                                            have hfin := hA2 m8 hm8
                                            rw [show top1 + 1#64 + 1#64 = top1 + 2#64 by
                                              rw [BitVec.add_assoc]; rfl]
                                            exact hJd (top1 + 2#64, ()) m8 ⟨_, hfin⟩
                                  rw [ite_eq_right ht5] at hBrPush
                                  sym => fsteps_nogrp; ftactic =>
                                    refine wp_join_group DoneP (fun _ xs m' h => hJd xs m' h)
                                      fun Jd hJd => ?_
                                    refine wp_join_state0 (α := Unit)
                                      (fun _ m4' =>
                                        lkCps lkCtorGetSpec (cur, 2#32, ()) (fun (c2, ()) m5 =>
                                          ∃ R5, (lkPair64Arr stk' slots' ⋆ R5) m5 ∧
                                          let s1 := slots'.set top1.toNat (c2, off + 1#64)
                                          ∀ m6, (lkPair64Arr stk' s1 ⋆ R5) m6 →
                                            lkCps lkCtorGetSpec (cur, 1#32, ()) (fun (c1, ()) m7 =>
                                              ∃ R7, (lkPair64Arr stk' s1 ⋆ R7) m7 ∧
                                              let s2 := s1.set (top1.toNat + 1) (c1, off)
                                              ∀ m8, (lkPair64Arr stk' s2 ⋆ R7) m8 →
                                                Knext cap' stk' (top1 + 2#64) s2 m8) m6) m4')
                                      (fun _Jlp _ m4' hLp => ?_) (fun Jlp hJlp => ?_)
                                    · sym => fsteps_nogrp; ftactic =>
                                        refine nested_push_ctor_off1_wp (stk := stk') (k := top1)
                                          (cur := cur) (o := off) hGet ?_ ht1Lt' hf0 ?_
                                        · rfl
                                        · refine lkCps_mono lkCtorGetSpec_mono hLp
                                            fun ⟨c2, ⟨⟩⟩ m5 ⟨R5, hm5, hA1⟩ =>
                                            ⟨R5, hm5, fun m6 hm6 => ?_⟩
                                          have h1Lt : (top1 + 1#64).toNat <
                                              (slots'.set top1.toNat (c2, off + 1#64)).length := by
                                            simp [ht1p1]; omega
                                          sym => fsteps_nogrp; ftactic =>
                                            refine nested_push_ctor_wp (stk := stk')
                                              (k := top1 + 1#64) (cur := cur) (o := off)
                                              hGet ?_ h1Lt hf1 ?_
                                            · rfl
                                            · refine lkCps_mono lkCtorGetSpec_mono (hA1 m6 hm6)
                                                fun ⟨c1, ⟨⟩⟩ m7 ⟨R7, hm7, hA2⟩ =>
                                                ⟨R7, hm7, fun m8 hm8 => ?_⟩
                                              rw [ht1p1] at hm8
                                              have hfin := hA2 m8 hm8
                                              rw [show top1 + 1#64 + 1#64 = top1 + 2#64 by
                                                rw [BitVec.add_assoc]; rfl]
                                              exact hJd (top1 + 2#64, ()) m8 ⟨_, hfin⟩
                                    · by_cases ht67 : tag = 6#32 ∨ tag = 7#32
                                      · rw [ite_eq_left ht67] at hBrPush
                                        have hJlp' := hJlp () m4 hBrPush; clear hJlp hJd ih hJe hJf
                                        rcases ht67 with rfl | rfl <;> (sym => fsteps)
                                      rw [ite_eq_right ht67] at hBrPush
                                      have ⟨ht6, ht7⟩ := not_or.mp ht67
                                      sym => fsteps_nogrp; ftactic =>
                                        refine wp_join_group DoneP (fun _ xs m' h => hJd xs m' h)
                                          fun Jd hJd => ?_
                                        by_cases ht8 : tag = 8#32
                                        · rw [ite_eq_left ht8] at hBrPush; subst ht8
                                          sym => fsteps_nogrp; ftactic =>
                                            refine nested_push_ctor_off1_wp (stk := stk')
                                              (k := top1) (cur := cur) (o := off)
                                              hGet ?_ ht1Lt' hf0 ?_
                                            · rfl
                                            · refine lkCps_mono lkCtorGetSpec_mono hBrPush
                                                fun ⟨c3, ⟨⟩⟩ m5 ⟨R5, hm5, hA1⟩ =>
                                                ⟨R5, hm5, fun m6 hm6 => ?_⟩
                                              have h1Lt : (top1 + 1#64).toNat <
                                                  (slots'.set top1.toNat
                                                    (c3, off + 1#64)).length := by
                                                simp [ht1p1]; omega
                                              sym => fsteps_nogrp; ftactic =>
                                                refine nested_push_ctor_wp (stk := stk')
                                                  (k := top1 + 1#64) (cur := cur) (o := off)
                                                  hGet ?_ h1Lt hf1 ?_
                                                · rfl
                                                · refine lkCps_mono lkCtorGetSpec_mono (hA1 m6 hm6)
                                                    fun ⟨c2, ⟨⟩⟩ m7 ⟨R7, hm7, hA2⟩ =>
                                                    ⟨R7, hm7, fun m8 hm8 => ?_⟩
                                                  rw [ht1p1] at hm8
                                                  have h2Lt : (top1 + 1#64 + 1#64).toNat <
                                                      ((slots'.set top1.toNat (c3, off + 1#64)).set
                                                        (top1.toNat + 1) (c2, off)).length := by
                                                    simp [ht1p2]; omega
                                                  sym => fsteps_nogrp; ftactic =>
                                                    refine nested_push_ctor_wp (stk := stk')
                                                      (k := top1 + 1#64 + 1#64) (cur := cur)
                                                      (o := off) hGet ?_ h2Lt hf2 ?_
                                                    · rfl
                                                    · refine lkCps_mono lkCtorGetSpec_mono
                                                        (hA2 m8 hm8)
                                                        fun ⟨c1, ⟨⟩⟩ m9 ⟨R9, hm9, hA3⟩ =>
                                                        ⟨R9, hm9, fun m10 hm10 => ?_⟩
                                                      rw [ht1p2] at hm10
                                                      have hfin := hA3 m10 hm10
                                                      rw [show top1 + 1#64 + 1#64 + 1#64 =
                                                          top1 + 3#64 by
                                                        rw [BitVec.add_assoc, BitVec.add_assoc]
                                                        rfl]
                                                      exact hJd (top1 + 3#64, ()) m10 ⟨_, hfin⟩
                                        · rw [ite_eq_right ht8] at hBrPush
                                          have hJd' := hJd (top1, ()) m4 ⟨_, hBrPush⟩
                                          clear hJd hJlp ih hJe hJf; sym => fsteps
                            · exact nested_grow_wp hRealloc
                                (Qoom := lkNestedLoopExit S_psetDest rt pfx ps stk 0#64 1#32 Q)
                                (Qgrow := fun c' s' m4 => ∃ sl',
                                  lkNestedPushChildren cur off tag c' s' top1 sl' (Knext c' s') m4)
                                (by
                                  dsimp only [top1] at hH ⊢
                                  rw [show (1 : BitVec 64) = 1#64 from rfl]
                                  by_cases hgr : cap.ult (top - 1#64 + 3#64) = true
                                  · rw [ite_eq_left hgr] at hH ⊢; exact hH
                                  · rw [ite_eq_right hgr] at hH ⊢; exact ⟨slots, hH⟩)
                                (fun m' hO => hJe (cap, stk, top1, 0#64, 1#32) m' hO)
                                (fun c' s' m' ⟨sl', hP⟩ => hJg (c', s', sl') m' hP)
                      · exact nested_cache_wp hInsM hUnsh hPIns h6
                          (fun m' hO => hJe (cap, stk, top1, 0#64, 1#32) m' hO)
                          (fun m' hS => ih (cap, stk, top1, fuel', slots) m'
                            (by dsimp only; omega) trivial (by rw [sep_emp]; exact hS))
                          (fun m' hK => hJc () m' hK)

private theorem lkExpr_hasNested_decomp (e : LkExpr) (off : Nat) :
    lkExprHasNestedAux e = true →
    lkExprNestedHitHere e = true ∨
      ∃ q ∈ lkExprFindChildFrames off e,
        lkExprHasNestedAux q.1 = true ∧ lkExprNodeSize q.1 < lkExprNodeSize e := by
  intro h
  cases e with
  | bvar _ | fvar _ | mvar _ | sort _ | lit _ => simp [lkExprHasNestedAux] at h
  | const _ _ => left; exact h
  | app f a =>
    right; simp only [lkExprHasNestedAux, Bool.or_eq_true] at h
    rcases h with hf | ha
    · exact ⟨(f, off), by simp [lkExprFindChildFrames], hf, by simp [lkExprNodeSize]; omega⟩
    · exact ⟨(a, off), by simp [lkExprFindChildFrames], ha, by simp [lkExprNodeSize]; omega⟩
  | lam _ ty bd _ | forallE _ ty bd _ =>
    right; simp only [lkExprHasNestedAux, Bool.or_eq_true] at h
    rcases h with ht | hb
    · exact ⟨(ty, off), by simp [lkExprFindChildFrames], ht, by simp [lkExprNodeSize]; omega⟩
    · exact ⟨(bd, off + 1), by simp [lkExprFindChildFrames], hb, by simp [lkExprNodeSize]; omega⟩
  | letE _ ty val bd _ =>
    right; simp only [lkExprHasNestedAux, Bool.or_eq_true] at h
    rcases h with (ht | hv) | hb
    · exact ⟨(ty, off), by simp [lkExprFindChildFrames], ht, by simp [lkExprNodeSize]; omega⟩
    · exact ⟨(val, off), by simp [lkExprFindChildFrames], hv, by simp [lkExprNodeSize]; omega⟩
    · exact ⟨(bd, off + 1), by simp [lkExprFindChildFrames], hb, by simp [lkExprNodeSize]; omega⟩
  | mdata _ e =>
    right; exact ⟨(e, off), by simp [lkExprFindChildFrames], h, by simp [lkExprNodeSize]⟩
  | proj s _ e =>
    simp only [lkExprHasNestedAux, Bool.or_eq_true] at h
    rcases h with hs | he
    · left; exact hs
    · right; exact ⟨(e, off), by simp [lkExprFindChildFrames], he, by simp [lkExprNodeSize]⟩

private theorem lkFindNestedPure_sound_aux :
    ∀ (fuel : Nat) (seen stk : List (LkExpr × Nat)),
      (∀ p ∈ seen, lkExprHasNestedAux p.1 = true →
        ∃ q ∈ stk, lkExprHasNestedAux q.1 = true ∧ lkExprNodeSize q.1 < lkExprNodeSize p.1) →
      (∃ q ∈ stk, lkExprHasNestedAux q.1 = true) →
      lkFindNestedPure seen fuel stk ≠ some false := by
  intro fuel
  induction fuel with
  | zero =>
    intro seen stk _ hW; cases stk with
    | nil => rcases hW with ⟨_, hm, _⟩; cases hm
    | cons _ _ => simp [lkFindNestedPure]
  | succ f ih =>
    intro seen stk hSeen hW
    cases stk with
    | nil => rcases hW with ⟨_, hm, _⟩; cases hm
    | cons hd rest =>
      rcases hd with ⟨cur, off⟩
      unfold lkFindNestedPure
      by_cases hmem : (cur, off) ∈ seen
      · rw [ite_eq_left hmem]
        have hDrop : ∀ q ∈ (cur, off) :: rest, lkExprHasNestedAux q.1 = true →
            ∃ q' ∈ rest, lkExprHasNestedAux q'.1 = true ∧
              lkExprNodeSize q'.1 ≤ lkExprNodeSize q.1 := by
          intro q hq hqH
          rcases List.mem_cons.mp hq with rfl | hr
          · obtain ⟨w, hwM, hwH, hwLt⟩ := hSeen (cur, off) hmem hqH
            rcases List.mem_cons.mp hwM with rfl | hwr
            · omega
            · exact ⟨w, hwr, hwH, Nat.le_of_lt hwLt⟩
          · exact ⟨q, hr, hqH, Nat.le_refl _⟩
        apply ih seen rest
        · intro p hp hpH
          obtain ⟨q, hqM, hqH, hqLt⟩ := hSeen p hp hpH
          obtain ⟨q', hq'M, hq'H, hq'Le⟩ := hDrop q hqM hqH
          exact ⟨q', hq'M, hq'H, Nat.lt_of_le_of_lt hq'Le hqLt⟩
        · obtain ⟨q, hqM, hqH⟩ := hW
          obtain ⟨q', hq'M, hq'H, _⟩ := hDrop q hqM hqH
          exact ⟨q', hq'M, hq'H⟩
      · rw [ite_eq_right hmem]
        by_cases hhit : lkExprNestedHitHere cur = true
        · rw [ite_eq_left hhit]; decide
        · rw [ite_eq_right hhit]
          have hRepl : ∀ q ∈ (cur, off) :: rest, lkExprHasNestedAux q.1 = true →
              ∃ q' ∈ lkExprFindChildFrames off cur ++ rest,
                lkExprHasNestedAux q'.1 = true ∧ lkExprNodeSize q'.1 ≤ lkExprNodeSize q.1 ∧
                (q = (cur, off) → lkExprNodeSize q'.1 < lkExprNodeSize cur) := by
            intro q hq hqH
            rcases List.mem_cons.mp hq with rfl | hr
            · rcases lkExpr_hasNested_decomp cur off hqH with hH | ⟨c, hcM, hcH, hcLt⟩
              · exact absurd hH hhit
              · exact ⟨c, List.mem_append_left _ hcM, hcH, Nat.le_of_lt hcLt, fun _ => hcLt⟩
            · by_cases heq : q = (cur, off)
              · subst heq
                rcases lkExpr_hasNested_decomp cur off hqH with hH | ⟨c, hcM, hcH, hcLt⟩
                · exact absurd hH hhit
                · exact ⟨c, List.mem_append_left _ hcM, hcH, Nat.le_of_lt hcLt, fun _ => hcLt⟩
              · exact ⟨q, List.mem_append_right _ hr, hqH, Nat.le_refl _, fun h => absurd h heq⟩
          apply ih ((cur, off) :: seen) (lkExprFindChildFrames off cur ++ rest)
          · intro p hp hpH
            rcases List.mem_cons.mp hp with rfl | hpS
            · rcases lkExpr_hasNested_decomp cur off hpH with hH | ⟨c, hcM, hcH, hcLt⟩
              · exact absurd hH hhit
              · exact ⟨c, List.mem_append_left _ hcM, hcH, hcLt⟩
            · obtain ⟨q, hqM, hqH, hqLt⟩ := hSeen p hpS hpH
              obtain ⟨q', hq'M, hq'H, hq'Le, _⟩ := hRepl q hqM hqH
              exact ⟨q', hq'M, hq'H, Nat.lt_of_le_of_lt hq'Le hqLt⟩
          · obtain ⟨q, hqM, hqH⟩ := hW
            obtain ⟨q', hq'M, hq'H, _, _⟩ := hRepl q hqM hqH
            exact ⟨q', hq'M, hq'H⟩

/-- **Pure DAG-Memoization Soundness (`lkFindNestedPure` → `lkExprHasNestedAux`)**:
Whenever the memoized `lean::find_tpl` DFS (`lkFindNestedPure`) terminates cleanly with `some false`
(`LK_IND_OK`), NO reachable `const` or `proj` subexpression of `e` carries the `_nested` prefix! -/
theorem lkFindNestedPure_sound {e : LkExpr} {fuel : Nat}
    (h : lkFindNestedPure [] fuel [(e, 0)] = some false) : lkExprHasNestedAux e = false := by
  cases he : lkExprHasNestedAux e with
  | false => rfl
  | true =>
    exfalso
    exact lkFindNestedPure_sound_aux fuel [] [(e, 0)] (fun _ hm => by cases hm)
      ⟨(e, 0), List.mem_cons_self, he⟩ h

end

private theorem lkIndWp2_std3_bundle : True := by
  let _ := @lk_ind_mk_local_decl_wp
  let _ := @lk_ind_mk_local_decl_for_wp
  let _ := @lk_ind_is_valid_ind_app_wp
  let _ := @lk_ind_init_elim_level_wp
  let _ := @lk_ind_check_positivity_wp
  let _ := @lk_ind_elim_only_at_zero_wp
  let _ := @lk_ind_check_no_nested_aux_wp
  let _ := @lkFindNestedPure_sound
  trivial

#assert_std3 lkIndWp2_std3_bundle

end LeanQbe.T.Examples.LeanKernel.Env.InductiveWp2
