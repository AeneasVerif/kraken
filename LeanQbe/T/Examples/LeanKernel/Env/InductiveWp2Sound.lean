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
public import LeanQbe.T.Examples.LeanKernel.Env.InductiveWp2
public import LeanQbe.T.Examples.LeanKernel.Spec.Inductive
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# Honest `Func.wp`-Composed High-Level Validator Soundness Bridges (`Env/InductiveWp2Sound.lean`)

Architecture-isolated (`0` ISA imports, `0` `Accel/` imports, `XPost := False`, `<= std3`, `0`
`sorry`) end-to-end `Func.wp` soundness bridges composing the `Env/InductiveWp2.lean` WP theorems
directly with the declarative `Spec/Inductive.lean` soundness theorems:
1. `lk_ind_init_elim_level_wp_sound`: `Func.wp` → `CanLargeElim ∧ lkIndPickElimNamePure_fresh`
2. `lk_ind_check_positivity_wp_sound`: `Func.wp` → `VInductDecl.IsPosField`
3. `lk_ind_elim_only_at_zero_wp_sound`: `Func.wp` → `VInductDecl.CanLargeElim`
   (+ concrete finite `Mem 64` witness `nv_lk_ind_elim_only_at_zero_sound`)
4. `lk_ind_check_no_nested_aux_wp_sound`: `Func.wp` → `lkExprHasNestedAux e = false`
   (direct DAG-memoization induction over `lkNestedFindSync` / `lkNestedFindLoop`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Env.InductiveWp2Sound

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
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
open LeanQbe.T.Examples.LeanKernel.Env.InductiveWp LeanQbe.T.Examples.LeanKernel.Env.InductiveWp2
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
    throwError "Env.InductiveWp2Sound leaked forbidden imports: {bad.toList}"

/-! ## 1. `lk_ind_init_elim_level_wp_sound` & `lk_ind_check_positivity_wp_sound` -/

public section

/-- **Honest `Func.wp` Soundness Bridge (`lk_ind_init_elim_level` → `CanLargeElim` & freshness)**:
Composes `lk_ind_init_elim_level_wp` with `lkIndElimOnlyAtZeroPure_sound`,
`lkIndPickElimNamePure_fresh`, and `lkIndRecLParams_nodup`. -/
theorem lk_ind_init_elim_level_wp_sound (Γ : Env)
    (S_elim : Spec [i64] [i32]) (hElimM : SpecMono S_elim)
    (S_mkU : Spec [i64] [i64]) (hMkUM : SpecMono S_mkU)
    (S_append : Spec [i64, i64, i64] [i64]) (hAppM : SpecMono S_append)
    (hElim : Γ.Has "lk_ind_elim_only_at_zero" S_elim)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec) (hLZero : Γ.Has "lk_level_zero" lkLevelZeroSpec)
    (hMkU : Γ.Has "lk_ind_mk_u_name" S_mkU) (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hInList : Γ.Has "lk_ind_name_in_list" lkIndNameInListSpec)
    (hAppend : Γ.Has "lk_name_append_index_after" S_append)
    (hMkParam : Γ.Has "lk_level_mk_param" lkLevelMkParamSpec)
    (decl : VInductDecl) (lps : List LkName) (hNodup : lps.Nodup)
    {st : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    (hElimSound : ∀ Q0, S_elim (st, ()) m Q0 (fun _ _ _ _ => False) →
      S_elim (st, ()) m
        (fun (z, ()) m1 => Q0 (z, ()) m1 ∧ (z = 0#32 → lkIndElimOnlyAtZeroPure decl = false))
        (fun _ _ _ _ => False))
    (hSpec : lkIndInitElimLevelSpec S_elim S_mkU S_append (st, ()) m Q (fun _ _ _ _ => False)) :
    Func.wp Γ lk_ind_init_elim_level.body (st, ()) m
      (fun (rc, ()) m' => Q (rc, ()) m' ∧
        (rc = 0#32 →
          (∃ R, (cell64 (st + 128#64) 1#64 ⋆ R) m') ∨
          (decl.CanLargeElim ∧ lkIndPickElimNamePure lps ∉ lps ∧
            (lkIndPickElimNamePure lps :: lps).Nodup)))
      (fun _ _ _ _ => False) := by
  apply lk_ind_init_elim_level_wp Γ S_elim hElimM S_mkU hMkUM S_append hAppM
    hElim hDec hLZero hMkU hInc hInList hAppend hMkParam
  dsimp only [lkIndInitElimLevelSpec] at hSpec ⊢
  refine lkCps_mono hElimM (hElimSound _ hSpec) fun ⟨zonly, ⟨⟩⟩ m1 ⟨h1, hZ0⟩ => ?_
  dsimp only at h1 ⊢
  by_cases hz2 : zonly = 2#32
  · rw [ite_eq_left hz2] at h1 ⊢; exact ⟨h1, fun h => absurd h (by decide)⟩
  rw [ite_eq_right hz2] at h1 ⊢
  by_cases hz0 : zonly ≠ 0#32
  · rw [ite_eq_left hz0] at h1 ⊢; rcases h1 with ⟨rt, oldE, R1, hm1, hD⟩
    refine ⟨rt, oldE, R1, hm1, lkCps_mono lkDecCoreSpec_mono hD fun _ m2 ⟨o2, R2, hm2, hk⟩ =>
      ⟨o2, R2, hm2, fun m3 hm3 => ⟨hk m3 hm3, fun _ => Or.inl ⟨R2, hm3⟩⟩⟩⟩
  rw [ite_eq_right hz0] at h1 ⊢
  have hLarge : lkIndElimOnlyAtZeroPure decl = false := hZ0 (Decidable.of_not_not hz0)
  rcases h1 with ⟨rt, R1, hm1, hMkS⟩
  refine ⟨rt, R1, hm1, lkCps_mono hMkUM hMkS fun ⟨uBase, ⟨⟩⟩ m2 h2 => ?_⟩
  dsimp only at h2 ⊢
  by_cases hu0 : uBase = 0#64
  · rw [ite_eq_left hu0] at h2 ⊢; exact ⟨h2, fun h => absurd h (by decide)⟩
  rw [ite_eq_right hu0] at h2 ⊢; rcases h2 with ⟨hR2, hIncS⟩
  refine ⟨hR2, lkCps_mono lkIncSpec_mono hIncS fun () m3 ⟨lps', hLp⟩ => ⟨lps', ?_⟩⟩
  have hLMono : ∀ (f : Nat) u idx k m' (Qa Qb : BitVec 64 → LkName → Mem 64 → Prop)
      (Oa Ob : Mem 64 → Prop),
      (∀ u n m'', Qa u n m'' → Qb u n m'') → (∀ m'', Oa m'' → Ob m'') →
      lkIndFreshElimLoop S_append st rt uBase lps' (fun m' => ∃ Rk, (cell64 st rt ⋆ Rk) m')
        f u idx k m' Qa Oa →
      lkIndFreshElimLoop S_append st rt uBase lps' (fun m' => ∃ Rk, (cell64 st rt ⋆ Rk) m')
        f u idx k m' Qb Ob := by
    intro f; induction f with
    | zero => intro _ _ _ _ _ _ _ _ _ _ h; exact False.elim h
    | succ f' ih =>
      intro u idx k m' Qa Qb Oa Ob hq ho ⟨hK, Na, lp, po, R, hm, hC, hD, hL, hU, hBr⟩
      refine ⟨hK, Na, lp, po, R, hm, hC, hD, hL, hU, ?_⟩
      by_cases hm' : lps'.contains (lkIndElimCand k) = true
      · rw [ite_eq_left hm'] at hBr ⊢; rcases hBr with ⟨h1', h2', hA⟩
        refine ⟨h1', h2', lkCps_mono hAppM hA fun ⟨nu, ⟨⟩⟩ m4 h4 => ?_⟩
        dsimp only at h4 ⊢
        by_cases hnu : nu = 0#64
        · rw [ite_eq_left hnu] at h4 ⊢
          exact lkCps_mono lkDecCoreSpec_mono h4 fun _ _ h5 =>
            lkCps_mono lkDecCoreSpec_mono h5 fun _ m6 => ho m6
        · rw [ite_eq_right hnu] at h4 ⊢
          exact lkCps_mono lkDecCoreSpec_mono h4 fun _ m5 =>
            ih nu (idx + 1#64) (k + 1) m5 _ _ _ _ hq ho
      · rw [ite_eq_right hm'] at hBr ⊢; exact hq _ _ _ hBr
  refine hLMono _ _ _ _ _ _ _ _ _ (fun uF _ m4 ⟨hR4, hMp⟩ => ⟨hR4,
    lkCps_mono lkLevelMkParamSpec_mono2 hMp fun ⟨lvl, ⟨⟩⟩ m5 h5 => ?_⟩)
    (fun mO hO => ⟨hO, fun h => absurd h (by decide)⟩) hLp
  dsimp only at h5 ⊢
  by_cases hl0 : lvl = 0#64
  · rw [ite_eq_left hl0] at h5 ⊢
    exact lkCps_mono lkDecCoreSpec_mono h5 fun _ _ hq => ⟨hq, fun h => absurd h (by decide)⟩
  · rw [ite_eq_right hl0] at h5 ⊢; rcases h5 with ⟨oE, R5, hm5, hDo⟩
    exact ⟨oE, R5, hm5, lkCps_mono lkDecCoreSpec_mono hDo fun _ m6 ⟨o6, R6, hm6, hA⟩ =>
      ⟨o6, R6, hm6, fun m7 hm7 => lkCps_mono lkDecCoreSpec_mono (hA m7 hm7) fun _ _ hq =>
        ⟨hq, fun _ => Or.inr ⟨lkIndElimOnlyAtZeroPure_sound hLarge,
          lkIndPickElimNamePure_fresh lps, lkIndRecLParams_nodup hNodup⟩⟩⟩⟩

/-- **Honest `Func.wp` Soundness Bridge (`lk_ind_check_positivity` → `VInductDecl.IsPosField`)**:
Composes `lk_ind_check_positivity_wp` with `lkIndCheckPositivityPure_sound`. -/
theorem lk_ind_check_positivity_wp_sound (Γ : Env)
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
    (hVal : Γ.Has "lk_ind_is_valid_ind_app" S_validApp)
    {decl : VInductDecl} {fi : Nat} {e : VExpr} {st t : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    (hOccSound : ∀ w m0 Q0, S_hasOcc (st, w, ()) m0 Q0 (fun _ _ _ _ => False) →
      S_hasOcc (st, w, ()) m0
        (fun (ho, ()) m1 => Q0 (ho, ()) m1 ∧ (ho = 0#32 → decl.hasIndOcc e = false))
        (fun _ _ _ _ => False))
    (hValSound : ∀ w m0 Q0, S_validApp (st, w, ()) m0 Q0 (fun _ _ _ _ => False) →
      S_validApp (st, w, ()) m0
        (fun (vid, ()) m1 => Q0 (vid, ()) m1 ∧
          (vid ≠ 0xFFFFFFFFFFFFFFFF#64 → vid ≠ 0xFFFFFFFFFFFFFFFE#64 →
            (decl.parseRecField fi e).isSome = true))
        (fun _ _ _ _ => False))
    (hSpec : lkIndCheckPositivitySpec S_whnf S_hasOcc S_mkLoc S_inst1 S_validApp
      (st, t, ()) m Q (fun _ _ _ _ => False)) :
    Func.wp Γ lk_ind_check_positivity.body (st, t, ()) m
      (fun (rc, ()) m' => Q (rc, ()) m' ∧ (rc = 0#32 → decl.IsPosField fi e))
      (fun _ _ _ _ => False) := by
  let Q' : Post [i32] := fun (rc, ()) m' => Q (rc, ()) m' ∧ (rc = 0#32 → decl.IsPosField fi e)
  have hNe0 : ∀ {rc : BitVec 32}, rc ≠ 0#32 → ∀ m', Q (rc, ()) m' → Q' (rc, ()) m' :=
    fun hne _ hq => ⟨hq, fun h => absurd h hne⟩
  have hLoopS : ∀ rt sH sN fuel cur m0,
      lkIndPosLoop S_whnf S_hasOcc S_mkLoc S_inst1 S_validApp st rt sH sN fuel cur m0 Q →
      lkIndPosLoop S_whnf S_hasOcc S_mkLoc S_inst1 S_validApp st rt sH sN fuel cur m0 Q' := by
    intro rt sH sN fuel; induction fuel with
    | zero => intro _ _ h; exact False.elim h
    | succ f ih =>
      intro cur m0 hL
      refine lkCps_mono hWhnfM hL fun ⟨w, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
      by_cases hw : w = 0#64
      · rw [ite_eq_left hw] at h1 ⊢; exact lkIndPosExit_mono h1 (hNe0 (by decide))
      rw [ite_eq_right hw] at h1 ⊢
      refine lkCps_mono lkDecCoreSpec_mono h1 fun _ m2 h2 => ?_
      refine lkCps_mono hOccM (hOccSound w m2 _ h2) fun ⟨ho, ⟨⟩⟩ m3 ⟨h3, hHo0⟩ => ?_
      dsimp only at h3 ⊢
      by_cases h2e : ho = 2#32
      · rw [ite_eq_left h2e] at h3 ⊢; exact lkIndPosExit_mono h3 (hNe0 (by decide))
      rw [ite_eq_right h2e] at h3 ⊢
      by_cases h0e : ho = 0#32
      · rw [ite_eq_left h0e] at h3 ⊢
        have hPos : decl.IsPosField fi e :=
          lkIndCheckPositivityPure_sound (by simp [lkIndCheckPositivityPure, hHo0 h0e])
        exact lkIndPosExit_mono h3 fun _ hq => ⟨hq, fun _ => hPos⟩
      rw [ite_eq_right h0e] at h3 ⊢
      refine lkCps_mono lkObjTagSpec_mono h3 fun ⟨tag, ⟨⟩⟩ m4 h4 => ?_; dsimp only at h4 ⊢
      by_cases ht7 : tag = 7#32
      · rw [ite_eq_left ht7] at h4 ⊢
        refine lkCps_mono lkCtorGetSpec_mono h4 fun ⟨dom, ⟨⟩⟩ _ h5 =>
          lkCps_mono hOccM h5 fun ⟨dho, ⟨⟩⟩ m5 h6 => ?_
        dsimp only at h6 ⊢
        by_cases hd2 : dho = 2#32
        · rw [ite_eq_left hd2] at h6 ⊢; exact lkIndPosExit_mono h6 (hNe0 (by decide))
        rw [ite_eq_right hd2] at h6 ⊢
        by_cases hd0 : dho ≠ 0#32
        · rw [ite_eq_left hd0] at h6 ⊢; exact lkIndPosExit_mono h6 (hNe0 (by decide))
        rw [ite_eq_right hd0] at h6 ⊢
        refine lkCps_mono hMkLocM h6 fun ⟨loc, ⟨⟩⟩ m6 h7 => ?_; dsimp only at h7 ⊢
        by_cases hl0 : loc = 0#64
        · rw [ite_eq_left hl0] at h7 ⊢; exact lkIndPosExit_mono h7 (hNe0 (by decide))
        rw [ite_eq_right hl0] at h7 ⊢; rcases h7 with ⟨hR6, hG⟩
        refine ⟨hR6, lkCps_mono lkCtorGetSpec_mono hG fun ⟨bd, ⟨⟩⟩ m7 ⟨hR7, hI⟩ =>
          ⟨hR7, lkCps_mono hInstM hI fun ⟨nxt, ⟨⟩⟩ m8 h8 => ?_⟩⟩
        dsimp only at h8 ⊢
        by_cases hn0 : nxt = 0#64
        · rw [ite_eq_left hn0] at h8 ⊢
          exact lkCps_mono lkDecCoreSpec_mono h8 fun _ _ hEx =>
            lkIndPosExit_mono hEx (hNe0 (by decide))
        rw [ite_eq_right hn0] at h8 ⊢
        exact lkCps_mono lkDecCoreSpec_mono h8 fun _ _ h9 =>
          lkCps_mono lkDecCoreSpec_mono h9 fun _ m9 => ih nxt m9
      · rw [ite_eq_right ht7] at h4 ⊢
        refine lkCps_mono hValM (hValSound w m4 _ h4) fun ⟨vid, ⟨⟩⟩ m5 ⟨h5, hV⟩ => ?_
        dsimp only at h5 ⊢
        by_cases hvo : vid = 0xFFFFFFFFFFFFFFFF#64
        · rw [ite_eq_left hvo] at h5 ⊢; exact lkIndPosExit_mono h5 (hNe0 (by decide))
        rw [ite_eq_right hvo] at h5 ⊢
        by_cases hvn : vid ≠ 0xFFFFFFFFFFFFFFFE#64
        · rw [ite_eq_left hvn] at h5 ⊢
          have hPos : decl.IsPosField fi e :=
            lkIndCheckPositivityPure_sound (by simp [lkIndCheckPositivityPure, hV hvo hvn])
          exact lkIndPosExit_mono h5 fun _ hq => ⟨hq, fun _ => hPos⟩
        rw [ite_eq_right hvn] at h5 ⊢; exact lkIndPosExit_mono h5 (hNe0 (by decide))
  apply lk_ind_check_positivity_wp Γ S_whnf hWhnfM S_hasOcc hOccM S_mkLoc hMkLocM
    S_inst1 hInstM S_validApp hValM hInc hDec hTag hGet hWhnf hOcc hMkLoc hInst hVal
  rcases hSpec with ⟨rt, sH, sN, R0, hm0, hInc1⟩
  exact ⟨rt, sH, sN, R0, hm0, lkCps_mono lkIncSpec_mono hInc1 fun () _ h1 =>
    lkCps_mono lkIncSpec_mono h1 fun () m2 ⟨hR2, fuel, hLp⟩ =>
      ⟨hR2, fuel, hLoopS rt sH sN fuel t m2 hLp⟩⟩

/-! ## 2. `lk_ind_elim_only_at_zero_wp_sound` + Concrete `Mem 64` Non-Vacuity Witness -/

/-- **Honest `Func.wp` Soundness Bridge (`lk_ind_elim_only_at_zero` → `CanLargeElim`)**:
Composes `lk_ind_elim_only_at_zero_wp` with `lkIndElimOnlyAtZeroPure_sound` over an arbitrary
postcondition `Q`, proving `rc = 0#32 → decl.CanLargeElim` across all 3 large-elim paths. -/
theorem lk_ind_elim_only_at_zero_wp_sound (Γ : Env)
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
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hNormZ : Γ.Has "lk_level_normalizes_to_zero" lkLevelNormalizesToZeroSpec)
    (hMkLoc : Γ.Has "lk_ind_mk_local_decl_for" S_mkLoc)
    (hEnsTy : Γ.Has "lk_ind_tc_ensure_type" S_ensTy)
    (hPushB : Γ.Has "lk_ind_objvec_push_borrowed" S_pushB)
    (hInst : Γ.Has "lk_expr_instantiate1" S_inst1)
    (hGetApp : Γ.Has "lk_ind_get_app_args" S_getApp) (hEqv : Γ.Has "lk_expr_eqv" S_eqv)
    {decl : VInductDecl} {st : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    {EqvRel : BitVec 64 → BitVec 64 → Prop}
    {isNotZ : BitVec 32} {indSz : BitVec 64} {R0 : Mem 64 → Prop}
    (hEqvSound : ∀ rt pool arg r m0 Q0, S_eqv (rt, pool, arg, r, ()) m0 Q0 (fun _ _ _ _ => False) →
      S_eqv (rt, pool, arg, r, ()) m0
        (fun (eq, ()) m1 => Q0 (eq, ()) m1 ∧ (eq = 1#32 → EqvRel arg r))
        (fun _ _ _ _ => False))
    (hMem : (cell (t := i32) (st + 120#64) isNotZ ⋆ cell64 (st + 176#64) indSz ⋆ R0) m)
    (hNotZ : isNotZ ≠ 0#32 → vLevelIsNeverZeroBool decl.level = true)
    (hTypesLen : indSz.toNat = decl.types.length) (hNonEmpty : decl.types ≠ [])
    (hBody :
      if isNotZ ≠ 0#32 then Q (0#32, ()) m
      else if (1#64 : BitVec 64).ult indSz = true then Q (1#32, ()) m
      else
        ∃ (indData it0 : BitVec 64) (R1 : Mem 64 → Prop),
          (cell64 (st + 168#64) indData ⋆ cell64 indData it0 ⋆ R1) m ∧
          lkCps (lkFieldGetSpec 2) (it0, ()) (fun (ctors, ()) =>
          lkCps lkListLenSpec (ctors, ()) (fun (nCt, ()) m1 =>
            (∀ it, decl.types = [it] → nCt.toNat = it.ctors.length) ∧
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
                          (fun curT m4 =>
                            (∃ R5, (cell64 st rt ⋆ R5) m4) ∧
                            lkCps lkIndObjVecNewSpec (rt, ()) (fun (rargsV, ()) m5 =>
                              if rargsV = 0#64 then
                                lkElimExit1 rt (st + 48#64) savedHd savedNum chkV curT 2#32 Q m5
                              else
                                (∃ R6, (cell64 st rt ⋆ R6) m5) ∧
                                lkCps S_getApp (rt, curT, rargsV, ()) (fun (hd, ()) m6 =>
                                  if hd = 0#64 then
                                    lkElimExit2 rt (st + 48#64) savedHd savedNum
                                      rargsV chkV curT 2#32 Q m6
                                  else
                                    ∃ pool chkD chkSz chkC raD raSz raC chkXs raXs,
                                      chkXs.length = chkSz.toNat ∧ chkSz.toNat * 8 < 2 ^ 64 ∧
                                      raXs.length = raSz.toNat ∧ raSz.toNat * 8 < 2 ^ 64 ∧
                                      (∀ it c, decl.types = [it] → it.ctors = [c] →
                                        (∀ arg ∈ chkXs, ∃ r ∈ raXs, EqvRel arg r) →
                                        (List.range c.fields.length).all (fun i =>
                                          vLevelIsAlwaysZeroBool (c.fieldSorts.getD i .zero) ||
                                          c.indices.contains
                                            (.bvar (c.fields.length - 1 - i))) = true) ∧
                                      lkElimOuterScan S_eqv rt pool raXs
                                        (fun m' => ∃ Rk, (cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
                                          lkIndObjVecMem chkV chkD chkSz chkC ⋆
                                          lkU64Array chkD chkXs ⋆
                                          lkIndObjVecMem rargsV raD raSz raC ⋆
                                          lkU64Array raD raXs ⋆ Rk) m')
                                        chkXs m6 fun rc m7 =>
                                          lkElimExit2 rt (st + 48#64) savedHd savedNum
                                            rargsV chkV curT rc Q m7) m5) m4)) m2)))) m1)) m) :
    Func.wp Γ lk_ind_elim_only_at_zero.body (st, ()) m
      (fun (rc, ()) m' => Q (rc, ()) m' ∧ (rc = 0#32 → decl.CanLargeElim))
      (fun _ _ _ _ => False) := by
  let Q' : Post [i32] := fun (rc, ()) m' => Q (rc, ()) m' ∧ (rc = 0#32 → decl.CanLargeElim)
  have hNe0 : ∀ {rc : BitVec 32}, rc ≠ 0#32 → ∀ m', Q (rc, ()) m' → Q' (rc, ()) m' :=
    fun hne _ hq => ⟨hq, fun h => absurd h hne⟩
  have hEx1 : ∀ rt l sH sN cV cT rc m', rc ≠ 0#32 →
      lkElimExit1 rt l sH sN cV cT rc Q m' → lkElimExit1 rt l sH sN cV cT rc Q' m' :=
    fun _ _ _ _ _ _ _ _ hne h =>
      lkScopedObjVecDtor_mono h fun _ hx => lkIndPosExit_mono hx (hNe0 hne)
  have hPeelM : ∀ rt sH sN cV fuel cT i m' Qd1 Qd2,
      (∀ t m'', Qd1 t m'' → Qd2 t m'') →
      lkElimPeelLoop S_mkLoc S_ensTy S_pushB S_inst1 st rt sH sN cV fuel cT i m' Q Qd1 →
      lkElimPeelLoop S_mkLoc S_ensTy S_pushB S_inst1 st rt sH sN cV fuel cT i m' Q' Qd2 := by
    intro rt sH sN cV fuel; induction fuel with
    | zero =>
      intro cT i m' Qd1 Qd2 hqd h
      exact lkCps_mono lkObjTagSpec_mono h fun ⟨t, ⟨⟩⟩ m1 ⟨hne, hq⟩ => ⟨hne, hqd cT m1 hq⟩
    | succ f ih =>
      intro cT i m' Qd1 Qd2 hqd h
      refine lkCps_mono lkObjTagSpec_mono h fun ⟨t, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
      by_cases hne : t ≠ 7#32; · rw [ite_eq_left hne] at h1 ⊢; exact hqd cT m1 h1
      rw [ite_eq_right hne] at h1 ⊢
      refine lkCps_mono hMkLocM h1 fun ⟨fv, ⟨⟩⟩ m2 h2 => ?_; dsimp only at h2 ⊢
      by_cases hfv : fv = 0#64
      · rw [ite_eq_left hfv] at h2 ⊢; exact hEx1 _ _ _ _ _ _ _ _ (by decide) h2
      rw [ite_eq_right hfv] at h2 ⊢; rcases h2 with ⟨np, R2, hm2, hb⟩
      have hAF : ∀ m3, lkElimAfterField S_inst1 st rt sH sN cV cT fv Q
          (fun nxt m6 => lkElimPeelLoop S_mkLoc S_ensTy S_pushB S_inst1
            st rt sH sN cV f nxt (i + 1#64) m6 Q Qd1) m3 →
          lkElimAfterField S_inst1 st rt sH sN cV cT fv Q'
          (fun nxt m6 => lkElimPeelLoop S_mkLoc S_ensTy S_pushB S_inst1
            st rt sH sN cV f nxt (i + 1#64) m6 Q' Qd2) m3 := by
        intro m3 ⟨hR3, hG⟩
        refine ⟨hR3, lkCps_mono lkCtorGetSpec_mono hG fun ⟨bd, ⟨⟩⟩ m4 ⟨hR4, hI⟩ =>
          ⟨hR4, lkCps_mono hInstM hI fun ⟨nxt, ⟨⟩⟩ m5 h5 => ?_⟩⟩
        dsimp only at h5 ⊢
        by_cases hn0 : nxt = 0#64
        · rw [ite_eq_left hn0] at h5 ⊢
          exact lkCps_mono lkDecCoreSpec_mono h5 fun _ _ hx => hEx1 _ _ _ _ _ _ _ _ (by decide) hx
        rw [ite_eq_right hn0] at h5 ⊢
        exact lkCps_mono lkDecCoreSpec_mono h5 fun _ _ h6 =>
          lkCps_mono lkDecCoreSpec_mono h6 fun _ m6 => ih nxt (i + 1#64) m6 Qd1 Qd2 hqd
      refine ⟨np, R2, hm2, ?_⟩
      by_cases hge : i.ult np = false
      · rw [ite_eq_left hge] at hb ⊢
        refine lkCps_mono lkCtorGetSpec_mono hb fun ⟨dom, ⟨⟩⟩ _ hE =>
          lkCps_mono hEnsM hE fun ⟨s, ⟨⟩⟩ m3 hs => ?_; dsimp only at hs ⊢
        by_cases hs0 : s = 0#64
        · rw [ite_eq_left hs0] at hs ⊢
          exact lkCps_mono lkDecCoreSpec_mono hs fun _ _ hx => hEx1 _ _ _ _ _ _ _ _ (by decide) hx
        rw [ite_eq_right hs0] at hs ⊢; rcases hs with ⟨hR3, hG⟩
        refine ⟨hR3, lkCps_mono lkCtorGetSpec_mono hG fun ⟨sl, ⟨⟩⟩ m4 ⟨hR4, hN⟩ =>
          ⟨hR4, lkCps_mono lkLevelNormalizesToZeroSpec_mono2 hN fun ⟨nz, ⟨⟩⟩ m5 ⟨hR5, hD⟩ =>
            ⟨hR5, lkCps_mono lkDecCoreSpec_mono hD fun _ m6 h6 => ?_⟩⟩⟩
        by_cases hnz2 : nz = 2#32
        · rw [ite_eq_left hnz2] at h6 ⊢
          exact lkCps_mono lkDecCoreSpec_mono h6 fun _ _ hx => hEx1 _ _ _ _ _ _ _ _ (by decide) hx
        rw [ite_eq_right hnz2] at h6 ⊢
        by_cases hnz0 : nz = 0#32
        · rw [ite_eq_left hnz0] at h6 ⊢; rcases h6 with ⟨hR6, hP⟩
          refine ⟨hR6, lkCps_mono hPushM hP fun ⟨ok, ⟨⟩⟩ m7 h7 => ?_⟩; dsimp only at h7 ⊢
          by_cases hok : ok = 0#32
          · rw [ite_eq_left hok] at h7 ⊢
            exact lkCps_mono lkDecCoreSpec_mono h7 fun _ _ hx =>
              hEx1 _ _ _ _ _ _ _ _ (by decide) hx
          rw [ite_eq_right hok] at h7 ⊢; exact hAF m7 h7
        rw [ite_eq_right hnz0] at h6 ⊢; exact hAF m6 h6
      · rw [ite_eq_right hge] at hb ⊢; exact hAF m2 hb
  apply lk_ind_elim_only_at_zero_wp Γ S_mkLoc hMkLocM S_ensTy hEnsM S_pushB hPushM
    S_inst1 hInstM S_getApp hAppM S_eqv hEqvM
    hCtors hLen hInc hDec hGet hCtorTy hOvNew hTag hFree hNormZ
    hMkLoc hEnsTy hPushB hInst hGetApp hEqv
  refine ⟨isNotZ, indSz, R0, hMem, ?_⟩
  by_cases hnz : isNotZ ≠ 0#32
  · rw [ite_eq_left hnz] at hBody ⊢
    exact ⟨hBody, fun _ =>
      lkIndElimOnlyAtZeroPure_sound (by simp [lkIndElimOnlyAtZeroPure, hNotZ hnz])⟩
  rw [ite_eq_right hnz] at hBody ⊢
  by_cases hsz : (1#64 : BitVec 64).ult indSz = true
  · rw [ite_eq_left hsz] at hBody ⊢; exact hNe0 (by decide) m hBody
  rw [ite_eq_right hsz] at hBody ⊢
  have hTypes1 : ∃ it, decl.types = [it] := by
    have hle1 : indSz.toNat ≤ 1 := by
      have hf : (1#64 : BitVec 64).ult indSz = false := Bool.eq_false_iff.mpr hsz
      simp [BitVec.ult] at hf; exact hf
    cases hts : decl.types with
    | nil => exact absurd hts hNonEmpty
    | cons it rest =>
      cases rest with
      | nil => exact ⟨it, rfl⟩
      | cons _ _ => rw [hts] at hTypesLen; simp at hTypesLen; omega
  rcases hTypes1 with ⟨it, hTypesEq⟩
  rcases hBody with ⟨indData, it0, R1, hm1, hCtS⟩
  refine ⟨indData, it0, R1, hm1, lkCps_mono (lkFieldGetSpec_mono 2) hCtS fun ⟨ctors, ⟨⟩⟩ _ h1 =>
    lkCps_mono lkListLenSpec_mono h1 fun ⟨nCt, ⟨⟩⟩ m1 ⟨hCtLen, h2⟩ => ?_⟩
  dsimp only at h2 ⊢
  by_cases hgt1 : (1#64 : BitVec 64).ult nCt = true
  · rw [ite_eq_left hgt1] at h2 ⊢; exact hNe0 (by decide) m1 h2
  rw [ite_eq_right hgt1] at h2 ⊢
  have hCtLen' : nCt.toNat = it.ctors.length := hCtLen it hTypesEq
  by_cases hnc0 : nCt = 0#64
  · rw [ite_eq_left hnc0] at h2 ⊢
    have hNil : it.ctors = [] := by
      subst hnc0
      cases hc : it.ctors with | nil => rfl | cons _ _ => rw [hc] at hCtLen'; simp at hCtLen'
    have hCan : decl.CanLargeElim := lkIndElimOnlyAtZeroPure_sound (by
      unfold lkIndElimOnlyAtZeroPure; cases vLevelIsNeverZeroBool decl.level <;>
        simp [hTypesEq, hNil])
    exact ⟨h2, fun _ => hCan⟩
  rw [ite_eq_right hnc0] at h2 ⊢
  have hCtors1 : ∃ c, it.ctors = [c] := by
    have hle1 : nCt.toNat ≤ 1 := by
      have hf : (1#64 : BitVec 64).ult nCt = false := Bool.eq_false_iff.mpr hgt1
      simp [BitVec.ult] at hf; exact hf
    have hne0 : nCt.toNat ≠ 0 := fun hz => hnc0 (BitVec.eq_of_toNat_eq hz)
    cases hc : it.ctors with
    | nil => rw [hc] at hCtLen'; simp at hCtLen'; omega
    | cons c rest =>
      cases rest with
      | nil => exact ⟨c, rfl⟩
      | cons _ _ => rw [hc] at hCtLen'; simp at hCtLen'; omega
  rcases hCtors1 with ⟨c, hCtorsEq⟩
  rcases h2 with ⟨rt, sH, sN, R2, hm2, hInc1⟩
  refine ⟨rt, sH, sN, R2, hm2, lkCps_mono lkIncSpec_mono hInc1 fun () _ h3 =>
    lkCps_mono lkCtorGetSpec_mono h3 fun ⟨c0, ⟨⟩⟩ _ h4 =>
    lkCps_mono (lkFieldGetSpec_mono 1) h4 fun ⟨t0, ⟨⟩⟩ _ h5 =>
    lkCps_mono lkIncSpec_mono h5 fun () m2 ⟨hR3, hNew⟩ =>
    ⟨hR3, lkCps_mono lkIndObjVecNewSpec_mono2 hNew fun ⟨chkV, ⟨⟩⟩ m3 h6 => ?_⟩⟩
  dsimp only at h6 ⊢
  by_cases hchk0 : chkV = 0#64
  · rw [ite_eq_left hchk0] at h6 ⊢; exact lkIndPosExit_mono h6 (hNe0 (by decide))
  rw [ite_eq_right hchk0] at h6 ⊢; rcases h6 with ⟨hR4, fuel, hLp⟩
  have hInSound : ∀ pool arg K rs m' (Fa Fb : BitVec 32 → Mem 64 → Prop) (Oa Ob : Mem 64 → Prop),
      (∀ f m'', Fa f m'' → (f ≠ 0#32 → ∃ r ∈ rs, EqvRel arg r) → Fb f m'') →
      (∀ m'', Oa m'' → Ob m'') →
      lkElimInnerScan S_eqv rt pool arg K rs m' Fa Oa →
      lkElimInnerScan S_eqv rt pool arg K rs m' Fb Ob := by
    intro pool arg K rs; induction rs with
    | nil => intro _ _ _ _ _ hf _ ⟨hk, hq⟩; exact ⟨hk, hf _ _ hq (fun h => absurd rfl h)⟩
    | cons r rest ih =>
      intro m' Fa Fb Oa Ob hf ho ⟨hk, hs⟩
      refine ⟨hk, lkCps_mono hEqvM (hEqvSound rt pool arg r m' _ hs) fun ⟨eq, ⟨⟩⟩ m1 ⟨h1, hR⟩ => ?_⟩
      dsimp only at h1 ⊢
      by_cases h2e : eq = 2#32; · rw [ite_eq_left h2e] at h1 ⊢; exact ho _ h1
      rw [ite_eq_right h2e] at h1 ⊢
      by_cases h1e : eq = 1#32
      · rw [ite_eq_left h1e] at h1 ⊢
        exact hf _ _ h1 (fun _ => ⟨r, List.mem_cons_self, hR h1e⟩)
      rw [ite_eq_right h1e] at h1 ⊢
      exact ih _ _ _ _ _ (fun f m'' hfa hw => hf f m'' hfa fun hne =>
        let ⟨r', hr', he⟩ := hw hne; ⟨r', List.mem_cons_of_mem r hr', he⟩) ho h1
  have hOutSound : ∀ pool raXs K cs m6 (Qa Qb : BitVec 32 → Mem 64 → Prop),
      (∀ rc m', Qa rc m' → (rc = 0#32 → ∀ arg ∈ cs, ∃ r ∈ raXs, EqvRel arg r) → Qb rc m') →
      lkElimOuterScan S_eqv rt pool raXs K cs m6 Qa →
      lkElimOuterScan S_eqv rt pool raXs K cs m6 Qb := by
    intro pool raXs K cs; induction cs with
    | nil => intro _ _ _ hi ⟨hk, hq⟩; exact ⟨hk, hi _ _ hq (fun _ _ hm => by cases hm)⟩
    | cons arg rest ih =>
      intro m6 Qa Qb hi ⟨hk, hIn⟩
      refine ⟨hk, hInSound pool arg K raXs m6 _ _ _ _ (fun f m1 h1 hWit => ?_)
        (fun mO hO => hi 2#32 mO hO (fun h => absurd h (by decide))) hIn⟩
      by_cases hf0 : f = 0#32
      · rw [ite_eq_left hf0] at h1 ⊢; exact hi 1#32 m1 h1 (fun h => absurd h (by decide))
      rw [ite_eq_right hf0] at h1 ⊢
      exact ih m1 Qa Qb (fun rc m' hq hRest => hi rc m' hq fun hrc0 a ha => by
        rcases List.mem_cons.mp ha with rfl | hr
        · exact hWit hf0
        · exact hRest hrc0 a hr) h1
  refine ⟨hR4, fuel, hPeelM rt sH sN chkV fuel t0 0#64 m3 _ _ (fun curT m4 ⟨hR5, hRa⟩ =>
    ⟨hR5, lkCps_mono lkIndObjVecNewSpec_mono2 hRa fun ⟨rargsV, ⟨⟩⟩ m5 h5 => ?_⟩) hLp⟩
  dsimp only at h5 ⊢
  by_cases hra : rargsV = 0#64
  · rw [ite_eq_left hra] at h5 ⊢; exact hEx1 _ _ _ _ _ _ _ _ (by decide) h5
  rw [ite_eq_right hra] at h5 ⊢; rcases h5 with ⟨hR6, hGA⟩
  refine ⟨hR6, lkCps_mono hAppM hGA fun ⟨hd, ⟨⟩⟩ m6 h6 => ?_⟩; dsimp only at h6 ⊢
  by_cases hhd : hd = 0#64
  · rw [ite_eq_left hhd] at h6 ⊢
    exact lkScopedObjVecDtor_mono h6 fun _ h1 => hEx1 _ _ _ _ _ _ _ _ (by decide) h1
  rw [ite_eq_right hhd] at h6 ⊢
  rcases h6 with ⟨pool, cD, cS, cC, rD, rS, rC, cX, rX, h1, h2', h3, h4, hAllEqv, hOut⟩
  refine ⟨pool, cD, cS, cC, rD, rS, rC, cX, rX, h1, h2', h3, h4,
    hOutSound pool rX _ cX m6 _ _ (fun rc m7 hEx hAll =>
      lkScopedObjVecDtor_mono hEx fun _ h1' =>
      lkScopedObjVecDtor_mono h1' fun _ h2'' =>
      lkIndPosExit_mono h2'' fun m8 hq => ⟨hq, fun hrc0 =>
        lkIndElimOnlyAtZeroPure_sound (by
          unfold lkIndElimOnlyAtZeroPure
          cases hvz : vLevelIsNeverZeroBool decl.level with
          | true => rfl
          | false =>
            rw [hTypesEq]; dsimp only; rw [hCtorsEq]; dsimp only
            rw [hAllEqv it c hTypesEq hCtorsEq (hAll hrc0)]; rfl)⟩) hOut⟩

/-- Concrete finite `Mem 64` non-vacuity witness for `lk_ind_elim_only_at_zero_wp_sound`:
executes `lk_ind_elim_only_at_zero(0x5000)` on `vRoseTreeAuxDecl` (`m_is_not_zero = 1`) and
derives `rc = 0#32 ∧ vRoseTreeAuxDecl.CanLargeElim`! -/
theorem nv_lk_ind_elim_only_at_zero_sound :
    let st : BitVec 64 := 0x5000#64
    let m0 : Mem 64 :=
      (Int.toBytes 4 (1#32 : BitVec 32).toInt ++ List.replicate 52 0 ++
       Int.toBytes 8 (2#64 : BitVec 64).toInt).At (st + 120#64)
    ∀ (Γ : Env),
      (∃ S : Spec [i64, i64] [i64], SpecMono S ∧ Γ.Has "lk_ind_mk_local_decl_for" S) →
      (∃ S : Spec [i64, i64] [i64], SpecMono S ∧ Γ.Has "lk_ind_tc_ensure_type" S) →
      (∃ S : Spec [i64, i64, i64] [i32], SpecMono S ∧ Γ.Has "lk_ind_objvec_push_borrowed" S) →
      (∃ S : Spec [i64, i64, i64] [i64], SpecMono S ∧ Γ.Has "lk_expr_instantiate1" S) →
      (∃ S : Spec [i64, i64, i64] [i64], SpecMono S ∧ Γ.Has "lk_ind_get_app_args" S) →
      (∃ S : Spec [i64, i64, i64, i64] [i32], SpecMono S ∧ Γ.Has "lk_expr_eqv" S) →
      Γ.Has "lk_indtype_ctors" (lkFieldGetSpec 2) → Γ.Has "lk_list_len" lkListLenSpec →
      Γ.Has "lk_inc" lkIncSpec → Γ.Has "lk_dec" lkDecCoreSpec →
      Γ.Has "lk_ctor_get" lkCtorGetSpec → Γ.Has "lk_ctor_decl_type" (lkFieldGetSpec 1) →
      Γ.Has "lk_ind_objvec_new" lkIndObjVecNewSpec → Γ.Has "lk_obj_tag" lkObjTagSpec →
      Γ.Has "c0_mheap_free" c0MheapFreeSpec →
      Γ.Has "lk_level_normalizes_to_zero" lkLevelNormalizesToZeroSpec →
      Func.wp Γ lk_ind_elim_only_at_zero.body (st, ()) m0
        (fun (rc, ()) m' => (rc = 0#32 ∧ m' = m0) ∧ (rc = 0#32 → vRoseTreeAuxDecl.CanLargeElim))
        (fun _ _ _ _ => False) := by
  dsimp only; intro Γ ⟨S1, m1, h1⟩ ⟨S2, m2, h2⟩ ⟨S3, m3, h3⟩ ⟨S4, m4, h4⟩ ⟨S5, m5, h5⟩
    ⟨S6, m6, h6⟩ hc hl hi hd hg ht hn ho hf hnz
  let st : BitVec 64 := 0x5000#64
  let b0 := Int.toBytes 4 (1#32 : BitVec 32).toInt
  let pad := List.replicate 52 (0 : UInt8)
  let b1 := Int.toBytes 8 (2#64 : BitVec 64).toInt
  have hm0 : (cell (t := i32) (st + 120#64) 1#32 ⋆ cell64 (st + 176#64) 2#64 ⋆
      Eq (pad.At (st + 124#64))) ((b0 ++ pad ++ b1).At (st + 120#64)) := by
    have l0 : b0.length = 4 := Int.toBytes_length 4 _
    have lp : pad.length = 52 := List.length_replicate
    have l1 : b1.length = 8 := Int.toBytes_length 8 _
    have h0 : Eq ((b0 ++ (pad ++ b1)).At (st + 120#64)) ((b0 ++ pad ++ b1).At (st + 120#64)) := by
      simp [List.append_assoc]
    rw [eq_append_At (st + 120#64) b0 (pad ++ b1) (by simp [l0, lp, l1]), l0,
      show st + 120#64 + BitVec.ofNat 64 4 = st + 124#64 from rfl] at h0
    rw [eq_append_At (st + 124#64) pad b1 (by simp [lp, l1]), lp,
      show st + 124#64 + BitVec.ofNat 64 52 = st + 176#64 from rfl] at h0
    have h1' : (cell (t := i32) (st + 120#64) 1#32 ⋆
        (Eq (pad.At (st + 124#64)) ⋆ cell64 (st + 176#64) 2#64))
        ((b0 ++ pad ++ b1).At (st + 120#64)) := h0
    fperm h1'
  exact lk_ind_elim_only_at_zero_wp_sound Γ S1 m1 S2 m2 S3 m3 S4 m4 S5 m5 S6 m6
    hc hl hi hd hg ht hn ho hf hnz h1 h2 h3 h4 h5 h6
    (decl := vRoseTreeAuxDecl)
    (Q := fun (rc, ()) m' => rc = 0#32 ∧ m' = (b0 ++ pad ++ b1).At (st + 120#64))
    (EqvRel := fun _ _ => True)
    (fun _ _ _ _ _ _ hs => lkCps_mono m6 hs fun _ _ hq => ⟨hq, fun _ => trivial⟩)
    hm0 (fun _ => rfl) rfl (by decide)
    (by rw [ite_eq_left (by decide)]; exact ⟨rfl, rfl⟩)

/-! ## 3. `lk_ind_check_no_nested_aux_wp_sound` (Direct DAG-Memoization `Func.wp` Bridge) -/

/-- Synchronized post-cache helper for `lkNestedFindSync`. -/
@[expose] def lkNestedAfterCacheSync (S_psetDest : Spec [i64, i64] [])
    (rt pool pfx ps cur off : BitVec 64) (tag : BitVec 32)
    (cap stk top1 : BitVec 64) (slots : List (BitVec 64 × BitVec 64))
    (curE : LkExpr) (offN : Nat) (Q : Post [i32])
    (Kleaf : BitVec 64 → BitVec 64 → BitVec 64 → List (BitVec 64 × BitVec 64) → Mem 64 → Prop)
    (Kpush : BitVec 64 → BitVec 64 → BitVec 64 → List (BitVec 64 × BitVec 64) → Mem 64 → Prop)
    (m2 : Mem 64) : Prop :=
  let exitWith (s fnd : BitVec 64) (oom : BitVec 32) (m' : Mem 64) :=
    lkNestedLoopExit S_psetDest rt pfx ps s fnd oom Q m'
  lkNestedPredCps pool pfx cur (fun hit m3 =>
    if hit then cur ≠ 0#64 ∧ cur ≠ 2#64 ∧ exitWith stk cur 0#32 m3
    else
      lkExprNestedHitHere curE = false ∧
      if tag.ule 4#32 = true ∨ tag = 9#32 then
        lkExprFindChildFrames offN curE = [] ∧ Kleaf cap stk top1 slots m3
      else if cap.ult (top1 + 3#64) = true then
        let ncap := (cap <<< (1 : Nat)) + 3#64
        if ncap.ule cap = true ∨ (0x01000000#64 : BitVec 64).ult ncap = true then
          exitWith stk 0#64 1#32 m3
        else
          lkCps c0MheapReallocSpec (rt, stk, ncap <<< (4 : Nat), ()) (fun (np, ()) m4 =>
            if np = 0#64 then exitWith stk 0#64 1#32 m4
            else ∃ slots', lkNestedPushChildren cur off tag ncap np top1 slots'
              (Kpush ncap np) m4) m3
      else lkNestedPushChildren cur off tag cap stk top1 slots (Kpush cap stk) m3) m2

/-- Pure-to-C0 worklist synchronization invariant for `lk_ind_check_no_nested_aux`. -/
@[expose] def lkNestedFindSync (S_psetIns : Spec [i64, i64, i64, i64] [i32])
    (S_psetDest : Spec [i64, i64] []) (rt pool pfx ps : BitVec 64) :
    Nat → List (LkExpr × Nat) → List (LkExpr × Nat) →
    BitVec 64 → BitVec 64 → BitVec 64 → List (BitVec 64 × BitVec 64) →
    Mem 64 → Post [i32] → Prop
  | fuel, seen, pStk, cap, stk, top, slots, m, Q =>
    let exitWith (s fnd : BitVec 64) (oom : BitVec 32) (m' : Mem 64) :=
      lkNestedLoopExit S_psetDest rt pfx ps s fnd oom Q m'
    if top = 0#64 then pStk = [] ∧ exitWith stk 0#64 0#32 m
    else
      match fuel, pStk with
      | 0, _ | _, [] => False
      | fuel' + 1, (curE, offN) :: rest =>
        let top1 := top - 1#64
        top.toNat ≤ cap.toNat ∧ cap.toNat ≤ 0x01000000 ∧ slots.length = cap.toNat ∧
        (∃ R, (lkPair64Arr stk slots ⋆ R) m) ∧
        let cur := (slots.getD top1.toNat (0#64, 0#64)).1
        let off := (slots.getD top1.toNat (0#64, 0#64)).2
        let Knext (seen' pStk' : List (LkExpr × Nat)) c s t sl m' :=
          lkNestedFindSync S_psetIns S_psetDest rt pool pfx ps fuel' seen' pStk' c s t sl m' Q
        lkCps lkObjTagSpec (cur, ()) (fun (tag, ()) m1 =>
          if tag = 4#32 ∨ tag = 0#32 ∨ tag = 3#32 then
            lkNestedPredCps pool pfx cur (fun hit m2 =>
              if hit then cur ≠ 0#64 ∧ cur ≠ 2#64 ∧ exitWith stk cur 0#32 m2
              else lkExprNestedHitHere curE = false ∧ lkExprFindChildFrames offN curE = [] ∧
                Knext seen rest cap stk top1 slots m2) m1
          else
            let afterC := lkNestedAfterCacheSync S_psetDest rt pool pfx ps cur off tag cap stk
              top1 slots curE offN Q (Knext seen rest)
              (Knext ((curE, offN) :: seen) (lkExprFindChildFrames offN curE ++ rest))
            lkCps lkIsLikelyUnsharedSpec (cur, ()) (fun (unsh, ()) m2 =>
              if unsh = 0#32 then
                lkCps S_psetIns (rt, ps, cur, off, ()) (fun (ins, ()) m3 =>
                  if ins = 2#32 then exitWith stk 0#64 1#32 m3
                  else if ins = 0#32 then
                    (curE, offN) ∈ seen ∧ Knext seen rest cap stk top1 slots m3
                  else afterC m3) m2
              else afterC m2) m1) m

end

private theorem lkNestedPredCps_monoS {pool pfx cur : BitVec 64} {F1 F2 : Bool → Mem 64 → Prop}
    {m0 : Mem 64} (hi : ∀ b m', F1 b m' → F2 b m') (h : lkNestedPredCps pool pfx cur F1 m0) :
    lkNestedPredCps pool pfx cur F2 m0 := by
  refine lkCps_mono lkObjTagSpec_mono h fun ⟨t, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
  by_cases ht : t = 4#32 ∨ t = 11#32
  · rw [ite_eq_left ht] at h1 ⊢
    exact lkCps_mono lkCtorGetSpec_mono h1 fun ⟨nm, ⟨⟩⟩ _ h2 =>
      lkCps_mono (fun _ _ _ _ _ _ ⟨Na, np, nn, hc, hd, hp, hn, hq⟩ f =>
        ⟨Na, np, nn, hc, hd, hp, hn, f _ _ hq⟩) h2 fun ⟨r, ⟨⟩⟩ m2 => hi _ m2
  · rw [ite_eq_right ht] at h1 ⊢; exact hi false m1 h1

private theorem lkIsLikelyUnsharedSpec_monoS : SpecMono lkIsLikelyUnsharedSpec := by
  rintro ⟨o, ⟨⟩⟩ m Q1 Q2 _ _ h f; dsimp only [lkIsLikelyUnsharedSpec] at h ⊢
  by_cases hs : isTaggedScalar o = true
  · rw [ite_eq_left hs] at h ⊢; exact f _ _ h
  · rw [ite_eq_right hs] at h ⊢; rcases h with ⟨hdr, R, hm, hq⟩; exact ⟨hdr, R, hm, f _ _ hq⟩

private theorem lkNestedPushChildren_monoS {cur off : BitVec 64} {tag : BitVec 32}
    {c' s' t1 : BitVec 64} {sl' : List (BitVec 64 × BitVec 64)}
    {K1 K2 : BitVec 64 → List (BitVec 64 × BitVec 64) → Mem 64 → Prop} {m0 : Mem 64}
    (hi : ∀ nt sl m', K1 nt sl m' → K2 nt sl m')
    (h : lkNestedPushChildren cur off tag c' s' t1 sl' K1 m0) :
    lkNestedPushChildren cur off tag c' s' t1 sl' K2 m0 := by
  rcases h with ⟨h1, h2, h3, h4, hb⟩; refine ⟨h1, h2, h3, h4, ?_⟩
  by_cases h10 : tag = 10#32
  · rw [ite_eq_left h10] at hb ⊢
    exact lkCps_mono lkCtorGetSpec_mono hb fun ⟨c1, ⟨⟩⟩ _ ⟨R, hm, hk⟩ =>
      ⟨R, hm, fun _ hm' => hi _ _ _ (hk _ hm')⟩
  rw [ite_eq_right h10] at hb ⊢
  by_cases h11 : tag = 11#32
  · rw [ite_eq_left h11] at hb ⊢
    exact lkCps_mono lkCtorGetSpec_mono hb fun ⟨c2, ⟨⟩⟩ _ ⟨R, hm, hk⟩ =>
      ⟨R, hm, fun _ hm' => hi _ _ _ (hk _ hm')⟩
  rw [ite_eq_right h11] at hb ⊢
  by_cases h5 : tag = 5#32
  · rw [ite_eq_left h5] at hb ⊢
    exact lkCps_mono lkCtorGetSpec_mono hb fun ⟨c1, ⟨⟩⟩ _ ⟨R, hm, hk⟩ =>
      ⟨R, hm, fun _ hm' => lkCps_mono lkCtorGetSpec_mono (hk _ hm') fun ⟨c0, ⟨⟩⟩ _ ⟨R2, hm2, hk2⟩ =>
        ⟨R2, hm2, fun _ hm3 => hi _ _ _ (hk2 _ hm3)⟩⟩
  rw [ite_eq_right h5] at hb ⊢
  by_cases h67 : tag = 6#32 ∨ tag = 7#32
  · rw [ite_eq_left h67] at hb ⊢
    exact lkCps_mono lkCtorGetSpec_mono hb fun ⟨c2, ⟨⟩⟩ _ ⟨R, hm, hk⟩ =>
      ⟨R, hm, fun _ hm' => lkCps_mono lkCtorGetSpec_mono (hk _ hm') fun ⟨c1, ⟨⟩⟩ _ ⟨R2, hm2, hk2⟩ =>
        ⟨R2, hm2, fun _ hm3 => hi _ _ _ (hk2 _ hm3)⟩⟩
  rw [ite_eq_right h67] at hb ⊢
  by_cases h8 : tag = 8#32
  · rw [ite_eq_left h8] at hb ⊢
    exact lkCps_mono lkCtorGetSpec_mono hb fun ⟨c3, ⟨⟩⟩ _ ⟨R, hm, hk⟩ =>
      ⟨R, hm, fun _ hm' => lkCps_mono lkCtorGetSpec_mono (hk _ hm') fun ⟨c2, ⟨⟩⟩ _ ⟨R2, hm2, hk2⟩ =>
        ⟨R2, hm2, fun _ hm3 => lkCps_mono lkCtorGetSpec_mono (hk2 _ hm3)
          fun ⟨c1, ⟨⟩⟩ _ ⟨R3, hm4, hk3⟩ => ⟨R3, hm4, fun _ hm5 => hi _ _ _ (hk3 _ hm5)⟩⟩⟩
  rw [ite_eq_right h8] at hb ⊢; exact hi _ _ _ hb

private theorem lkExpr_hasNested_decompS (ex : LkExpr) (off : Nat) :
    lkExprHasNestedAux ex = true →
    lkExprNestedHitHere ex = true ∨
      ∃ q ∈ lkExprFindChildFrames off ex,
        lkExprHasNestedAux q.1 = true ∧ lkExprNodeSize q.1 < lkExprNodeSize ex := by
  intro h; cases ex with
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
  | mdata _ ex' =>
    right; exact ⟨(ex', off), by simp [lkExprFindChildFrames], h, by simp [lkExprNodeSize]⟩
  | proj s _ ex' =>
    simp only [lkExprHasNestedAux, Bool.or_eq_true] at h
    rcases h with hs | he'
    · left; exact hs
    · right; exact ⟨(ex', off), by simp [lkExprFindChildFrames], he', by simp [lkExprNodeSize]⟩

private theorem lkNestedFindSync_to_loopS {S_psetIns : Spec [i64, i64, i64, i64] [i32]}
    {S_psetDest : Spec [i64, i64] []} (hInsM : SpecMono S_psetIns) (hDestM : SpecMono S_psetDest)
    {rt pool pfx ps : BitVec 64} {e : LkExpr} {Q : Post [i32]} :
    ∀ fuel seen pStk cap stk top slots m0,
      (∀ p ∈ seen, lkExprHasNestedAux p.1 = true →
        ∃ q ∈ pStk, lkExprHasNestedAux q.1 = true ∧ lkExprNodeSize q.1 < lkExprNodeSize p.1) →
      (lkExprHasNestedAux e = true → ∃ q ∈ pStk, lkExprHasNestedAux q.1 = true) →
      lkNestedFindSync S_psetIns S_psetDest rt pool pfx ps fuel seen pStk cap stk top slots m0 Q →
      lkNestedFindLoop S_psetIns S_psetDest rt pool pfx ps fuel cap stk top slots m0
        (fun (rc, ()) m' => Q (rc, ()) m' ∧ (rc = 0#32 → lkExprHasNestedAux e = false)) := by
  let Q' : Post [i32] := fun (rc, ()) m' =>
    Q (rc, ()) m' ∧ (rc = 0#32 → lkExprHasNestedAux e = false)
  have hExM : ∀ s fnd oom m0,
      ((if (if oom ≠ 0#32 then 2#64 else fnd) = 2#64 then 1#32
        else if (if oom ≠ 0#32 then 2#64 else fnd) ≠ 0#64 then 6#32 else 0#32) = 0#32 →
        lkExprHasNestedAux e = false) →
      lkNestedLoopExit S_psetDest rt pfx ps s fnd oom Q m0 →
      lkNestedLoopExit S_psetDest rt pfx ps s fnd oom Q' m0 :=
    fun _ _ _ _ hImp h =>
      lkCps_mono c0MheapFreeSpec_mono h fun () _ h1 =>
      lkCps_mono hDestM h1 fun () _ h2 =>
      lkCps_mono c0MheapFreeSpec_mono h2 fun () _ h3 =>
      lkCps_mono lkDecCoreSpec_mono h3 fun _ _ hq => ⟨hq, hImp⟩
  have hExOom : ∀ s m0, lkNestedLoopExit S_psetDest rt pfx ps s 0#64 1#32 Q m0 →
      lkNestedLoopExit S_psetDest rt pfx ps s 0#64 1#32 Q' m0 :=
    fun s m0 => hExM s 0#64 1#32 m0 (fun h => by simp at h)
  have hExHit : ∀ s cur m0, cur ≠ 0#64 → cur ≠ 2#64 →
      lkNestedLoopExit S_psetDest rt pfx ps s cur 0#32 Q m0 →
      lkNestedLoopExit S_psetDest rt pfx ps s cur 0#32 Q' m0 :=
    fun s cur m0 h0 h2 => hExM s cur 0#32 m0 (fun h => by simp [h0, h2] at h)
  intro fuel; induction fuel with
  | zero =>
    intro seen pStk cap stk top slots m0 _ hE hS
    unfold lkNestedFindSync at hS; unfold lkNestedFindLoop
    by_cases ht0 : top = 0#64
    · rw [ite_eq_left ht0] at hS ⊢; rcases hS with ⟨rfl, hEx⟩
      exact hExM stk 0#64 0#32 m0 (fun _ => by
        cases he : lkExprHasNestedAux e with
        | false => rfl | true => rcases hE he with ⟨_, hm, _⟩; cases hm) hEx
    · rw [ite_eq_right ht0] at hS ⊢; exact hS
  | succ fuel' ih =>
    intro seen pStk cap stk top slots m0 hSeen hE hS
    unfold lkNestedFindSync at hS; unfold lkNestedFindLoop
    by_cases ht0 : top = 0#64
    · rw [ite_eq_left ht0] at hS ⊢; rcases hS with ⟨rfl, hEx⟩
      exact hExM stk 0#64 0#32 m0 (fun _ => by
        cases he : lkExprHasNestedAux e with
        | false => rfl | true => rcases hE he with ⟨_, hm, _⟩; cases hm) hEx
    rw [ite_eq_right ht0] at hS ⊢
    cases pStk with
    | nil => exact False.elim hS
    | cons hd rest =>
      rcases hd with ⟨curE, offN⟩; rcases hS with ⟨h1, h2, h3, h4, hTagS⟩
      refine ⟨h1, h2, h3, h4, lkCps_mono lkObjTagSpec_mono hTagS fun ⟨tag, ⟨⟩⟩ m1 hBr => ?_⟩
      dsimp only at hBr ⊢
      have hStepPush : lkExprNestedHitHere curE = false →
          (∀ p ∈ (curE, offN) :: seen, lkExprHasNestedAux p.1 = true →
            ∃ q ∈ lkExprFindChildFrames offN curE ++ rest,
              lkExprHasNestedAux q.1 = true ∧ lkExprNodeSize q.1 < lkExprNodeSize p.1) ∧
          (lkExprHasNestedAux e = true →
            ∃ q ∈ lkExprFindChildFrames offN curE ++ rest, lkExprHasNestedAux q.1 = true) := by
        intro hNoHit
        have hRepl : ∀ q ∈ (curE, offN) :: rest, lkExprHasNestedAux q.1 = true →
            ∃ q' ∈ lkExprFindChildFrames offN curE ++ rest,
              lkExprHasNestedAux q'.1 = true ∧ lkExprNodeSize q'.1 ≤ lkExprNodeSize q.1 := by
          intro q hq hqH
          rcases List.mem_cons.mp hq with rfl | hr
          · rcases lkExpr_hasNested_decompS curE offN hqH with hH | ⟨c, hcM, hcH, hcLt⟩
            · rw [hH] at hNoHit; cases hNoHit
            · exact ⟨c, List.mem_append_left _ hcM, hcH, Nat.le_of_lt hcLt⟩
          · exact ⟨q, List.mem_append_right _ hr, hqH, Nat.le_refl _⟩
        refine ⟨fun p hp hpH => ?_, fun he => ?_⟩
        · rcases List.mem_cons.mp hp with rfl | hpS
          · rcases lkExpr_hasNested_decompS curE offN hpH with hH | ⟨c, hcM, hcH, hcLt⟩
            · rw [hH] at hNoHit; cases hNoHit
            · exact ⟨c, List.mem_append_left _ hcM, hcH, hcLt⟩
          · obtain ⟨q, hqM, hqH, hqLt⟩ := hSeen p hpS hpH
            obtain ⟨q', hq'M, hq'H, hq'Le⟩ := hRepl q hqM hqH
            exact ⟨q', hq'M, hq'H, Nat.lt_of_le_of_lt hq'Le hqLt⟩
        · obtain ⟨q, hqM, hqH⟩ := hE he
          obtain ⟨q', hq'M, hq'H, _⟩ := hRepl q hqM hqH; exact ⟨q', hq'M, hq'H⟩
      have hStepLeaf : lkExprNestedHitHere curE = false → lkExprFindChildFrames offN curE = [] →
          (∀ p ∈ seen, lkExprHasNestedAux p.1 = true →
            ∃ q ∈ rest, lkExprHasNestedAux q.1 = true ∧ lkExprNodeSize q.1 < lkExprNodeSize p.1) ∧
          (lkExprHasNestedAux e = true → ∃ q ∈ rest, lkExprHasNestedAux q.1 = true) := by
        intro hNoHit hNoCh
        obtain ⟨hA, hB⟩ := hStepPush hNoHit; rw [hNoCh, List.nil_append] at hA hB
        exact ⟨fun p hp => hA p (List.mem_cons_of_mem _ hp), hB⟩
      by_cases hlf : tag = 4#32 ∨ tag = 0#32 ∨ tag = 3#32
      · rw [ite_eq_left hlf] at hBr ⊢
        refine lkNestedPredCps_monoS (fun hit m2 h2' => ?_) hBr
        cases hit with
        | true => rcases h2' with ⟨hc0, hc2, hEx⟩; exact hExHit stk _ m2 hc0 hc2 hEx
        | false =>
          rcases h2' with ⟨hNH, hNC, hNx⟩; obtain ⟨hS', hE'⟩ := hStepLeaf hNH hNC
          exact ih seen rest cap stk (top - 1#64) slots m2 hS' hE' hNx
      rw [ite_eq_right hlf] at hBr ⊢
      have hAC : ∀ m2,
          lkNestedAfterCacheSync S_psetDest rt pool pfx ps
            (slots.getD (top - 1#64).toNat (0#64, 0#64)).1
            (slots.getD (top - 1#64).toNat (0#64, 0#64)).2 tag cap stk (top - 1#64) slots
            curE offN Q
            (fun c s t sl m' =>
              lkNestedFindSync S_psetIns S_psetDest rt pool pfx ps fuel' seen rest c s t sl m' Q)
            (fun c s t sl m' =>
              lkNestedFindSync S_psetIns S_psetDest rt pool pfx ps fuel'
                ((curE, offN) :: seen) (lkExprFindChildFrames offN curE ++ rest) c s t sl m' Q) m2 →
          lkNestedAfterCache S_psetDest rt pool pfx ps
            (slots.getD (top - 1#64).toNat (0#64, 0#64)).1
            (slots.getD (top - 1#64).toNat (0#64, 0#64)).2 tag cap stk (top - 1#64) slots Q'
            (fun c s t sl m' =>
              lkNestedFindLoop S_psetIns S_psetDest rt pool pfx ps fuel' c s t sl m' Q') m2 := by
        intro m2 h2'
        unfold lkNestedAfterCacheSync at h2'; unfold lkNestedAfterCache
        refine lkNestedPredCps_monoS (fun hit m3 h3' => ?_) h2'
        cases hit with
        | true => rcases h3' with ⟨hc0, hc2, hEx⟩; exact hExHit stk _ m3 hc0 hc2 hEx
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h3' ⊢
          rcases h3' with ⟨hNH, hR⟩
          by_cases hsk : tag.ule 4#32 = true ∨ tag = 9#32
          · rw [ite_eq_left hsk] at hR ⊢; rcases hR with ⟨hNC, hNx⟩
            obtain ⟨hS', hE'⟩ := hStepLeaf hNH hNC
            exact ih seen rest cap stk (top - 1#64) slots m3 hS' hE' hNx
          rw [ite_eq_right hsk] at hR ⊢; obtain ⟨hS', hE'⟩ := hStepPush hNH
          by_cases hgr : cap.ult (top - 1#64 + 3#64) = true
          · rw [ite_eq_left hgr] at hR ⊢
            by_cases hov : ((cap <<< (1 : Nat)) + 3#64).ule cap = true ∨
                (0x01000000#64 : BitVec 64).ult ((cap <<< (1 : Nat)) + 3#64) = true
            · rw [ite_eq_left hov] at hR ⊢; exact hExOom stk m3 hR
            rw [ite_eq_right hov] at hR ⊢
            refine lkCps_mono c0MheapReallocSpec_mono hR fun ⟨np, ⟨⟩⟩ m4 h4' => ?_
            dsimp only at h4' ⊢
            by_cases hnp : np = 0#64
            · rw [ite_eq_left hnp] at h4' ⊢; exact hExOom stk m4 h4'
            rw [ite_eq_right hnp] at h4' ⊢; rcases h4' with ⟨sl', hP⟩
            exact ⟨sl', lkNestedPushChildren_monoS (fun nt sl m' => ih _ _ _ _ nt sl m' hS' hE') hP⟩
          · rw [ite_eq_right hgr] at hR ⊢
            exact lkNestedPushChildren_monoS (fun nt sl m' => ih _ _ _ _ nt sl m' hS' hE') hR
      refine lkCps_mono lkIsLikelyUnsharedSpec_monoS hBr fun ⟨unsh, ⟨⟩⟩ m2 h2' => ?_
      dsimp only at h2' ⊢
      by_cases hu0 : unsh = 0#32
      · rw [ite_eq_left hu0] at h2' ⊢
        refine lkCps_mono hInsM h2' fun ⟨ins, ⟨⟩⟩ m3 h3' => ?_; dsimp only at h3' ⊢
        by_cases hi2 : ins = 2#32; · rw [ite_eq_left hi2] at h3' ⊢; exact hExOom stk m3 h3'
        rw [ite_eq_right hi2] at h3' ⊢
        by_cases hi0 : ins = 0#32
        · rw [ite_eq_left hi0] at h3' ⊢; rcases h3' with ⟨hMemS, hNx⟩
          have hDrop : ∀ q ∈ (curE, offN) :: rest, lkExprHasNestedAux q.1 = true →
              ∃ q' ∈ rest, lkExprHasNestedAux q'.1 = true ∧
                lkExprNodeSize q'.1 ≤ lkExprNodeSize q.1 := by
            intro q hq hqH
            rcases List.mem_cons.mp hq with rfl | hr
            · obtain ⟨w, hwM, hwH, hwLt⟩ := hSeen (curE, offN) hMemS hqH
              rcases List.mem_cons.mp hwM with rfl | hwr
              · omega
              · exact ⟨w, hwr, hwH, Nat.le_of_lt hwLt⟩
            · exact ⟨q, hr, hqH, Nat.le_refl _⟩
          refine ih seen rest cap stk (top - 1#64) slots m3 (fun p hp hpH => ?_) (fun he => ?_) hNx
          · obtain ⟨q, hqM, hqH, hqLt⟩ := hSeen p hp hpH
            obtain ⟨q', hq'M, hq'H, hq'Le⟩ := hDrop q hqM hqH
            exact ⟨q', hq'M, hq'H, Nat.lt_of_le_of_lt hq'Le hqLt⟩
          · obtain ⟨q, hqM, hqH⟩ := hE he
            obtain ⟨q', hq'M, hq'H, _⟩ := hDrop q hqM hqH; exact ⟨q', hq'M, hq'H⟩
        rw [ite_eq_right hi0] at h3' ⊢; exact hAC m3 h3'
      · rw [ite_eq_right hu0] at h2' ⊢; exact hAC m2 h2'

public section

/-- **Honest `Func.wp` Soundness Bridge (`lk_ind_check_no_nested_aux` → `lkExprHasNestedAux`)**:
Composes `lk_ind_check_no_nested_aux_wp` directly with DAG-memoization soundness over an arbitrary
postcondition `Q`: when the C0 worklist tracks `e : LkExpr` via `lkNestedFindSync` from
`seen = [], pStk = [(e, 0)]`, returning `rc = 0#32` guarantees `lkExprHasNestedAux e = false`! -/
theorem lk_ind_check_no_nested_aux_wp_sound (Γ : Env)
    (S_mkNested : Spec [i64] [i64]) (hMkM : SpecMono S_mkNested)
    (S_psetInit : Spec [i64] []) (hInitM : SpecMono S_psetInit)
    (S_psetIns : Spec [i64, i64, i64, i64] [i32]) (hInsM : SpecMono S_psetIns)
    (S_psetDest : Spec [i64, i64] []) (hDestM : SpecMono S_psetDest)
    (hMk : Γ.Has "lk_ind_mk_nested_name" S_mkNested)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hPInit : Γ.Has "lk_pset_init" S_psetInit) (hPIns : Γ.Has "lk_pset_insert" S_psetIns)
    (hPDest : Γ.Has "lk_pset_destroy" S_psetDest) (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hUnsh : Γ.Has "lk_is_likely_unshared" lkIsLikelyUnsharedSpec)
    (hPfx : Γ.Has "lk_name_is_prefix_of" lkNameIsPrefixOfSpec)
    {e : LkExpr} {rt pool ePtr : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    (hSpec :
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
                    ∀ m4, (lkPair64Arr stk (slots0.set 0 (ePtr, 0#64)) ⋆ R0) m4 →
                      ∃ fuel : Nat, lkNestedFindSync S_psetIns S_psetDest rt pool pfx ps fuel
                        [] [(e, 0)] 32#64 stk 1#64 (slots0.set 0 (ePtr, 0#64)) m4 Q)) m2) m1) m) :
    Func.wp Γ lk_ind_check_no_nested_aux.body (rt, pool, ePtr, ()) m
      (fun (rc, ()) m' => Q (rc, ()) m' ∧ (rc = 0#32 → lkExprHasNestedAux e = false))
      (fun _ _ _ _ => False) := by
  apply lk_ind_check_no_nested_aux_wp Γ S_mkNested hMkM S_psetInit hInitM
    S_psetIns hInsM S_psetDest hDestM hMk hMalloc hRealloc hFree hPInit hPIns hPDest
    hDec hTag hGet hUnsh hPfx
  refine lkCps_mono hMkM hSpec fun ⟨pfx, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
  by_cases hp0 : pfx = 0#64
  · rw [ite_eq_left hp0] at h1 ⊢; exact ⟨h1, fun h => absurd h (by decide)⟩
  rw [ite_eq_right hp0] at h1 ⊢
  refine lkCps_mono c0MheapMallocSpec_mono h1 fun ⟨ps, ⟨⟩⟩ m2 h2 => ?_; dsimp only at h2 ⊢
  by_cases hps : ps = 0#64
  · rw [ite_eq_left hps] at h2 ⊢
    exact lkCps_mono lkDecCoreSpec_mono h2 fun _ _ hq => ⟨hq, fun h => absurd h (by decide)⟩
  rw [ite_eq_right hps] at h2 ⊢
  refine lkCps_mono hInitM h2 fun () _ h3 =>
    lkCps_mono c0MheapMallocSpec_mono h3 fun ⟨stk, ⟨⟩⟩ m3 h4 => ?_
  dsimp only at h4 ⊢
  by_cases hs0 : stk = 0#64
  · rw [ite_eq_left hs0] at h4 ⊢
    exact lkCps_mono hDestM h4 fun () _ h5 =>
      lkCps_mono c0MheapFreeSpec_mono h5 fun () _ h6 =>
      lkCps_mono lkDecCoreSpec_mono h6 fun _ _ hq => ⟨hq, fun h => absurd h (by decide)⟩
  rw [ite_eq_right hs0] at h4 ⊢; rcases h4 with ⟨slots0, R0, hsl0, hm3, hAfter0⟩
  refine ⟨slots0, R0, hsl0, hm3, fun m4 hm4 => ?_⟩
  obtain ⟨fuel, hSy⟩ := hAfter0 m4 hm4
  exact ⟨fuel, lkNestedFindSync_to_loopS hInsM hDestM fuel [] [(e, 0)] 32#64 stk 1#64
    (slots0.set 0 (ePtr, 0#64)) m4 (fun _ hm => by cases hm)
    (fun he => ⟨(e, 0), List.mem_cons_self, he⟩) hSy⟩

end

private theorem lkIndWp2Sound_std3_bundle : True := by
  let _ := @lk_ind_init_elim_level_wp_sound
  let _ := @lk_ind_check_positivity_wp_sound
  let _ := @lk_ind_elim_only_at_zero_wp_sound
  let _ := @nv_lk_ind_elim_only_at_zero_sound
  let _ := @lk_ind_check_no_nested_aux_wp_sound
  trivial

#assert_std3 lkIndWp2Sound_std3_bundle

end LeanQbe.T.Examples.LeanKernel.Env.InductiveWp2Sound
