/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Learn.kissat_determine_new_level
public import LeanQbe.T.Examples.Kissat.Spec.Learn.kissat_one_literal_on_conflict_level
public import LeanQbe.T.Examples.Kissat.Proofs.Learn.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Learn.OneLitCtx
public import LeanQbe.T.Examples.Kissat.Src.Learn
import LeanQbe.T.Examples.Kissat.Proofs.Learn.OneLitBin
import LeanQbe.T.Examples.Kissat.Proofs.Learn.OneLitLarge
import LeanQbe.T.Logic.MemLemmas

/-!
# FrameCalc WP Proof for `kissat_one_literal_on_conflict_level`

Dispatches `kissat_one_literal_on_conflict_level_wp_framed` (and its pure small-footprint
specialization `kissat_one_literal_on_conflict_level_wp`) to `oneLit_bin_branch_wp`
(`h.confl_type = 1`) and `oneLit_large_branch_wp` (`h.confl_type ≠ 1`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Learn

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Learn
open LeanQbe.T.Examples.Kissat.Src.Learn

/-- Framed FrameCalc WP soundness proof for `kissat_one_literal_on_conflict_level` parameterized
by an extra heap frame `F : OneLitExtraFrame`. -/
public theorem kissat_one_literal_on_conflict_level_wp_framed (Γ : Env) (F : OneLitExtraFrame)
    (hF : ∀ hp h₁ h₂, OneLitFrameInv h₁ h₂ → F hp h₁ = F hp h₂)
    (hDefrag : ∀ a m Q X, oneLitDefragSpecWith F a m Q X →
      Γ "kissat_defrag_vectors" [i64] [] a m Q X)
    (hDet : ∀ a m Q X, oneLitDetSpecWith F a m Q X →
      Γ "kissat_determine_new_level" [i64, i64] [i64] a m Q X)
    (hBt : ∀ a m Q X, oneLitBtSpecWith F a m Q X →
      Γ "kissat_backtrack_after_conflict" [i64, i64] [] a m Q X)
    (hAss : ∀ a m Q X, oneLitAsgnSpecWith F a m Q X →
      Γ "kissat_assign_at_level" [i64, i32, i32, i32] [] a m Q X)
    (hUnw : ∀ a m Q X, oneLitUnwSpecWith F a m Q X →
      Γ "kissat_unwatch_large" [i64, i32, i32] [] a m Q X)
    (hPush : ∀ a m Q X, oneLitPushSpecWith F a m Q X →
      Γ "kissat_push_watch" [i64, i32, i32, i32, i32] [.bool] a m Q X) :
    ∀ xs m Q X, oneLitConflSpecWith F xs m Q X →
      Func.wp Γ kissat_one_literal_on_conflict_level_body xs m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, cut, h, vs, R, hlen, hw, hlp, hconfl, hm, hQ⟩
  by_cases hbin : h.confl_type = 1#64
  · exact oneLit_bin_branch_wp Γ F hDet hBt hAss hlen hw hconfl hbin hm hQ
  · exact oneLit_large_branch_wp Γ F hF hDefrag hDet hBt hAss hUnw hPush hlen hw hlp hconfl hbin
      hm hQ

/-- Pure small-footprint FrameCalc WP soundness proof for `kissat_one_literal_on_conflict_level`
against `Spec.Learn.oneLitConflSpec`. -/
public theorem kissat_one_literal_on_conflict_level_wp (Γ : Env)
    (hDefrag : ∀ a m Q X, defragVectorsSpec a m Q X →
      Γ "kissat_defrag_vectors" [i64] [] a m Q X)
    (hDet : ∀ a m Q X, detNewLevelSpec a m Q X →
      Γ "kissat_determine_new_level" [i64, i64] [i64] a m Q X)
    (hBt : ∀ a m Q X, backtrackAfterConflictSpec a m Q X →
      Γ "kissat_backtrack_after_conflict" [i64, i64] [] a m Q X)
    (hAss : ∀ a m Q X, assignAtLevelSpec a m Q X →
      Γ "kissat_assign_at_level" [i64, i32, i32, i32] [] a m Q X)
    (hUnw : ∀ a m Q X, unwatchLargeSpec a m Q X →
      Γ "kissat_unwatch_large" [i64, i32, i32] [] a m Q X)
    (hPush : ∀ a m Q X, pushWatchSpec a m Q X →
      Γ "kissat_push_watch" [i64, i32, i32, i32, i32] [.bool] a m Q X) :
    ∀ xs m Q X, oneLitConflSpec xs m Q X →
      Func.wp Γ kissat_one_literal_on_conflict_level_body xs m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, cut, h, vs, R, hlen, hw, hlp, hconfl, hm, hQ⟩
  refine kissat_one_literal_on_conflict_level_wp_framed Γ oneLitEmpFrame oneLitEmpFrame_inv
    (oneLitDefrag_of_small hDefrag) (oneLitDet_of_small hDet) (oneLitBt_of_small hBt)
    (oneLitAsgn_of_small hAss) (oneLitUnw_of_small hUnw) (oneLitPush_of_small hPush)
    (hp, ()) m Q X ⟨F0, F_cur, cut, h, vs, R, hlen, hw, hlp, hconfl, ?_,
      fun r h' vs' m' hpst hm' => ?_⟩
  · simpa only [oneLitEmpFrame, emp_sep] using hm
  · exact hQ r h' vs' m' hpst (by simpa only [oneLitEmpFrame, emp_sep] using hm')

end LeanQbe.T.Examples.Kissat.Proofs.Learn
