/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Search.kissat_search
public import LeanQbe.T.Examples.Kissat.Spec.Search.kissat_simplify
public import LeanQbe.T.Examples.Kissat.Spec.Lucky.kissat_lucky
public import LeanQbe.T.Examples.Kissat.Spec.Reduce.kissat_reduce
public import LeanQbe.T.Examples.Kissat.Spec.Analyze.kissat_analyze
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_flush_trail
public import LeanQbe.T.Examples.Kissat.Spec.Eliminate.kissat_has_elim_candidates
public import LeanQbe.T.Examples.Kissat.Proofs.Search.Callees
public import LeanQbe.T.Examples.Vibesat.Src.Search
import LeanQbe.T.Examples.Kissat.Proofs.Search.kissat_search
import LeanQbe.T.Examples.Kissat.Src.Search
import LeanQbe.T.Examples.Vibesat.Proofs.Lib.Rename

/-!
# FrameCalc WP Soundness Proof for `vibesat_search_m6`
(`Vibesat.Proofs.Search.vibesat_search_m6`)

Transports `Kissat.Proofs.Search.kissat_search_wp_framed` across the single call rename
`"kissat_simplify" -> "vibesat_simplify_m6"` using `Vibesat.Proofs.Lib.Rename.wp_renameCall`
(`0` legacy `Kissat` Proof imports, `0` hub imports, `0` `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.Proofs.Search

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Lucky
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Analyze
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.Proofs.Search
open LeanQbe.T.Examples.Kissat.Src.Search
open LeanQbe.T.Examples.Vibesat.Src.Search
open LeanQbe.T.Examples.Vibesat.Proofs.Lib

private theorem vibesat_search_m6_rel :
    ∀ p, RenameCallRel "kissat_simplify" "vibesat_simplify_m6"
      (kissat_search_body Val Cont p)
      (vibesat_search_m6_body Val Cont p) := by
  intro p
  unfold kissat_search_body vibesat_search_m6_body
  repeat (first
    | exact RenameCallRel.ret _
    | exact RenameCallRel.hlt
    | exact RenameCallRel.jump _ _
    | exact RenameCallRel.exit _ _
    | refine RenameCallRel.let_ _ (fun _ => ?_)
    | refine RenameCallRel.load _ (fun _ => ?_)
    | refine RenameCallRel.store _ _ ?_
    | refine RenameCallRel.jnz _ ?_ ?_
    | refine RenameCallRel.group (fun _ => ?_) (fun _ => ?_)
    | refine RenameCallRel.call _ _ _ rfl (fun _ => ?_)
    | exact RenameBlocksRel.nil
    | refine RenameBlocksRel.cons (fun _ => ?_) ?_)

private theorem has_rename_ne {Γ : Env} {f : Sym} {as bs : List Ty} {S : Spec as bs}
    (hne : f ≠ "kissat_simplify") (h : Γ.Has f S) :
    (renameEnv Γ "kissat_simplify" "vibesat_simplify_m6").Has f S := by
  intro xs m Q X hs
  have hbeq : (f == "kissat_simplify") = false := beq_false_of_ne hne
  simpa [renameEnv, hbeq] using h xs m Q X hs

private theorem has_rename_eq {Γ : Env} {as bs : List Ty} {S : Spec as bs}
    (h : Γ.Has "vibesat_simplify_m6" S) :
    (renameEnv Γ "kissat_simplify" "vibesat_simplify_m6").Has "kissat_simplify" S := by
  intro xs m Q X hs
  simpa [renameEnv] using h xs m Q X hs

/-- Frame-parameterized WP soundness proof for `vibesat_search_m6`. -/
public theorem vibesat_search_m6_wp_framed (Γ : Env)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) (hF : CompactCfgFrame F)
    (hFlush : Γ.Has "kissat_flush_trail" (searchFlushTrailSpecWith F))
    (hLucky : Γ.Has "kissat_lucky" (searchLuckySpecWith F))
    (hClassify : Γ.Has "kissat_classify" (searchM6ScalarSpecWith [] F))
    (hSetWm : Γ.Has "kissat_set_watermark" (searchM6ScalarSpecWith [i64, i64] F))
    (hProp : Γ.Has "kissat_search_propagate" (searchPropagateSrchSpecWith F))
    (hAnalyze : Γ.Has "kissat_analyze" (searchAnalyzeSpecWith F))
    (hReduce : Γ.Has "kissat_reduce" (searchReduceSpecWith F))
    (hSwitch : Γ.Has "kissat_switch_search_mode" (searchM6ScalarSpecWith [] F))
    (hRestarting : Γ.Has "kissat_restarting" (searchRestartingSpecWith F))
    (hRestart : Γ.Has "kissat_restart" (restartSpecWith F))
    (hReorder : Γ.Has "kissat_reorder" (reorderSpecWith F))
    (hRephase : Γ.Has "kissat_rephase" (rephaseSpecWith F))
    (hHasElim : Γ.Has "kissat_has_elim_candidates" (searchHasElimCandsSpecWith F))
    (hSimp : Γ.Has "vibesat_simplify_m6" (searchSimplifySpecWith F))
    (hDec : Γ.Has "kissat_decide" (decideSpecWith F)) :
    ∀ xs m Q X, searchSpecWith F xs m Q X → Func.wp Γ vibesat_search_m6_body xs m Q X := by
  intro xs m Q X hs
  unfold Func.wp
  refine (wp_renameCall (vibesat_search_m6_rel xs)).1 ?_
  exact kissat_search_wp_framed (renameEnv Γ "kissat_simplify" "vibesat_simplify_m6") F hF
    (has_rename_ne (by decide) hFlush)
    (has_rename_ne (by decide) hLucky)
    (has_rename_ne (by decide) hClassify)
    (has_rename_ne (by decide) hSetWm)
    (has_rename_ne (by decide) hProp)
    (has_rename_ne (by decide) hAnalyze)
    (has_rename_ne (by decide) hReduce)
    (has_rename_ne (by decide) hSwitch)
    (has_rename_ne (by decide) hRestarting)
    (has_rename_ne (by decide) hRestart)
    (has_rename_ne (by decide) hReorder)
    (has_rename_ne (by decide) hRephase)
    (has_rename_ne (by decide) hHasElim)
    (has_rename_eq hSimp)
    (has_rename_ne (by decide) hDec)
    xs m Q X hs

/-- WP soundness proof for `vibesat_search_m6` against `Kissat.Spec.Search.searchSpec`. -/
public theorem vibesat_search_m6_wp (Γ : Env)
    (hFlush : Γ.Has "kissat_flush_trail" Kissat.Spec.PropSearch.flushTrailSpec)
    (hLucky : Γ.Has "kissat_lucky" luckySpec)
    (hClassify : Γ.Has "kissat_classify" (m6ScalarUpdateSpec []))
    (hSetWm : Γ.Has "kissat_set_watermark" (m6ScalarUpdateSpec [i64, i64]))
    (hProp : Γ.Has "kissat_search_propagate" searchPropagateSpec)
    (hAnalyze : Γ.Has "kissat_analyze" analyzeSpec)
    (hReduce : Γ.Has "kissat_reduce" reduceSpec)
    (hSwitch : Γ.Has "kissat_switch_search_mode" (searchM6ScalarSpecWith [] empHdrFrame))
    (hRestarting : Γ.Has "kissat_restarting" restartingSpec)
    (hRestart : Γ.Has "kissat_restart" restartSpec)
    (hReorder : Γ.Has "kissat_reorder" reorderSpec)
    (hRephase : Γ.Has "kissat_rephase" rephaseSpec)
    (hHasElim : Γ.Has "kissat_has_elim_candidates"
      Kissat.Spec.Eliminate.hasElimCandidatesSpec)
    (hSimp : Γ.Has "vibesat_simplify_m6" simplifySpec)
    (hDec : Γ.Has "kissat_decide" decideSpec) :
    ∀ xs m Q X, searchSpec xs m Q X → Func.wp Γ vibesat_search_m6_body xs m Q X := by
  intro xs m Q X hs
  unfold Func.wp
  refine (wp_renameCall (vibesat_search_m6_rel xs)).1 ?_
  exact kissat_search_wp (renameEnv Γ "kissat_simplify" "vibesat_simplify_m6")
    (has_rename_ne (by decide) hFlush)
    (has_rename_ne (by decide) hLucky)
    (has_rename_ne (by decide) hClassify)
    (has_rename_ne (by decide) hSetWm)
    (has_rename_ne (by decide) hProp)
    (has_rename_ne (by decide) hAnalyze)
    (has_rename_ne (by decide) hReduce)
    (has_rename_ne (by decide) hSwitch)
    (has_rename_ne (by decide) hRestarting)
    (has_rename_ne (by decide) hRestart)
    (has_rename_ne (by decide) hReorder)
    (has_rename_ne (by decide) hRephase)
    (has_rename_ne (by decide) hHasElim)
    (has_rename_eq hSimp)
    (has_rename_ne (by decide) hDec)
    xs m Q X hs

end LeanQbe.T.Examples.Vibesat.Proofs.Search
