/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Vivify.Base
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_unreason
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_watch_rank
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_best_watch
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_simplify
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_commit
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_mark_garbage
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_subsumes_binary
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_subsumes_clause
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_recompute_and_promote
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_deduce
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_best_implied
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_reestablish
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_instantiate_check
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_instantiate
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_finish
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_sift_counts
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_sort_by_counts
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_has_root_lit
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_root_simplify
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_reuse_prefix
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_clause
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_tier_match
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_clear_tier
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_collect
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_sort_sift
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_sort_schedule
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_tier
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `Vivify` (`Spec.Vivify`)

Re-exports all `28` per-function `Vivify` contracts and defines `specs`, `specs_nodup`,
`specs_noExit`, `specs_xfree`, `mem_*`, and `has_*` (`0` `Src.*` imports, `0` `Proof.*` imports,
`0` `: Spec` contracts in hub).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Vivify

open LeanQbe.T

/-- Canonical `SpecEntry` table matching `Src.Vivify.fns` 1-to-1 (`28` rows). -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_vivify_unreason", [i64, i32], [], vivUnreasonSpec, true⟩
  , ⟨"kissat_vivify_watch_rank", [i64, i32], [i64], vivWatchRankSpec, true⟩
  , ⟨"kissat_vivify_best_watch", [i64, i32], [], vivBestWatchSpec, true⟩
  , ⟨"kissat_vivify_simplify", [i64, i32], [i64], vivSimplifySpec, true⟩
  , ⟨"kissat_vivify_commit", [i64, i32, i32, i32], [i64], vivCommitSpec, true⟩
  , ⟨"kissat_vivify_mark_garbage", [i64, i32], [], vivMarkGarbSpec, true⟩
  , ⟨"kissat_vivify_subsumes_binary", [i64, i32, i32], [.bool], vivSubsumesBinSpec, true⟩
  , ⟨"kissat_vivify_subsumes_clause", [i64, i32, i32], [.bool], vivSubsumesClSpec, true⟩
  , ⟨"kissat_recompute_and_promote", [i64, i32], [], vivRecomputePromoteSpec, true⟩
  , ⟨"kissat_vivify_deduce", [i64, i32, i32, i32], [i32], vivDeduceSpec, true⟩
  , ⟨"kissat_vivify_best_implied", [i64, i32], [i32], vivBestImpliedSpec, true⟩
  , ⟨"kissat_vivify_reestablish", [i64, i32], [], vivReestablishSpec, true⟩
  , ⟨"kissat_vivify_instantiate_check", [i64, i32, i32, i32], [.bool], vivInstCheckSpec, true⟩
  , ⟨"kissat_vivify_instantiate", [i64, i32, i32], [i64], vivInstSpec, true⟩
  , ⟨"kissat_vivify_finish", [i64, i32, i32, .bool, i32, .bool], [i64], vivFinishSpec, true⟩
  , ⟨"kissat_vivify_sift_counts", [i64, i64, i64], [], vivSiftCountsSpec, true⟩
  , ⟨"kissat_vivify_sort_by_counts", [i64, i32], [], vivSortCountsSpec, true⟩
  , ⟨"kissat_vivify_has_root_lit", [i64, i32, i32], [.bool], vivHasL0Spec, true⟩
  , ⟨"kissat_vivify_root_simplify", [i64, i32, i32], [i64], vivL0SimpSpec, true⟩
  , ⟨"kissat_vivify_reuse_prefix", [i64, i32, i32], [], vivReusePrefixSpec, true⟩
  , ⟨"kissat_vivify_clause", [i64, i32], [i64], vivClauseSpec, true⟩
  , ⟨"kissat_vivify_tier_match", [i64, i32, i64], [.bool], vivTierMatchSpec, true⟩
  , ⟨"kissat_vivify_clear_tier", [i64, i64], [], vivClearTierSpec, true⟩
  , ⟨"kissat_vivify_collect", [i64, i64], [i64], vivCollectSpec, true⟩
  , ⟨"kissat_vivify_sort_sift", [i64, i64, i64], [], vivSortSiftSpec, true⟩
  , ⟨"kissat_vivify_sort_schedule", [i64, i64], [], vivSortScheduleSpec, true⟩
  , ⟨"kissat_vivify_tier", [i64, i64, i64, i64], [i64], vivifyTierSpec, true⟩
  , ⟨"kissat_vivify", [i64], [i64], vivifySpec, true⟩ ]

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

theorem specs_noExit : specs.all SpecEntry.noExit = true := rfl

theorem specs_xfree : ∀ e ∈ specs, Spec.XFree e.spec := by
  intro e he
  simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact vivUnreasonSpec_xfree
  · exact vivWatchRankSpec_xfree
  · exact vivBestWatchSpec_xfree
  · exact vivSimplifySpec_xfree
  · exact vivCommitSpec_xfree
  · exact vivMarkGarbSpec_xfree
  · exact vivSubsumesBinSpec_xfree
  · exact vivSubsumesClSpec_xfree
  · exact vivRecomputePromoteSpec_xfree
  · exact vivDeduceSpec_xfree
  · exact vivBestImpliedSpec_xfree
  · exact vivReestablishSpec_xfree
  · exact vivInstCheckSpec_xfree
  · exact vivInstSpec_xfree
  · exact vivFinishSpec_xfree
  · exact vivSiftCountsSpec_xfree
  · exact vivSortCountsSpec_xfree
  · exact vivHasL0Spec_xfree
  · exact vivL0SimpSpec_xfree
  · exact vivReusePrefixSpec_xfree
  · exact vivClauseSpec_xfree
  · exact vivTierMatchSpec_xfree
  · exact vivClearTierSpec_xfree
  · exact vivCollectSpec_xfree
  · exact vivSortSiftSpec_xfree
  · exact vivSortScheduleSpec_xfree
  · exact vivifyTierSpec_xfree
  · exact vivifySpec_xfree

private theorem mem_has {Γ : Env} (h : Γ.Sat specs) {n : Nat} (hn : n < specs.length)
    (hx : (specs[n]'hn).spec.XFree) :
    Γ.Has (specs[n]'hn).name (specs[n]'hn).spec :=
  Env.Sat.has h (List.getElem_mem hn) hx

theorem has_kissat_vivify_unreason {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_vivify_unreason" vivUnreasonSpec :=
  mem_has h (n := 0) (by decide) vivUnreasonSpec_xfree

theorem has_kissat_vivify_watch_rank {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_vivify_watch_rank" vivWatchRankSpec :=
  mem_has h (n := 1) (by decide) vivWatchRankSpec_xfree

theorem has_kissat_vivify_best_watch {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_vivify_best_watch" vivBestWatchSpec :=
  mem_has h (n := 2) (by decide) vivBestWatchSpec_xfree

theorem has_kissat_vivify_simplify {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_vivify_simplify" vivSimplifySpec :=
  mem_has h (n := 3) (by decide) vivSimplifySpec_xfree

theorem has_kissat_vivify_commit {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_vivify_commit" vivCommitSpec :=
  mem_has h (n := 4) (by decide) vivCommitSpec_xfree

theorem has_kissat_vivify_mark_garbage {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_vivify_mark_garbage" vivMarkGarbSpec :=
  mem_has h (n := 5) (by decide) vivMarkGarbSpec_xfree

theorem has_kissat_vivify_subsumes_binary {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_vivify_subsumes_binary" vivSubsumesBinSpec :=
  mem_has h (n := 6) (by decide) vivSubsumesBinSpec_xfree

theorem has_kissat_vivify_subsumes_clause {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_vivify_subsumes_clause" vivSubsumesClSpec :=
  mem_has h (n := 7) (by decide) vivSubsumesClSpec_xfree

theorem has_kissat_recompute_and_promote {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_recompute_and_promote" vivRecomputePromoteSpec :=
  mem_has h (n := 8) (by decide) vivRecomputePromoteSpec_xfree

theorem has_kissat_vivify_deduce {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_vivify_deduce" vivDeduceSpec :=
  mem_has h (n := 9) (by decide) vivDeduceSpec_xfree

theorem has_kissat_vivify_best_implied {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_vivify_best_implied" vivBestImpliedSpec :=
  mem_has h (n := 10) (by decide) vivBestImpliedSpec_xfree

theorem has_kissat_vivify_reestablish {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_vivify_reestablish" vivReestablishSpec :=
  mem_has h (n := 11) (by decide) vivReestablishSpec_xfree

theorem has_kissat_vivify_instantiate_check {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_vivify_instantiate_check" vivInstCheckSpec :=
  mem_has h (n := 12) (by decide) vivInstCheckSpec_xfree

theorem has_kissat_vivify_instantiate {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_vivify_instantiate" vivInstSpec :=
  mem_has h (n := 13) (by decide) vivInstSpec_xfree

theorem has_kissat_vivify_finish {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_vivify_finish" vivFinishSpec :=
  mem_has h (n := 14) (by decide) vivFinishSpec_xfree

theorem has_kissat_vivify_sift_counts {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_vivify_sift_counts" vivSiftCountsSpec :=
  mem_has h (n := 15) (by decide) vivSiftCountsSpec_xfree

theorem has_kissat_vivify_sort_by_counts {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_vivify_sort_by_counts" vivSortCountsSpec :=
  mem_has h (n := 16) (by decide) vivSortCountsSpec_xfree

theorem has_kissat_vivify_has_root_lit {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_vivify_has_root_lit" vivHasL0Spec :=
  mem_has h (n := 17) (by decide) vivHasL0Spec_xfree

theorem has_kissat_vivify_root_simplify {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_vivify_root_simplify" vivL0SimpSpec :=
  mem_has h (n := 18) (by decide) vivL0SimpSpec_xfree

theorem has_kissat_vivify_reuse_prefix {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_vivify_reuse_prefix" vivReusePrefixSpec :=
  mem_has h (n := 19) (by decide) vivReusePrefixSpec_xfree

theorem has_kissat_vivify_clause {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_vivify_clause" vivClauseSpec :=
  mem_has h (n := 20) (by decide) vivClauseSpec_xfree

theorem has_kissat_vivify_tier_match {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_vivify_tier_match" vivTierMatchSpec :=
  mem_has h (n := 21) (by decide) vivTierMatchSpec_xfree

theorem has_kissat_vivify_clear_tier {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_vivify_clear_tier" vivClearTierSpec :=
  mem_has h (n := 22) (by decide) vivClearTierSpec_xfree

theorem has_kissat_vivify_collect {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_vivify_collect" vivCollectSpec :=
  mem_has h (n := 23) (by decide) vivCollectSpec_xfree

theorem has_kissat_vivify_sort_sift {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_vivify_sort_sift" vivSortSiftSpec :=
  mem_has h (n := 24) (by decide) vivSortSiftSpec_xfree

theorem has_kissat_vivify_sort_schedule {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_vivify_sort_schedule" vivSortScheduleSpec :=
  mem_has h (n := 25) (by decide) vivSortScheduleSpec_xfree

theorem has_kissat_vivify_tier {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_vivify_tier" vivifyTierSpec :=
  mem_has h (n := 26) (by decide) vivifyTierSpec_xfree

theorem has_kissat_vivify {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_vivify" vivifySpec :=
  mem_has h (n := 27) (by decide) vivifySpec_xfree

end LeanQbe.T.Examples.Kissat.Spec.Vivify
