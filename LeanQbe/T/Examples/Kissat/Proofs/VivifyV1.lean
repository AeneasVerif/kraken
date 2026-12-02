/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Arena
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack
public import LeanQbe.T.Examples.Kissat.Spec.Vivify
public import LeanQbe.T.Examples.Kissat.Src.Vivify
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Deps
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_unreason
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_watch_rank
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_best_watch
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_mark_garbage
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_subsumes_binary
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_subsumes_clause
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_recompute_and_promote
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_best_implied
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_reestablish
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_instantiate_check
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_sift_counts
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_sort_by_counts
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_tier_match
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_clear_tier
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_collect
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_sort_sift
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.kissat_vivify_sort_schedule

/-!
# Canonical Upward-Only Certificate Hub for `Vivify` V1 Leaves (`Proofs.VivifyV1`)

Assembles `SegCert deps v1Fns v1Specs` from the `17` V1 leaf FrameCalc WP proofs under
`LeanQbe.T.Examples.Kissat.Proofs.Vivify.*` (`0` `Proof.*` imports, `0` `FullMem`,
`0` `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.VivifyV1

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src.Vivify
open LeanQbe.T.Examples.Kissat.Spec.Vivify
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Vivify

/-- Small-footprint upstream specification table covering all `extern` callees of `v1Fns`. -/
@[expose] public def deps : List SpecEntry :=
  Spec.Arena.specs ++ Spec.Backtrack.specs ++
    [ ⟨"kissat_push_watch", [i64, i32, i32, i32, i32], [.bool], pushWatchSpec, true⟩
    , ⟨"kissat_unwatch_large", [i64, i32, i32], [], unwatchLargeSpec, true⟩ ]

/-- The `17` V1 leaf C0 functions in `Src.Vivify.fns`. -/
@[expose] public def v1Fns : List Fn :=
  [ Src.Vivify.fns[0], Src.Vivify.fns[1], Src.Vivify.fns[2],
    Src.Vivify.fns[5], Src.Vivify.fns[6], Src.Vivify.fns[7],
    Src.Vivify.fns[8], Src.Vivify.fns[10], Src.Vivify.fns[11],
    Src.Vivify.fns[12], Src.Vivify.fns[15], Src.Vivify.fns[16],
    Src.Vivify.fns[21], Src.Vivify.fns[22], Src.Vivify.fns[23],
    Src.Vivify.fns[24], Src.Vivify.fns[25] ]

/-- The `17` V1 leaf `SpecEntry` rows from `Spec.Vivify.specs`, aligned 1:1 with `v1Fns`. -/
@[expose] public def v1Specs : List SpecEntry :=
  [ Spec.Vivify.specs[0], Spec.Vivify.specs[1], Spec.Vivify.specs[2],
    Spec.Vivify.specs[5], Spec.Vivify.specs[6], Spec.Vivify.specs[7],
    Spec.Vivify.specs[8], Spec.Vivify.specs[10], Spec.Vivify.specs[11],
    Spec.Vivify.specs[12], Spec.Vivify.specs[15], Spec.Vivify.specs[16],
    Spec.Vivify.specs[21], Spec.Vivify.specs[22], Spec.Vivify.specs[23],
    Spec.Vivify.specs[24], Spec.Vivify.specs[25] ]

public theorem v1Fns_subset : ∀ f ∈ v1Fns, f ∈ Src.Vivify.fns := by
  intro f hf
  simp only [v1Fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

public theorem specs_sigs : v1Specs.map SpecEntry.sig = v1Fns.map Fn.sig := rfl

public theorem cert : SegCert deps v1Fns v1Specs := by
  intro Γ hDeps hOwn
  have hAr : Γ.Sat Spec.Arena.specs := fun e he => hDeps e (by
    simp only [deps, List.mem_append]; exact Or.inl (Or.inl he))
  have hBt : Γ.Sat Spec.Backtrack.specs := fun e he => hDeps e (by
    simp only [deps, List.mem_append]; exact Or.inl (Or.inr he))
  have hNext := Spec.Arena.has_kissat_arena_next hAr
  have hBacktrack : Γ.Has "kissat_backtrack" Spec.Backtrack.backtrackSpec :=
    Env.Sat.has hBt
      (e := ⟨"kissat_backtrack", [i64, i64], [], Spec.Backtrack.backtrackSpec, true⟩)
      (by simp [Spec.Backtrack.specs]) (by xfree)
  have hPush : Γ.Has "kissat_push_watch" pushWatchSpec :=
    Env.Sat.has hDeps
      (e := ⟨"kissat_push_watch", [i64, i32, i32, i32, i32], [.bool], pushWatchSpec, true⟩)
      (by simp [deps]) pushWatchSpec_xfree
  have hUnw : Γ.Has "kissat_unwatch_large" unwatchLargeSpec :=
    Env.Sat.has hDeps
      (e := ⟨"kissat_unwatch_large", [i64, i32, i32], [], unwatchLargeSpec, true⟩)
      (by simp [deps]) unwatchLargeSpec_xfree
  have hUnreason : Γ.Has "kissat_vivify_unreason" vivUnreasonSpec :=
    Env.Sat.has hOwn (e := Spec.Vivify.specs[0]) (by simp [v1Specs]) vivUnreasonSpec_xfree
  have hRank : Γ.Has "kissat_vivify_watch_rank" vivWatchRankSpec :=
    Env.Sat.has hOwn (e := Spec.Vivify.specs[1]) (by simp [v1Specs]) vivWatchRankSpec_xfree
  have hSift : Γ.Has "kissat_vivify_sift_counts" vivSiftCountsSpec :=
    Env.Sat.has hOwn (e := Spec.Vivify.specs[15]) (by simp [v1Specs]) vivSiftCountsSpec_xfree
  have hSortCounts : Γ.Has "kissat_vivify_sort_by_counts" vivSortCountsSpec :=
    Env.Sat.has hOwn (e := Spec.Vivify.specs[16]) (by simp [v1Specs]) vivSortCountsSpec_xfree
  have hMatch : Γ.Has "kissat_vivify_tier_match" vivTierMatchSpec :=
    Env.Sat.has hOwn (e := Spec.Vivify.specs[21]) (by simp [v1Specs]) vivTierMatchSpec_xfree
  simp only [v1Fns, v1Specs, Src.Vivify.fns, Spec.Vivify.specs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_vivify_unreason_wp Γ hBacktrack⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_vivify_watch_rank_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_vivify_best_watch_wp Γ hRank⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_vivify_mark_garbage_wp Γ hUnreason hUnw⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_vivify_subsumes_binary_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_vivify_subsumes_clause_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_recompute_and_promote_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_vivify_best_implied_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_vivify_reestablish_wp Γ hBacktrack⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_vivify_instantiate_check_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_vivify_sift_counts_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_vivify_sort_by_counts_wp Γ hSift⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_vivify_tier_match_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_vivify_clear_tier_wp Γ hMatch hNext⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_vivify_collect_wp Γ hMatch hNext⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_vivify_sort_sift_wp Γ hSortCounts hRank hUnw hPush⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_vivify_sort_schedule_wp Γ⟩

end LeanQbe.T.Examples.Kissat.Proofs.VivifyV1
