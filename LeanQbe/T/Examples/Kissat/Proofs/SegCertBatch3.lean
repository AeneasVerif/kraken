/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Bump
public import LeanQbe.T.Examples.Kissat.Spec.Float64
public import LeanQbe.T.Examples.Kissat.Spec.Heap
public import LeanQbe.T.Examples.Kissat.Spec.Tiers
public import LeanQbe.T.Examples.Kissat.Spec.Bump
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.SubsystemCert
public import LeanQbe.T.Examples.Kissat.Src.Compact
public import LeanQbe.T.Examples.Kissat.Spec.Arena
public import LeanQbe.T.Examples.Kissat.Spec.Collect
public import LeanQbe.T.Examples.Kissat.Spec.Compact
public import LeanQbe.T.Examples.Kissat.Proofs.Compact.Callees
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Learn.Deps
public import LeanQbe.T.Examples.Kissat.Src.Decide
public import LeanQbe.T.Examples.Kissat.Spec.Limits
public import LeanQbe.T.Examples.Kissat.Spec.Decide
public import LeanQbe.T.Examples.Kissat.Proofs.Decide.Deps
public import LeanQbe.T.Examples.Kissat.Src.Definition
public import LeanQbe.T.Examples.Kissat.Spec.Definition
public import LeanQbe.T.Examples.Kissat.Spec.Kitten
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.FbCallees
public import LeanQbe.T.Examples.Kissat.Spec.Extend
public import LeanQbe.T.Examples.Kissat.Src.Extend
public import LeanQbe.T.Examples.Kissat.Src.Reorder
public import LeanQbe.T.Examples.Kissat.Spec.Reorder
public import LeanQbe.T.Examples.Kissat.Proofs.Reorder.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Reorder.Deps
public import LeanQbe.T.Examples.Kissat.Src.Substitute
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack
public import LeanQbe.T.Examples.Kissat.Spec.Clause
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch
public import LeanQbe.T.Examples.Kissat.Spec.Watch
public import LeanQbe.T.Examples.Kissat.Spec.Substitute
public import LeanQbe.T.Examples.Kissat.Proofs.Substitute.Deps
public import LeanQbe.T.Examples.Kissat.Src.Tiers
import LeanQbe.T.Examples.Kissat.Proofs.Bump.kissat_rescale_scores_impl
import LeanQbe.T.Examples.Kissat.Proofs.Bump.kissat_rescale_scores
import LeanQbe.T.Examples.Kissat.Proofs.Bump.kissat_bump_variable
import LeanQbe.T.Examples.Kissat.Proofs.Bump.kissat_bump_score_increment
import LeanQbe.T.Examples.Kissat.Proofs.Bump.kissat_reassign_queue_stamps
import LeanQbe.T.Examples.Kissat.Proofs.Bump.kissat_move_to_front
import LeanQbe.T.Examples.Kissat.Proofs.Bump.kissat_bump_queue_sift
import LeanQbe.T.Examples.Kissat.Proofs.Bump.kissat_sort_bump_queue
import LeanQbe.T.Examples.Kissat.Proofs.Bump.kissat_bump_analyzed
import LeanQbe.T.Examples.Kissat.Proofs.Compact.kissat_compacting
import LeanQbe.T.Examples.Kissat.Proofs.Compact.kissat_compact_flush_trail
import LeanQbe.T.Examples.Kissat.Proofs.Compact.kissat_compact_assign_map
import LeanQbe.T.Examples.Kissat.Proofs.Compact.kissat_compact_record_extend
import LeanQbe.T.Examples.Kissat.Proofs.Compact.kissat_compact_binaries
import LeanQbe.T.Examples.Kissat.Proofs.Compact.kissat_compact_arena
import LeanQbe.T.Examples.Kissat.Proofs.Compact.kissat_compact_variables
import LeanQbe.T.Examples.Kissat.Proofs.Compact.kissat_compact_queue_sift
import LeanQbe.T.Examples.Kissat.Proofs.Compact.kissat_compact_queue
import LeanQbe.T.Examples.Kissat.Proofs.Compact.kissat_compact_heap
import LeanQbe.T.Examples.Kissat.Proofs.Compact.kissat_compact
import LeanQbe.T.Examples.Kissat.Proofs.Lib.CertTactics
import LeanQbe.T.Examples.Kissat.Proofs.Decide.kissat_next_decision_variable
import LeanQbe.T.Examples.Kissat.Proofs.Decide.kissat_next_random_decision_level
import LeanQbe.T.Examples.Kissat.Proofs.Decide.kissat_next_random_decision
import LeanQbe.T.Examples.Kissat.Proofs.Decide.kissat_decide_core
import LeanQbe.T.Examples.Kissat.Proofs.Decide.kissat_decide
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_def_certify_unit
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_def_kitten_max_vars
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_def_kitten_add_ticks
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_def_kitten_watch
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_def_kitten_assign
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_def_kitten_mtf
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_def_kitten_backtrack
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_def_kitten_propagate
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_def_kitten_analyze_clause
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_def_kitten_analyze
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_def_kitten_solve
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_def_kitten_core
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_def_pick_random
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_def_kitten_shrink_and_shuffle
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_def_kitten_extract_and_solve
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_find_definition_dir
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_find_gates_dir
import LeanQbe.T.Examples.Kissat.Proofs.Extend.kissat_weaken_binary
import LeanQbe.T.Examples.Kissat.Proofs.Extend.kissat_weaken_clause
import LeanQbe.T.Examples.Kissat.Proofs.Extend.kissat_extend_stack
import LeanQbe.T.Examples.Kissat.Proofs.Extend.kissat_unpermute_model
import LeanQbe.T.Examples.Kissat.Proofs.Extend.kissat_extend
import LeanQbe.T.Examples.Kissat.Proofs.Reorder.kissat_reorder_sift
import LeanQbe.T.Examples.Kissat.Proofs.Reorder.kissat_reorder_impl
import LeanQbe.T.Examples.Kissat.Proofs.Reorder.kissat_reorder
import LeanQbe.T.Examples.Kissat.Proofs.Substitute.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Substitute.kissat_tarjan_pop_scc
import LeanQbe.T.Examples.Kissat.Proofs.Substitute.kissat_determine_representatives
import LeanQbe.T.Examples.Kissat.Proofs.Substitute.kissat_substitute_eliminate_vars
import LeanQbe.T.Examples.Kissat.Proofs.Substitute.kissat_substitute_binaries
import LeanQbe.T.Examples.Kissat.Proofs.Substitute.kissat_substitute_clauses
import LeanQbe.T.Examples.Kissat.Proofs.Substitute.kissat_substitute
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.kissat_tiers_init
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.kissat_tiers_ensure_init
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.kissat_add_ticks
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.kissat_sync_tier_limits
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.kissat_compute_tier_limits_mode
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.kissat_compute_and_set_tier_limits
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.kissat_update_tier_limits
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.kissat_record_glue_used
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.kissat_get_tier1_limit
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.kissat_get_tier2_limit
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.kissat_delaying
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.kissat_bump_delay
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.kissat_reduce_delay
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.kissat_get_watermark
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.kissat_set_watermark
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.kissat_decision_rate_init
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.kissat_decision_rate_update
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.kissat_decision_rate_allow

/-!
# Coalesced Kissat `SegCert` Aggregator Batch 3 (`Proofs.SegCertBatch3`)

Coalesces `FullLeaf`-only `SegCert` subsystem hubs preserving exact
`LeanQbe.T.Examples.Kissat.Proofs.<Sub>` namespaces and `deps`/`specs_sigs`/`cert`
declarations verbatim (`0` `Proof.*` imports, `0` `public section`,
`framecalc.check = true`).

Subsystems: `Bump`, `Compact`, `Decide`, `Definition`, `Extend`, `Reorder`, `Substitute`,
  `Tiers`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Bump

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Src.Bump
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Spec.Heap
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Bump

/-- Small-footprint upstream specification table covering all external callees of `Src.Bump`. -/
@[expose] public def deps : List SpecEntry :=
  Spec.Float64.specs ++ Spec.Heap.specs ++ Spec.Tiers.specs

public theorem specs_sigs :
    Spec.Bump.specs.map SpecEntry.sig = Src.Bump.fns.map Fn.sig := by
  decide

public theorem specs_nodup :
    (Spec.Bump.specs.map SpecEntry.name).Nodup := by
  decide

public theorem specs_noExit :
    Spec.Bump.specs.all SpecEntry.noExit = true := rfl

public theorem cert : SegCert deps Src.Bump.fns Spec.Bump.specs := by
  intro Γ hDeps hRows
  have hF64 : Γ.Sat Spec.Float64.specs := hDeps.left.left
  have hHeap : Γ.Sat Spec.Heap.specs := hDeps.left.right
  have hTiers : Γ.Sat Spec.Tiers.specs := hDeps.right
  have hAdd : Γ.Has "f64u_add" f64uAddSpec :=
    SpecTable.has_at hF64 3 rfl (by xfree)
  have hMul : Γ.Has "f64u_mul" f64uMulSpec :=
    SpecTable.has_at hF64 5 rfl (by xfree)
  have hDiv : Γ.Has "f64u_div" f64uDivSpec :=
    SpecTable.has_at hF64 6 rfl (by xfree)
  have hHeapUp : Γ.Has "kissat_bubble_up" bubbleUpSpec :=
    SpecTable.has_at hHeap 0 rfl (by xfree)
  have hDel : Γ.Has "kissat_delaying" delayingSpec :=
    SpecTable.has_at hTiers 10 rfl (by xfree)
  have hDr : Γ.Has "kissat_decision_rate_allow" decisionRateAllowSpec :=
    SpecTable.has_at hTiers 17 rfl (by xfree)
  have hBumpD : Γ.Has "kissat_bump_delay" bumpDelaySpec :=
    SpecTable.has_at hTiers 11 rfl (by xfree)
  have hRedD : Γ.Has "kissat_reduce_delay" reduceDelaySpec :=
    SpecTable.has_at hTiers 12 rfl (by xfree)
  have hImpl : Γ.Has "kissat_rescale_scores_impl" rescaleScoresImplSpec :=
    SpecTable.has_at hRows 0 rfl (by xfree)
  have hRescale : Γ.Has "kissat_rescale_scores" rescaleScoresSpec :=
    SpecTable.has_at hRows 1 rfl (by xfree)
  have hBumpVar : Γ.Has "kissat_bump_variable" bumpVariableSpec :=
    SpecTable.has_at hRows 2 rfl (by xfree)
  have hDecay : Γ.Has "kissat_bump_score_increment" bumpScoreIncrementSpec :=
    SpecTable.has_at hRows 3 rfl (by xfree)
  have hRen : Γ.Has "kissat_reassign_queue_stamps" reassignQueueStampsSpec :=
    SpecTable.has_at hRows 4 rfl (by xfree)
  have hMtf : Γ.Has "kissat_move_to_front" moveToFrontSpec :=
    SpecTable.has_at hRows 5 rfl (by xfree)
  have hSift : Γ.Has "kissat_bump_queue_sift" bumpQueueSiftSpec :=
    SpecTable.has_at hRows 6 rfl (by xfree)
  have hSort : Γ.Has "kissat_sort_bump_queue" sortBumpQueueSpec :=
    SpecTable.has_at hRows 7 rfl (by xfree)
  refine ⟨SpecEntry.Impl.of (kissat_rescale_scores_impl_wp Γ hMul hDiv), ?_⟩
  refine ⟨SpecEntry.Impl.of (kissat_rescale_scores_wp Γ hImpl), ?_⟩
  refine ⟨SpecEntry.Impl.of (kissat_bump_variable_wp Γ hAdd hHeapUp hRescale), ?_⟩
  refine ⟨SpecEntry.Impl.of (kissat_bump_score_increment_wp Γ hMul hRescale), ?_⟩
  refine ⟨SpecEntry.Impl.of (kissat_reassign_queue_stamps_wp Γ), ?_⟩
  refine ⟨SpecEntry.Impl.of (kissat_move_to_front_wp Γ hRen), ?_⟩
  refine ⟨SpecEntry.Impl.of (kissat_bump_queue_sift_wp Γ), ?_⟩
  refine ⟨SpecEntry.Impl.of (kissat_sort_bump_queue_wp Γ hSift), ?_⟩
  refine ⟨SpecEntry.Impl.of
    (kissat_bump_analyzed_wp Γ hDel hDr hBumpD hRedD hSort hMtf hBumpVar hDecay), trivial⟩

@[expose] public def subsysCert : SubsystemCert :=
  ⟨Src.Bump.fns, Spec.Bump.specs, deps, specs_sigs, specs_noExit, cert⟩

end LeanQbe.T.Examples.Kissat.Proofs.Bump

namespace LeanQbe.T.Examples.Kissat.Proofs.Compact

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Src.Compact
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Compact

/-- Small-footprint upstream specification table for all external callees of `Src.Compact.fns`. -/
@[expose] public def compactDeps : List SpecEntry :=
  Spec.Arena.specs ++
    [ ⟨"f64u_mul", [i64, i64], [i64], Spec.Float64.f64uMulSpec, true⟩
    , ⟨"f64u_div", [i64, i64], [i64], Spec.Float64.f64uDivSpec, true⟩
    , ⟨"f64u_from_u64", [i64], [i64], Spec.Float64.f64uFromU64Spec, true⟩
    , ⟨"f64u_to_u64", [i64], [i64], Spec.Float64.f64uToU64Spec, true⟩
    , ⟨"kissat_push_watch", [i64, i32, i32, i32, i32], [.bool], Dense.pushWatchSpec, true⟩
    , ⟨"kissat_push_heap", [i64, i32], [], Spec.Heap.pushHeapSpec, true⟩
    , ⟨"kissat_defrag_vectors", [i64], [], Learn.defragVectorsSpec, true⟩
    , ⟨"kissat_flush_trail", [i64], [i64], compactFlushSpec, true⟩
    , ⟨"kissat_mark_reason_clauses_impl", [i64, .bool], [], Spec.Collect.markReasonsSpec, true⟩
    , ⟨"kissat_rewatch_arena", [i64, i64], [.bool], Spec.Collect.rewatchArenaSpec, true⟩ ]

private theorem rewatchArenaSpec_xfree : Spec.XFree Spec.Collect.rewatchArenaSpec := by
  unfold Spec.Collect.rewatchArenaSpec Spec.Collect.rewatchArenaImplSpec
  xfree

/-- Signatures of `Spec.Compact.specs` match `Src.Compact.fns` 1-to-1. -/
public theorem specs_sigs :
    Spec.Compact.specs.map SpecEntry.sig = Src.Compact.fns.map Fn.sig := by
  decide

/-- Canonical segment certificate covering all `11` functions of `Kissat.Src.Compact`. -/
public theorem cert : SegCert compactDeps Src.Compact.fns Spec.Compact.specs := by
  intro Γ hDeps hOwn
  have hNext := SpecTable.has_at hDeps.left 0 rfl (fun _ _ _ _ _ h => h)
  have hExt := hDeps.right
  have hMul : Γ.Has "f64u_mul" Spec.Float64.f64uMulSpec :=
    SpecTable.has_at hExt 0 rfl (fun _ _ _ _ _ h => h)
  have hDiv : Γ.Has "f64u_div" Spec.Float64.f64uDivSpec :=
    SpecTable.has_at hExt 1 rfl (by xfree)
  have hFrom : Γ.Has "f64u_from_u64" Spec.Float64.f64uFromU64Spec :=
    SpecTable.has_at hExt 2 rfl (fun _ _ _ _ _ h => h)
  have hTo : Γ.Has "f64u_to_u64" Spec.Float64.f64uToU64Spec :=
    SpecTable.has_at hExt 3 rfl (by xfree)
  have hPush : Γ.Has "kissat_push_watch" Dense.pushWatchSpec :=
    SpecTable.has_at hExt 4 rfl Dense.pushWatchSpec_xfree
  have hPushHeap : Γ.Has "kissat_push_heap" Spec.Heap.pushHeapSpec :=
    SpecTable.has_at hExt 5 rfl (fun _ _ _ _ _ h => h)
  have hDefrag : Γ.Has "kissat_defrag_vectors" Learn.defragVectorsSpec :=
    SpecTable.has_at hExt 6 rfl Learn.defragVectorsSpec_xfree
  have hFlushExt : Γ.Has "kissat_flush_trail" compactFlushSpec :=
    SpecTable.has_at hExt 7 rfl (by xfree)
  have hMarkReasons : Γ.Has "kissat_mark_reason_clauses_impl" Spec.Collect.markReasonsSpec :=
    SpecTable.has_at hExt 8 rfl (by xfree)
  have hRewatch : Γ.Has "kissat_rewatch_arena" Spec.Collect.rewatchArenaSpec :=
    SpecTable.has_at hExt 9 rfl rewatchArenaSpec_xfree
  have hFl : Γ.Has "kissat_compact_flush_trail" Spec.Compact.compactFlushSpec :=
    SpecTable.has_at hOwn 1 rfl (by xfree)
  have hMp : Γ.Has "kissat_compact_assign_map" Spec.Compact.compactAssignMapSpec :=
    SpecTable.has_at hOwn 2 rfl (by xfree)
  have hRe : Γ.Has "kissat_compact_record_extend" Spec.Compact.compactRecordExtSpec :=
    SpecTable.has_at hOwn 3 rfl (by xfree)
  have hBn : Γ.Has "kissat_compact_binaries" Spec.Compact.compactBinsSpec :=
    SpecTable.has_at hOwn 4 rfl (by xfree)
  have hAr : Γ.Has "kissat_compact_arena" Spec.Compact.compactArenaSpec :=
    SpecTable.has_at hOwn 5 rfl (by xfree)
  have hVr : Γ.Has "kissat_compact_variables" Spec.Compact.compactVarsSpec :=
    SpecTable.has_at hOwn 6 rfl (by xfree)
  have hSiftQ : Γ.Has "kissat_compact_queue_sift" Spec.Compact.compactSiftQSpec :=
    SpecTable.has_at hOwn 7 rfl (by xfree)
  have hQu : Γ.Has "kissat_compact_queue" Spec.Compact.compactQueueSpec :=
    SpecTable.has_at hOwn 8 rfl (by xfree)
  have hHp : Γ.Has "kissat_compact_heap" Spec.Compact.compactHeapSpec :=
    SpecTable.has_at hOwn 9 rfl (by xfree)
  simp only [Src.Compact.fns, compact_fns, Spec.Compact.specs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact SpecEntry.Impl.of (kissat_compacting_wp Γ hMul hDiv hFrom hTo)
  · exact SpecEntry.Impl.of (kissat_compact_flush_trail_wp Γ hFlushExt)
  · exact SpecEntry.Impl.of (kissat_compact_assign_map_wp Γ)
  · exact SpecEntry.Impl.of (kissat_compact_record_extend_wp Γ)
  · exact SpecEntry.Impl.of (kissat_compact_binaries_wp Γ)
  · exact SpecEntry.Impl.of (kissat_compact_arena_wp Γ hNext hPush)
  · exact SpecEntry.Impl.of (kissat_compact_variables_wp Γ)
  · exact SpecEntry.Impl.of (kissat_compact_queue_sift_wp Γ)
  · exact SpecEntry.Impl.of (kissat_compact_queue_wp Γ hSiftQ)
  · exact SpecEntry.Impl.of (kissat_compact_heap_wp Γ hPushHeap)
  · exact SpecEntry.Impl.of
      (kissat_compact_wp Γ hFl hMp hRe hMarkReasons hBn hDefrag hAr hVr hQu hHp hRewatch)

public theorem specs_noExit : Spec.Compact.specs.all SpecEntry.noExit = true := rfl

@[expose] public def subsysCert : SubsystemCert :=
  ⟨Src.Compact.fns, Spec.Compact.specs, compactDeps, specs_sigs, specs_noExit, cert⟩

end LeanQbe.T.Examples.Kissat.Proofs.Compact

namespace LeanQbe.T.Examples.Kissat.Proofs.Decide

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Src.Decide
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Heap
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Decide

/-- Downstream callee specification environment required by `Proofs.Decide.cert`. -/
public abbrev deps : List SpecEntry :=
  Spec.Float64.specs ++ Spec.Limits.specs ++ Spec.Heap.specs ++ Spec.Tiers.specs ++
    [⟨"kissat_assign", [i64, i32, i32], [], assignSpec, true⟩]

public theorem specs_nodup : (Spec.Decide.specs.map SpecEntry.name).Nodup := by decide

public theorem specs_noExit : Spec.Decide.specs.all SpecEntry.noExit = true := rfl

public theorem specs_sigs :
    Spec.Decide.specs.map SpecEntry.sig = Src.Decide.fns.map Fn.sig := rfl

/-- Canonical segment certificate for `Kissat.Src.Decide` (`5` functions). -/
public theorem cert : SegCert deps Src.Decide.fns Spec.Decide.specs := by
  intro Γ hdeps hrows
  have hF64 : Γ.Sat Spec.Float64.specs := by sat_proj hdeps
  have hLim : Γ.Sat Spec.Limits.specs := by sat_proj hdeps
  have hHp : Γ.Sat Spec.Heap.specs := by sat_proj hdeps
  have hTi : Γ.Sat Spec.Tiers.specs := by sat_proj hdeps
  have hLog10 : Γ.Has "f64u_log10_u64" Spec.Float64.f64uLog10U64Spec :=
    SpecTable.has_at hF64 12 rfl (by xfree)
  have hMul : Γ.Has "f64u_mul" Spec.Float64.f64uMulSpec := SpecTable.has_at hF64 5 rfl (by xfree)
  have hToU64 : Γ.Has "f64u_to_u64" Spec.Float64.f64uToU64Spec :=
    SpecTable.has_at hF64 9 rfl (by xfree)
  have hLcg : Γ.Has "kissat_lcg_next" lcgNextSpec := SpecTable.has_at hLim 10 rfl (by xfree)
  have hGet64 : Γ.Has "kissat_ext_get64" extGet64Spec := SpecTable.has_at hLim 11 rfl (by xfree)
  have hSet64 : Γ.Has "kissat_ext_set64" extSet64Spec := SpecTable.has_at hLim 12 rfl (by xfree)
  have hMode : Γ.Has "kissat_mode_state_init" modeStateInitSpec :=
    SpecTable.has_at hLim 15 rfl (by xfree)
  have hPop : Γ.Has "kissat_pop_heap" Spec.Heap.popHeapSpec :=
    SpecTable.has_at hHp 3 rfl (by xfree)
  have hDrInit : Γ.Has "kissat_decision_rate_init" Spec.Tiers.decisionRateInitSpec :=
    SpecTable.has_at hTi 15 rfl (by xfree)
  have hAssign : Γ.Has "kissat_assign" assignSpec :=
    SpecTable.has_at hdeps.right 0 rfl assignSpec_xfree
  have hNext : Γ.Has "kissat_next_decision_variable" nextDecVarSpec :=
    SpecTable.has_at hrows 0 rfl (by xfree)
  have hRandLvl : Γ.Has "kissat_next_random_decision_level" randecVarLvlSpec :=
    SpecTable.has_at hrows 1 rfl (by xfree)
  have hRand : Γ.Has "kissat_next_random_decision" randecVarSpec :=
    SpecTable.has_at hrows 2 rfl (by xfree)
  have hCore : Γ.Has "kissat_decide_core" decideCoreSpec :=
    SpecTable.has_at hrows 3 rfl (by xfree)
  exact ⟨SpecEntry.Impl.of (kissat_next_decision_variable_wp Γ hPop),
         SpecEntry.Impl.of (kissat_next_random_decision_level_wp Γ hMode hGet64 hSet64
           hLog10 hToU64 hMul hLcg),
         SpecEntry.Impl.of (kissat_next_random_decision_wp Γ hRandLvl),
         SpecEntry.Impl.of (kissat_decide_core_wp Γ hRand hNext hAssign),
         SpecEntry.Impl.of (kissat_decide_wp Γ hCore hDrInit),
         ⟨⟩⟩

@[expose] public def subsysCert : SubsystemCert :=
  ⟨Src.Decide.fns, Spec.Decide.specs, deps, specs_sigs, specs_noExit, cert⟩

end LeanQbe.T.Examples.Kissat.Proofs.Decide

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Src.Definition
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Spec.Kitten

/-- Small-footprint upstream specification table covering all `8` external callees of
`Src.Definition`. -/
@[expose] public def deps : List SpecEntry :=
  [ ⟨"kitten_max_vars", [i64], [i64], kittenMaxVarsSpec, true⟩
  , ⟨"kissat_assign_at_level", [i64, i32, i32, i32], [], assignAtLevel0Spec, true⟩
  , ⟨"kitten_init", [i64, i32], [], kittenInitUnitSpec, true⟩
  , ⟨"kitten_add_clause", [i64, i64, i32], [.bool], kittenAddClauseUnitSpec, true⟩
  , ⟨"kitten_solve", [i64, i64], [i64], kittenSolveUnitSpec, true⟩
  , ⟨"kissat_find_equivalence_gate_dir", [i64, i32, i32, .bool], [.bool],
      findEquivGateDirM8SpecWith defGatesEmpFrame, true⟩
  , ⟨"kissat_find_and_gate", [i64, i32, i32, i32], [.bool],
      findAndGateM8BveSpecWith defGatesEmpFrame, true⟩
  , ⟨"kissat_find_ite_gate_side", [i64, i32, i32, i32, .bool], [.bool],
      findIteGateSideM8SpecWith defGatesEmpFrame, true⟩ ]

public theorem specs_sigs :
    Spec.Definition.specs.map SpecEntry.sig = Src.Definition.fns.map Fn.sig := by
  decide

public theorem specs_nodup :
    (Spec.Definition.specs.map SpecEntry.name).Nodup := by
  decide

public theorem specs_noExit :
    Spec.Definition.specs.all SpecEntry.noExit = true := rfl

public theorem deps_nodup :
    (deps.map SpecEntry.name).Nodup := by
  decide

/-- Top-level segmented soundness certificate for `Src.Definition` (`17` functions, `8` deps). -/
public theorem cert : SegCert deps Src.Definition.fns Spec.Definition.specs := by
  intro Γ hDeps hOwn
  have hKMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec :=
    SpecTable.has_at hDeps 0 rfl (by unfold kittenMaxVarsSpec; xfree)
  have hAssignLvl0 : Γ.Has "kissat_assign_at_level" assignAtLevel0Spec :=
    SpecTable.has_at hDeps 1 rfl (by unfold assignAtLevel0Spec; xfree)
  have hKInit : Γ.Has "kitten_init" kittenInitUnitSpec :=
    SpecTable.has_at hDeps 2 rfl (by unfold kittenInitUnitSpec; xfree)
  have hKAdd : Γ.Has "kitten_add_clause" kittenAddClauseUnitSpec :=
    SpecTable.has_at hDeps 3 rfl (by unfold kittenAddClauseUnitSpec; xfree)
  have hKSolve : Γ.Has "kitten_solve" kittenSolveUnitSpec :=
    SpecTable.has_at hDeps 4 rfl (by unfold kittenSolveUnitSpec; xfree)
  have hEqDir : Γ.Has "kissat_find_equivalence_gate_dir"
      (findEquivGateDirM8SpecWith defGatesEmpFrame) :=
    SpecTable.has_at hDeps 5 rfl (findEquivGateDirM8SpecWith_xfree _)
  have hAnd : Γ.Has "kissat_find_and_gate" (findAndGateM8BveSpecWith defGatesEmpFrame) :=
    SpecTable.has_at hDeps 6 rfl (findAndGateM8BveSpecWith_xfree _)
  have hIte : Γ.Has "kissat_find_ite_gate_side"
      (findIteGateSideM8SpecWith defGatesEmpFrame) :=
    SpecTable.has_at hDeps 7 rfl (findIteGateSideM8SpecWith_xfree _)
  have hDefMaxV : Γ.Has "kissat_def_kitten_max_vars" defKittenMaxVarsSpec :=
    SpecTable.has_at hOwn 1 rfl (by unfold defKittenMaxVarsSpec; xfree)
  have hTicks : Γ.Has "kissat_def_kitten_add_ticks" defKittenAddTicksSpec :=
    SpecTable.has_at hOwn 2 rfl (by unfold defKittenAddTicksSpec; xfree)
  have hWatch : Γ.Has "kissat_def_kitten_watch" defKittenWatchSpec :=
    SpecTable.has_at hOwn 3 rfl (by unfold defKittenWatchSpec; xfree)
  have hAssign : Γ.Has "kissat_def_kitten_assign" defKittenAssignSpec :=
    SpecTable.has_at hOwn 4 rfl (by unfold defKittenAssignSpec; xfree)
  have hMtf : Γ.Has "kissat_def_kitten_mtf" defKittenMtfSpec :=
    SpecTable.has_at hOwn 5 rfl (by unfold defKittenMtfSpec; xfree)
  have hBt : Γ.Has "kissat_def_kitten_backtrack" defKittenBacktrackSpec :=
    SpecTable.has_at hOwn 6 rfl (by unfold defKittenBacktrackSpec; xfree)
  have hProp : Γ.Has "kissat_def_kitten_propagate" defKittenPropagateSpec :=
    SpecTable.has_at hOwn 7 rfl (by unfold defKittenPropagateSpec; xfree)
  have hAnaCl : Γ.Has "kissat_def_kitten_analyze_clause" defKittenAnalyzeClauseSpec :=
    SpecTable.has_at hOwn 8 rfl (by unfold defKittenAnalyzeClauseSpec; xfree)
  have hAna : Γ.Has "kissat_def_kitten_analyze" defKittenAnalyzeSpec :=
    SpecTable.has_at hOwn 9 rfl (by unfold defKittenAnalyzeSpec; xfree)
  have hSolve : Γ.Has "kissat_def_kitten_solve" defKittenSolveSpec :=
    SpecTable.has_at hOwn 10 rfl (by unfold defKittenSolveSpec; xfree)
  have hCore : Γ.Has "kissat_def_kitten_core" defKittenCoreSpec :=
    SpecTable.has_at hOwn 11 rfl (by unfold defKittenCoreSpec; xfree)
  have hRand : Γ.Has "kissat_def_pick_random" defPickRandomSpec :=
    SpecTable.has_at hOwn 12 rfl (by unfold defPickRandomSpec; xfree)
  have hShrink : Γ.Has "kissat_def_kitten_shrink_and_shuffle" defKittenShrinkAndShuffleSpec :=
    SpecTable.has_at hOwn 13 rfl (by unfold defKittenShrinkAndShuffleSpec; xfree)
  have hExtract :
      Γ.Has "kissat_def_kitten_extract_and_solve" defKittenExtractAndSolveSpec :=
    SpecTable.has_at hOwn 14 rfl (by unfold defKittenExtractAndSolveSpec; xfree)
  have hFindDefDir : Γ.Has "kissat_find_definition_dir" findDefinitionDirSpec :=
    SpecTable.has_at hOwn 15 rfl (by unfold findDefinitionDirSpec; xfree)
  simp only [Src.Definition.fns, Spec.Definition.specs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_def_certify_unit_wp Γ hKMaxV hKInit hKAdd hKSolve hAssignLvl0⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_def_kitten_max_vars_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_def_kitten_add_ticks_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_def_kitten_watch_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_def_kitten_assign_wp Γ hTicks⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_def_kitten_mtf_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_def_kitten_backtrack_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_def_kitten_propagate_wp Γ hTicks hAssign⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_def_kitten_analyze_clause_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_def_kitten_analyze_wp Γ hTicks hAnaCl hBt hMtf hWatch hAssign⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_def_kitten_solve_wp Γ hBt hAssign hProp hAna⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_def_kitten_core_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_def_pick_random_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_def_kitten_shrink_and_shuffle_wp Γ hWatch hRand hSolve hCore⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_def_kitten_extract_and_solve_wp Γ hDefMaxV hWatch hSolve hCore⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_find_definition_dir_wp Γ hDefMaxV hExtract hShrink hAssignLvl0⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_find_gates_dir_wp Γ hEqDir hAnd hIte hFindDefDir⟩

@[expose] public def subsysCert : SubsystemCert :=
  ⟨Src.Definition.fns, Spec.Definition.specs, deps, specs_sigs, specs_noExit, cert⟩

end LeanQbe.T.Examples.Kissat.Proofs.Definition

namespace LeanQbe.T.Examples.Kissat.Proofs.Extend

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Src.Extend

public theorem specs_sigs : Spec.Extend.specs.map SpecEntry.sig = Src.Extend.fns.map Fn.sig :=
  rfl

public theorem cert : SegCert ([] : List SpecEntry) Src.Extend.fns Spec.Extend.specs := by
  intro Γ _ hOwn
  have hStack : Γ.Has "kissat_extend_stack" Spec.Extend.extendStackSpec :=
    SpecTable.has_at hOwn 2 rfl (by xfree)
  have hUnperm : Γ.Has "kissat_unpermute_model" Spec.Extend.unpermuteModelSpec :=
    SpecTable.has_at hOwn 3 rfl (by xfree)
  simp only [TableImpl, Src.Extend.fns, Src.Extend.extend_fns, Spec.Extend.specs]
  refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_weaken_binary_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_weaken_clause_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_extend_stack_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_unpermute_model_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_extend_wp Γ hStack hUnperm⟩

public theorem specs_noExit : Spec.Extend.specs.all SpecEntry.noExit = true := rfl

@[expose] public def subsysCert : SubsystemCert :=
  ⟨Src.Extend.fns, Spec.Extend.specs, [], specs_sigs, specs_noExit, cert⟩

end LeanQbe.T.Examples.Kissat.Proofs.Extend

namespace LeanQbe.T.Examples.Kissat.Proofs.Reorder

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Src.Reorder
open LeanQbe.T.Examples.Kissat.Spec.Reorder

/-- Canonical external dependencies required by `Kissat.Src.Reorder`:
`Float64`, `Arena`, local small-footprint `kissat_rescale_scores`, and `Heap`. -/
@[expose] public def deps : List SpecEntry :=
  Spec.Float64.specs ++ Spec.Arena.specs ++
    [ ⟨"kissat_rescale_scores", [i64], [], rescaleScoresSpec, true⟩
    , ⟨"kissat_move_to_front", [i64, i32], [], Spec.Bump.moveToFrontSpec, true⟩ ] ++
    Spec.Heap.specs

public theorem specs_nodup : (Spec.Reorder.specs.map SpecEntry.name).Nodup := by decide

public theorem specs_noExit : Spec.Reorder.specs.all SpecEntry.noExit = true := rfl

public theorem specs_sigs :
    Spec.Reorder.specs.map SpecEntry.sig = Src.Reorder.fns.map Fn.sig := by
  decide

/-- Canonical `FrameCalc` segment certificate for `Kissat.Src.Reorder.fns`. -/
public theorem cert : SegCert deps Src.Reorder.fns Spec.Reorder.specs := by
  intro Γ hdeps hrows
  have hAdd : Γ.Has "f64u_add" Spec.Float64.f64uAddSpec :=
    SpecTable.has_at hdeps.left.left.left 3 rfl (by xfree)
  have hMul : Γ.Has "f64u_mul" Spec.Float64.f64uMulSpec :=
    SpecTable.has_at hdeps.left.left.left 5 rfl (by xfree)
  have hArenaNext := SpecTable.has_at hdeps.left.left.right 0 rfl (fun _ _ _ _ _ h => h)
  have hRescale : Γ.Has "kissat_rescale_scores" rescaleScoresSpec :=
    SpecTable.has_at hdeps.left.right 0 rfl rescaleScoresSpec_xfree
  have hMtf : Γ.Has "kissat_move_to_front" Spec.Bump.moveToFrontSpec :=
    SpecTable.has_at hdeps.left.right 1 rfl (by xfree)
  have hHeapUp : Γ.Has "kissat_bubble_up" Spec.Heap.bubbleUpSpec :=
    SpecTable.has_at hdeps.right 0 rfl (by xfree)
  have hSift : Γ.Has "kissat_reorder_sift" reorderSiftSpec :=
    SpecTable.has_at hrows 0 rfl (by xfree)
  have hImpl : Γ.Has "kissat_reorder_impl" reorderImplSpec :=
    SpecTable.has_at hrows 1 rfl (by xfree)
  unfold Src.Reorder.fns Spec.Reorder.specs
  exact ⟨SpecEntry.Impl.of (kissat_reorder_sift_wp Γ),
         SpecEntry.Impl.of
           (kissat_reorder_impl_wp hAdd hMul hArenaNext hRescale hHeapUp hSift hMtf),
         SpecEntry.Impl.of (kissat_reorder_wp Γ hImpl),
         ⟨⟩⟩

@[expose] public def subsysCert : SubsystemCert :=
  ⟨Src.Reorder.fns, Spec.Reorder.specs, deps, specs_sigs, specs_noExit, cert⟩

end LeanQbe.T.Examples.Kissat.Proofs.Reorder

namespace LeanQbe.T.Examples.Kissat.Proofs.Substitute

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src.Substitute
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Extend
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Substitute
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-- Small-footprint upstream specification table covering all external callees of
`Src.Substitute`. -/
@[expose] public def deps : List SpecEntry :=
  Spec.Arena.specs ++ Spec.Extend.specs ++ Spec.Clause.specs ++ Spec.Watch.specs ++
    Spec.Collect.specs ++ Spec.PropSearch.specs ++ Spec.Float64.specs ++ Spec.Tiers.specs ++
    [ ⟨"kissat_deactivate_variable", [i64, i32, i32], [],
        Spec.Backtrack.kissatDeactivateVariableSpec, true⟩
    , ⟨"kissat_backtrack", [i64, i64], [], substBacktrackSpec, true⟩ ]

public theorem specs_sigs :
    Spec.Substitute.specs.map SpecEntry.sig = Src.Substitute.fns.map Fn.sig := by
  decide

public theorem specs_nodup :
    (Spec.Substitute.specs.map SpecEntry.name).Nodup := by
  decide

public theorem specs_noExit :
    Spec.Substitute.specs.all SpecEntry.noExit = true := rfl

private theorem tarjanSccCall_of_spec :
    (tarjanSccCallSpecWith substEmpFrame).Le tarjanSccSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, vs, R, hb, hlen, hsp, hwat, hl0, hm, hQ⟩
  have hm1 := substMem_carve_sub substArrs_nodup tarjanScc_sub_subst tarjanSccArrs_nodup
    hp h vs (substEmpFrame hp h ⋆ R) (by simpa only [sep_assoc] using hm)
  refine ⟨F_cur, h, vs.arena, vs,
    ArrSet h (substArrs.filter (· ∉ tarjanSccArrs)) vs ⋆ substEmpFrame hp h ⋆ R,
    hb.dense, arrLensOk_mono tarjanScc_sub_subst hlen,
    (by have hw := hsp.witness.watches; rw [hsp.dense_zero] at hw; exact hw),
    hsp.witness.inconsistent_sound, by simpa only [sep_assoc] using hm1, ?_⟩
  intro r tc' inc' rsz' asz' repr' tmk' trc' ws1' ws2' wsort' sstk' m' _ _ hl' hr_eq hr_le
    hincu hus hrep _ hm'
  let h' := (((h.set_tmp_cnt tc').set_inconsistent inc').set_res_sz rsz').set_ant_sz asz'
  let vs' : ArrVals :=
    { vs with
      repr := repr', tarjan_mark := tmk', tarjan_reach := trc'
      work_stk1 := ws1', work_stk2 := ws2', wsort := wsort', shrink_stk := sstk' }
  have hfr : DenseHdrFrame h h' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hm2 := substMem_merge_sub substArrs_nodup tarjanScc_sub_subst tarjanSccArrs_nodup
    hp (h := h) (h' := h') rfl (vs := vs) (vs' := vs') (Rest := substEmpFrame hp h ⋆ R)
    (by simpa only [sep_assoc] using hm')
  have hvs_eq : mergeArrVals tarjanSccArrs vs' vs = vs' := by cases vs; rfl
  rw [hvs_eq] at hm2
  have hw' : CoreWitnessInv F0 F_cur h' vs' :=
    { hsp.witness with inconsistent_sound := hincu }
  have hsp' : SubstSparseInvW F0 F_cur h' vs' :=
    { hsp with witness := hw' }
  have hlen' : ArrLensOk h' substArrs vs' := by
    have hmrg := arrLensOk_merge_sub (h := h) (h' := h') (sub := tarjanSccArrs) rfl hl' hlen
    rwa [hvs_eq] at hmrg
  refine hQ r h' vs' m' (substHdrFrame_of_dense hfr)
    (substHdrBounds_of_denseFrame hfr { hb.dense with } hb) hlen' hsp'
    (denseWatchLargeOk_congr hwat rfl rfl rfl rfl rfl rfl rfl)
    hl0 rfl hr_le hus hrep (fun hpre l hl => hpre l hl) rfl ?_
  dsimp only [substEmpFrame] at hm2 ⊢; rwa [Std.ExtHashMap.sep_assoc]

private theorem substElimVarsCall_of_spec :
    (substElimVarsCallSpecWith substEmpFrame).Le substElimVarsSpec := by
  rintro ⟨hp, ucnt, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, h, ext, vs, R, hm6, hb, hlen, hsp, hwat, hl0, hrep, huc, hm, hQ⟩
  have hm1 := substM6Mem_carve_sub substArrs_nodup substElim_sub_subst substElimArrs_nodup
    hp h ext vs (substEmpFrame hp h ⋆ R) (by simpa only [sep_assoc] using hm)
  refine ⟨F0, F_cur, h, ext, vs,
    ArrSet h (substArrs.filter (· ∉ substElimArrs)) vs ⋆ substEmpFrame hp h ⋆ R,
    hm6, hb, arrLensOk_mono substElim_sub_subst hlen,
    ⟨hsp.witness, hl0, hsp.arena_nodup, hsp.dense_zero⟩, hwat, hrep, huc,
    by simpa only [sep_assoc] using hm1, ?_⟩
  intro ok h' ext' vs' m' hm6' hm6r' hfr' hb' hlen' hcore' hwat' hfl' hal' hfrd' hrefs' hrep' hfail
    hnol hgu hm'
  let vs'' := mergeArrVals substElimArrs vs' vs
  have hm2 := substM6Mem_merge_sub substArrs_nodup substElim_sub_subst substElimArrs_nodup
    hp hfr'.cfg (Rest := substEmpFrame hp h ⋆ R) (by simpa only [sep_assoc] using hm')
  have e_wv : vs''.watch_vec = vs'.watch_vec := mergeArrVals_mem (a := .watch_vec) (by decide)
  have e_ar : vs''.arena = vs'.arena := mergeArrVals_mem (a := .arena) (by decide)
  have e_ws : vs''.watch_stk = vs'.watch_stk := mergeArrVals_mem (a := .watch_stk) (by decide)
  have hw'' : CoreWitnessInv F0 F_cur h' vs'' :=
    coreWitnessInv_congr_vals
      (mergeArrVals_mem (a := .values) (by decide)) (mergeArrVals_mem (a := .level) (by decide))
      (mergeArrVals_mem (a := .reason) (by decide)) (mergeArrVals_mem (a := .trail) (by decide))
      (mergeArrVals_mem (a := .trail_pos) (by decide))
      (mergeArrVals_mem (a := .frame_trail) (by decide)) e_wv e_ar e_ws hcore'.witness
  have hwat'' : DenseWatchLargeOk h' vs'' :=
    denseWatchLargeOk_congr hwat' rfl rfl rfl rfl e_ar e_wv e_ws
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfr'.cfg
  have hlm'' : vs''.lit_mark = vs.lit_mark := mergeArrVals_not_mem (a := .lit_mark) (by decide)
  have hll'' : vs''.last_learned = vs.last_learned :=
    mergeArrVals_not_mem (a := .last_learned) (by decide)
  have hrp'' : vs''.repr = vs'.repr := mergeArrVals_mem (a := .repr) (by decide)
  have hgu'' : vs''.glue_used = vs'.glue_used := mergeArrVals_mem (a := .glue_used) (by decide)
  have hsp'' : SubstSparseInvW F0 F_cur h' vs'' :=
    { witness := hw''
      lit_mark_zero := fun l hl => by rw [hlm'']; exact hsp.lit_mark_zero l (hmv ▸ hl)
      arena_nodup := by rw [e_ar]; exact hcore'.arena_nodup
      last_learned := by rw [e_ar, hll'']; exact lastLearnedWf_of_refs_eq hrefs' hsp.last_learned
      first_red_ok := by
        rw [FirstReducibleOk, e_ar]; exact firstReducibleOk_of_refs_eq hfrd' hrefs' hsp.first_red_ok
      dense_zero := hcore'.dense_zero }
  refine hQ ok h' ext' vs'' m' hm6' hm6r' hfr' hb'
    (arrLensOk_merge_sub hfr'.cfg hlen' hlen) hsp'' hwat'' hcore'.cur_level_zero hfl'
    (by rw [hrp'']; exact hrep') hfail
    (fun hpre l hl => by rw [e_ws, e_wv]; exact hnol hpre l hl)
    (by rw [hgu'']; exact hgu) ?_
  dsimp only [substEmpFrame] at hm2 ⊢; rwa [Std.ExtHashMap.sep_assoc]

private theorem substBinsCall_of_spec :
    (substBinsCallSpecWith substEmpFrame).Le substBinsSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, ext, vs, R, hm6, hb, hlen, hsp, hwat, hl0, hrep, hm, hQ⟩
  have hm1 := substM6Mem_carve_sub substArrs_nodup substBins_sub_subst substBinsArrs_nodup
    hp h ext vs (substEmpFrame hp h ⋆ R) (by simpa only [sep_assoc] using hm)
  refine ⟨F0, F_cur, h, ext, vs,
    ArrSet h (substArrs.filter (· ∉ substBinsArrs)) vs ⋆ substEmpFrame hp h ⋆ R,
    hm6, hb, arrLensOk_mono substBins_sub_subst hlen,
    ⟨⟨hsp.witness, hl0, hsp.arena_nodup, hsp.dense_zero⟩, hsp.lit_mark_zero⟩, hwat, hrep,
    by simpa only [sep_assoc] using hm1, ?_⟩
  intro ok h' ext' vs' m' hm6' hm6r' hfr' hb' hlen' hrw' hwat' hfl' hal' hfrd' har' hrep' hfail
    hnol hgu hm'
  let vs'' := mergeArrVals substBinsArrs vs' vs
  have hm2 := substM6Mem_merge_sub substArrs_nodup substBins_sub_subst substBinsArrs_nodup
    hp hfr'.cfg (Rest := substEmpFrame hp h ⋆ R) (by simpa only [sep_assoc] using hm')
  have e_wv : vs''.watch_vec = vs'.watch_vec := mergeArrVals_mem (a := .watch_vec) (by decide)
  have e_ar : vs''.arena = vs'.arena := mergeArrVals_mem (a := .arena) (by decide)
  have e_ws : vs''.watch_stk = vs'.watch_stk := mergeArrVals_mem (a := .watch_stk) (by decide)
  have hw'' : CoreWitnessInv F0 F_cur h' vs'' :=
    coreWitnessInv_congr_vals
      (mergeArrVals_mem (a := .values) (by decide)) (mergeArrVals_mem (a := .level) (by decide))
      (mergeArrVals_mem (a := .reason) (by decide)) (mergeArrVals_mem (a := .trail) (by decide))
      (mergeArrVals_mem (a := .trail_pos) (by decide))
      (mergeArrVals_mem (a := .frame_trail) (by decide)) e_wv e_ar e_ws hrw'.core.witness
  have hwat'' : DenseWatchLargeOk (h'.set_oom 1#64) vs'' :=
    denseWatchLargeOk_congr hwat' rfl rfl rfl rfl e_ar e_wv e_ws
  have hlm'' : vs''.lit_mark = vs'.lit_mark := mergeArrVals_mem (a := .lit_mark) (by decide)
  have hll'' : vs''.last_learned = vs.last_learned :=
    mergeArrVals_not_mem (a := .last_learned) (by decide)
  have hrp'' : vs''.repr = vs'.repr := mergeArrVals_mem (a := .repr) (by decide)
  have hgu'' : vs''.glue_used = vs'.glue_used := mergeArrVals_mem (a := .glue_used) (by decide)
  have hsp'' : SubstSparseInvW F0 F_cur h' vs'' :=
    { witness := hw''
      lit_mark_zero := by rw [hlm'']; exact hrw'.lit_mark_zero
      arena_nodup := by rw [e_ar]; exact hrw'.core.arena_nodup
      last_learned := by rw [e_ar, hll'']; exact lastLearnedWf_of_refs_eq har' hsp.last_learned
      first_red_ok := by
        rw [FirstReducibleOk, e_ar]; exact firstReducibleOk_of_refs_eq hfrd' har' hsp.first_red_ok
      dense_zero := hrw'.core.dense_zero }
  refine hQ ok h' ext' vs'' m' hm6' hm6r' (substHdrFrame_of_dense hfr') hb'
    (arrLensOk_merge_sub hfr'.cfg hlen' hlen) hsp'' hwat''
    hrw'.core.cur_level_zero hfl' (by rw [hrp'']; exact hrep') hfail
    (fun hok hoom l hl => by rw [e_ws, e_wv]; exact hnol hok hoom l hl)
    (by rw [hgu'']; exact hgu) ?_
  dsimp only [substEmpFrame] at hm2 ⊢; rwa [Std.ExtHashMap.sep_assoc]

private theorem substClausesCall_of_spec :
    (substClausesCallSpecWith substEmpFrame).Le substClausesSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, h, ext, vs, R, hm6, hb, hlen, hsp, hwat, hnol0, hl0, hrep, hm, hQ⟩
  have hm1 := substM6Mem_carve_sub substArrs_nodup substClauses_sub_subst substClausesArrs_nodup
    hp h ext vs (substEmpFrame hp h ⋆ R) (by simpa only [sep_assoc] using hm)
  refine ⟨F0, F_cur, h, ext, vs,
    ArrSet h (substArrs.filter (· ∉ substClausesArrs)) vs ⋆ substEmpFrame hp h ⋆ R,
    hm6, hb, arrLensOk_mono substClauses_sub_subst hlen,
    ⟨⟨hsp.witness, hl0, hsp.arena_nodup, hsp.dense_zero⟩, hsp.lit_mark_zero⟩, hwat, hnol0, hrep,
    by simpa only [sep_assoc] using hm1, ?_⟩
  intro ok h' ext' vs' m' hm6' hm6r' hfr' hb' hlen' hrw' hwat' hfl' _ hfrd' hrefs' hrep' hfail
    hnol hgu hm'
  let vs'' := mergeArrVals substClausesArrs vs' vs
  have hm2 := substM6Mem_merge_sub substArrs_nodup substClauses_sub_subst substClausesArrs_nodup
    hp hfr'.cfg (Rest := substEmpFrame hp h ⋆ R) (by simpa only [sep_assoc] using hm')
  have e_wv : vs''.watch_vec = vs'.watch_vec := mergeArrVals_mem (a := .watch_vec) (by decide)
  have e_ar : vs''.arena = vs'.arena := mergeArrVals_mem (a := .arena) (by decide)
  have e_ws : vs''.watch_stk = vs'.watch_stk := mergeArrVals_mem (a := .watch_stk) (by decide)
  have hw'' : CoreWitnessInv F0 F_cur h' vs'' :=
    coreWitnessInv_congr_vals
      (mergeArrVals_mem (a := .values) (by decide)) (mergeArrVals_mem (a := .level) (by decide))
      (mergeArrVals_mem (a := .reason) (by decide)) (mergeArrVals_mem (a := .trail) (by decide))
      (mergeArrVals_mem (a := .trail_pos) (by decide))
      (mergeArrVals_mem (a := .frame_trail) (by decide)) e_wv e_ar e_ws hrw'.core.witness
  have hwat'' : DenseWatchLargeOk (h'.set_oom 1#64) vs'' :=
    denseWatchLargeOk_congr hwat' rfl rfl rfl rfl e_ar e_wv e_ws
  have hlm'' : vs''.lit_mark = vs'.lit_mark := mergeArrVals_mem (a := .lit_mark) (by decide)
  have hll'' : vs''.last_learned = vs.last_learned :=
    mergeArrVals_not_mem (a := .last_learned) (by decide)
  have hrp'' : vs''.repr = vs'.repr := mergeArrVals_mem (a := .repr) (by decide)
  have hgu'' : vs''.glue_used = vs'.glue_used := mergeArrVals_mem (a := .glue_used) (by decide)
  have hsp'' : SubstSparseInvW F0 F_cur h' vs'' :=
    { witness := hw''
      lit_mark_zero := by rw [hlm'']; exact hrw'.lit_mark_zero
      arena_nodup := by rw [e_ar]; exact hrw'.core.arena_nodup
      last_learned := by rw [e_ar, hll'']; exact lastLearnedWf_of_refs_eq hrefs' hsp.last_learned
      first_red_ok := by
        rw [FirstReducibleOk, e_ar]; exact firstReducibleOk_of_refs_eq hfrd' hrefs' hsp.first_red_ok
      dense_zero := hrw'.core.dense_zero }
  refine hQ ok h' ext' vs'' m' hm6' hm6r' (substHdrFrame_of_dense hfr') hb'
    (arrLensOk_merge_sub hfr'.cfg hlen' hlen) hsp'' hwat''
    hrw'.core.cur_level_zero hfl' (by rw [hrp'']; exact hrep') hfail
    (fun hpre l hl => by rw [e_ws, e_wv]; exact hnol hpre l hl)
    (by rw [hgu'']; exact hgu) ?_
  dsimp only [substEmpFrame] at hm2 ⊢; rwa [Std.ExtHashMap.sep_assoc]

public theorem cert : SegCert deps Src.Substitute.fns Spec.Substitute.specs := by
  intro Γ hDeps hOwn
  have hArena : Γ.Sat Spec.Arena.specs := by sat_proj hDeps
  have hExtend : Γ.Sat Spec.Extend.specs := by sat_proj hDeps
  have hClause : Γ.Sat Spec.Clause.specs := by sat_proj hDeps
  have hWatch : Γ.Sat Spec.Watch.specs := by sat_proj hDeps
  have hCollect : Γ.Sat Spec.Collect.specs := by sat_proj hDeps
  have hPropSearch : Γ.Sat Spec.PropSearch.specs := by sat_proj hDeps
  have hFloat64 : Γ.Sat Spec.Float64.specs := by sat_proj hDeps
  have hTiers : Γ.Sat Spec.Tiers.specs := by sat_proj hDeps
  have hExt := hDeps.right
  have hArenaNext := SpecTable.has_at hArena 0 rfl (fun _ _ _ _ _ h => h)
  have hWeakenBin : Γ.Has "kissat_weaken_binary" Spec.Extend.weakenBinarySpec :=
    SpecTable.has_at hExtend 0 rfl (by xfree)
  have hDeact : Γ.Has "kissat_deactivate_variable" Spec.Backtrack.kissatDeactivateVariableSpec :=
    SpecTable.has_at hExt 0 rfl (by xfree)
  have hAssignUnit : Γ.Has "kissat_assign_unit" Spec.Clause.assignUnitSpec :=
    SpecTable.has_at hClause 4 rfl (by xfree)
  have hAddBinRaw : Γ.Has "kissat_new_binary_clause_raw" Spec.Clause.addBinRawSpec :=
    SpecTable.has_at hClause 2 rfl (by xfree)
  have hPushWatch : Γ.Has "kissat_push_watch" Spec.Watch.pushWatchSpec :=
    SpecTable.has_at hWatch 6 rfl (by xfree)
  have hDefrag : Γ.Has "kissat_defrag_vectors" Spec.Watch.defragVectorsSpec :=
    SpecTable.has_at hWatch 5 rfl (by xfree)
  have hBacktrack : Γ.Has "kissat_backtrack" substBacktrackSpec :=
    SpecTable.has_at hExt 1 rfl substBacktrackSpec_xfree
  have hWatchLarge : Γ.Has "kissat_watch_large_clauses" Spec.Collect.watchLargeClausesSpec :=
    SpecTable.has_at hCollect 4 rfl (by xfree)
  have hProp : Γ.Has "kissat_search_propagate" Spec.PropSearch.searchPropagateSpec :=
    SpecTable.has_at hPropSearch 5 rfl (by xfree)
  have hFlushTrail : Γ.Has "kissat_flush_trail" Spec.PropSearch.flushTrailSpec :=
    SpecTable.has_at hPropSearch 6 rfl (by xfree)
  have hGetWm4 : Γ.Has "kissat_get_watermark4" Spec.Float64.getWatermark4Spec :=
    SpecTable.has_at hFloat64 14 rfl (by xfree)
  have hSetWm4 : Γ.Has "kissat_set_watermark4" Spec.Float64.setWatermark4Spec :=
    SpecTable.has_at hFloat64 15 rfl (by xfree)
  have hF64From : Γ.Has "f64u_from_u64" Spec.Float64.f64uFromU64Spec :=
    SpecTable.has_at hFloat64 8 rfl (by xfree)
  have hF64Mul : Γ.Has "f64u_mul" Spec.Float64.f64uMulSpec :=
    SpecTable.has_at hFloat64 5 rfl (by xfree)
  have hF64To : Γ.Has "f64u_to_u64" Spec.Float64.f64uToU64Spec :=
    SpecTable.has_at hFloat64 9 rfl (by xfree)
  have hGetWm : Γ.Has "kissat_get_watermark" Spec.Tiers.getWatermarkSpec :=
    SpecTable.has_at hTiers 13 rfl (by
      rintro ⟨_, k, ⟨⟩⟩ _ _ _ _ hwm
      by_cases hk : k.toNat < 8 <;>
        simpa [Spec.Tiers.getWatermarkSpec, Spec.Tiers.wmGetSpec, hk] using hwm)
  have hPop : Γ.Has "kissat_tarjan_pop_scc" tarjanPopSccSpec :=
    SpecTable.has_at hOwn 0 rfl tarjanPopSccSpec_xfree
  have hTarjan : Γ.Has "kissat_determine_representatives" tarjanSccSpec :=
    SpecTable.has_at hOwn 1 rfl tarjanSccSpec_xfree
  have hElim : Γ.Has "kissat_substitute_eliminate_vars" substElimVarsSpec :=
    SpecTable.has_at hOwn 2 rfl substElimVarsSpec_xfree
  have hBins : Γ.Has "kissat_substitute_binaries" substBinsSpec :=
    SpecTable.has_at hOwn 3 rfl substBinsSpec_xfree
  have hClauses : Γ.Has "kissat_substitute_clauses" substClausesSpec :=
    SpecTable.has_at hOwn 4 rfl substClausesSpec_xfree
  simp only [Src.Substitute.fns, Spec.Substitute.specs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_tarjan_pop_scc_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_determine_representatives_wp Γ hPop⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_substitute_eliminate_vars_wp Γ hAssignUnit hProp hWeakenBin hDeact⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_substitute_binaries_wp Γ
      (fun a m Q X hs => hPushWatch a m Q X
        (substPushWatchSpecWith_of_spec substBinsArrs_nodup watchPush_sub_substBins a m Q X hs))
      (fun a m Q X hs => hDefrag a m Q X
        (defragVectorsSpecWith_of_spec substBinsArrs_nodup watchPush_sub_substBins a m Q X hs))
      (fun a m Q X hs => hAssignUnit a m Q X
        (assignUnitSpecWith_of_spec substBinsArrs_nodup assignUnit_sub_substBins a m Q X hs))
      (fun a m Q X hs => hProp a m Q X
        (propSearchSpecWith_of_spec substBinsArrs_nodup propSearch_sub_substBins (by decide)
          a m Q X hs))⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_substitute_clauses_wp Γ
      (fun a m Q X hs => hArenaNext a m Q X
        (arenaNextSpecWith_of_spec substClausesArrs_nodup (by decide) a m Q X hs))
      (fun a m Q X hs => hAssignUnit a m Q X
        (assignUnitSpecWith_of_spec substClausesArrs_nodup assignUnit_sub_substClauses a m Q X hs))
      (fun a m Q X hs => hAddBinRaw a m Q X
        (addBinRawSpecWith_of_spec substClausesArrs_nodup addBinRaw_sub_substClauses a m Q X hs))
      (fun a m Q X hs => hProp a m Q X
        (propSearchSpecWith_of_spec substClausesArrs_nodup propSearch_sub_substClauses (by decide)
          a m Q X hs))⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_substitute_wp Γ
      (fun a m Q X hs => hGetWm4 a m Q X (substGetWm4SpecWith_of_spec a m Q X hs))
      (fun a m Q X hs => hSetWm4 a m Q X (substSetWm4SpecWith_of_spec a m Q X hs))
      (fun a m Q X hs => hBacktrack a m Q X (backtrackSpecWith_of_spec a m Q X hs))
      (fun a m Q X hs => hGetWm a m Q X (substGetWmSpecWith_of_spec a m Q X hs))
      hF64From hF64Mul hF64To
      (fun a m Q X hs => hTarjan a m Q X (tarjanSccCall_of_spec a m Q X hs))
      (fun a m Q X hs => hElim a m Q X (substElimVarsCall_of_spec a m Q X hs))
      (fun a m Q X hs => hBins a m Q X (substBinsCall_of_spec a m Q X hs))
      (fun a m Q X hs => hClauses a m Q X (substClausesCall_of_spec a m Q X hs))
      (fun a m Q X hs => hWatchLarge a m Q X (substWatchLargeSpecWith_of_spec a m Q X hs))
      (fun a m Q X hs => hProp a m Q X
        (propSearchSpecWith_of_spec substArrs_nodup propSearch_sub_subst (by decide) a m Q X hs))
      (fun a m Q X hs => hFlushTrail a m Q X (substFlushTrailSpecWith_of_spec a m Q X hs))⟩

@[expose] public def subsysCert : SubsystemCert :=
  ⟨Src.Substitute.fns, Spec.Substitute.specs, deps, specs_sigs, specs_noExit, cert⟩

end LeanQbe.T.Examples.Kissat.Proofs.Substitute

namespace LeanQbe.T.Examples.Kissat.Proofs.Tiers

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Src.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Spec.Tiers

public theorem specs_nodup : (Spec.Tiers.specs.map SpecEntry.name).Nodup := by decide

public theorem specs_noExit : Spec.Tiers.specs.all SpecEntry.noExit = true := rfl

public theorem sigs_eq :
    Spec.Tiers.specs.map SpecEntry.sig = Src.Tiers.fns.map Fn.sig := by
  decide

public theorem segCert :
    SegCert Spec.Float64.specs Src.Tiers.fns Spec.Tiers.specs := by
  intro Γ hdeps hrows
  have hFromU64 : Γ.Has "f64u_from_u64" f64uFromU64Spec := SpecTable.has_at hdeps 8 rfl (by xfree)
  have hAdd : Γ.Has "f64u_add" f64uAddSpec := SpecTable.has_at hdeps 3 rfl (by xfree)
  have hSub : Γ.Has "f64u_sub" f64uSubSpec := SpecTable.has_at hdeps 4 rfl (by xfree)
  have hMul : Γ.Has "f64u_mul" f64uMulSpec := SpecTable.has_at hdeps 5 rfl (by xfree)
  have hDiv : Γ.Has "f64u_div" f64uDivSpec := SpecTable.has_at hdeps 6 rfl (by xfree)
  have hToU64 : Γ.Has "f64u_to_u64" f64uToU64Spec := SpecTable.has_at hdeps 9 rfl (by xfree)
  have hInit := has_kissat_tiers_init hrows
  have hEnsure : Γ.Has "kissat_tiers_ensure_init" tiersEnsureInitSpec :=
    SpecTable.has_at hrows 1 rfl (by xfree)
  have hSync : Γ.Has "kissat_sync_tier_limits" syncTierLimitsSpec :=
    SpecTable.has_at hrows 3 rfl (by xfree)
  have hComputeMode : Γ.Has "kissat_compute_tier_limits_mode" computeTierLimitsModeSpec :=
    SpecTable.has_at hrows 4 rfl (by xfree)
  have hComputeAndSet : Γ.Has "kissat_compute_and_set_tier_limits" computeAndSetTierLimitsSpec :=
    SpecTable.has_at hrows 5 rfl (by xfree)
  have hDrInit : Γ.Has "kissat_decision_rate_init" decisionRateInitSpec :=
    SpecTable.has_at hrows 15 rfl (by xfree)
  refine ⟨SpecEntry.Impl.of (kissat_tiers_init_wp Γ), ?_⟩
  refine ⟨SpecEntry.Impl.of (kissat_tiers_ensure_init_wp Γ hInit), ?_⟩
  refine ⟨SpecEntry.Impl.of (kissat_add_ticks_wp Γ hEnsure), ?_⟩
  refine ⟨SpecEntry.Impl.of (kissat_sync_tier_limits_wp Γ hEnsure), ?_⟩
  refine ⟨SpecEntry.Impl.of
    (kissat_compute_tier_limits_mode_wp Γ hEnsure hSync hFromU64 hMul hToU64), ?_⟩
  refine ⟨SpecEntry.Impl.of (kissat_compute_and_set_tier_limits_wp Γ hComputeMode), ?_⟩
  refine ⟨SpecEntry.Impl.of (kissat_update_tier_limits_wp Γ hEnsure hComputeAndSet), ?_⟩
  refine ⟨SpecEntry.Impl.of (kissat_record_glue_used_wp Γ hEnsure), ?_⟩
  refine ⟨SpecEntry.Impl.of (kissat_get_tier1_limit_wp Γ hEnsure), ?_⟩
  refine ⟨SpecEntry.Impl.of (kissat_get_tier2_limit_wp Γ hEnsure), ?_⟩
  refine ⟨SpecEntry.Impl.of (kissat_delaying_wp Γ hEnsure), ?_⟩
  refine ⟨SpecEntry.Impl.of (kissat_bump_delay_wp Γ hEnsure), ?_⟩
  refine ⟨SpecEntry.Impl.of (kissat_reduce_delay_wp Γ hEnsure), ?_⟩
  refine ⟨SpecEntry.Impl.of (kissat_get_watermark_wp Γ hEnsure), ?_⟩
  refine ⟨SpecEntry.Impl.of (kissat_set_watermark_wp Γ hEnsure), ?_⟩
  refine ⟨SpecEntry.Impl.of (kissat_decision_rate_init_wp Γ hEnsure), ?_⟩
  refine ⟨SpecEntry.Impl.of (kissat_decision_rate_update_wp Γ hDrInit hFromU64 hSub hMul hAdd), ?_⟩
  refine ⟨SpecEntry.Impl.of (kissat_decision_rate_allow_wp Γ hEnsure hSub hDiv), trivial⟩

@[expose] public def subsysCert : SubsystemCert :=
  ⟨Src.Tiers.fns, Spec.Tiers.specs, Spec.Float64.specs, sigs_eq, specs_noExit, segCert⟩

end LeanQbe.T.Examples.Kissat.Proofs.Tiers
