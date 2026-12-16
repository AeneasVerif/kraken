/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Backbone
public import LeanQbe.T.Examples.Kissat.Spec.Float64
public import LeanQbe.T.Examples.Kissat.Spec.Backbone
public import LeanQbe.T.Examples.Kissat.Proofs.Backbone.Deps
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.SubsystemCert
public import LeanQbe.T.Examples.Kissat.Spec.Arena
public import LeanQbe.T.Examples.Kissat.Spec.Dense
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch
public import LeanQbe.T.Examples.Kissat.Src.Dense
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Deps
public import LeanQbe.T.Examples.Kissat.Src.Gates
public import LeanQbe.T.Examples.Kissat.Spec.Gates
public import LeanQbe.T.Examples.Kissat.Proofs.Gates.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Gates.BasicM8
public import LeanQbe.T.Examples.Kissat.Proofs.Gates.Deps
public import LeanQbe.T.Examples.Kissat.Spec.Analyze
public import LeanQbe.T.Examples.Kissat.Spec.Lucky
public import LeanQbe.T.Examples.Kissat.Src.Lucky
public import LeanQbe.T.Examples.Kissat.Proofs.Lucky.Basic
public import LeanQbe.T.Examples.Kissat.Src.Probe
public import LeanQbe.T.Examples.Kissat.Spec.Tiers
public import LeanQbe.T.Examples.Kissat.Spec.Transitive
public import LeanQbe.T.Examples.Kissat.Spec.Limits
public import LeanQbe.T.Examples.Kissat.Spec.Probe
public import LeanQbe.T.Examples.Kissat.Proofs.Probe.Deps
public import LeanQbe.T.Examples.Kissat.Spec.Sweep
public import LeanQbe.T.Examples.Kissat.Src.Sweep
public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.Deps
public import LeanQbe.T.Examples.Kissat.Spec.Watch
public import LeanQbe.T.Examples.Kissat.Src.Watch
public import LeanQbe.T.Examples.Kissat.Proofs.Watch.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Backbone.kissat_schedule_backbone_candidates
import LeanQbe.T.Examples.Kissat.Proofs.Backbone.kissat_keep_backbone_candidates
import LeanQbe.T.Examples.Kissat.Proofs.Backbone.kissat_backbone_backtrack
import LeanQbe.T.Examples.Kissat.Proofs.Backbone.kissat_backbone_propagate
import LeanQbe.T.Examples.Kissat.Proofs.Backbone.kissat_backbone_analyze
import LeanQbe.T.Examples.Kissat.Proofs.Backbone.kissat_backbone_round
import LeanQbe.T.Examples.Kissat.Proofs.Backbone.kissat_binary_clauses_backbone
import LeanQbe.T.Examples.Kissat.Proofs.Backbone.kissat_count_watches
import LeanQbe.T.Examples.Kissat.Proofs.Dense.kissat_count_occurrences
import LeanQbe.T.Examples.Kissat.Proofs.Dense.kissat_enter_dense_mode_opts
import LeanQbe.T.Examples.Kissat.Proofs.Dense.kissat_enter_dense_mode_extended
import LeanQbe.T.Examples.Kissat.Proofs.Dense.kissat_enter_dense_mode_cong
import LeanQbe.T.Examples.Kissat.Proofs.Dense.kissat_enter_dense_mode
import LeanQbe.T.Examples.Kissat.Proofs.Dense.kissat_resume_sparse_nosort
import LeanQbe.T.Examples.Kissat.Proofs.Dense.kissat_resume_sparse_mode
import LeanQbe.T.Examples.Kissat.Proofs.Dense.kissat_dense_propagate_literal
import LeanQbe.T.Examples.Kissat.Proofs.Dense.kissat_dense_propagate
import LeanQbe.T.Examples.Kissat.Proofs.Dense.kissat_dense_flush_units
import LeanQbe.T.Examples.Kissat.Proofs.Dense.kissat_forward_mark_removed_clause
import LeanQbe.T.Examples.Kissat.Proofs.Gates.kissat_find_equivalence_gate_dir
import LeanQbe.T.Examples.Kissat.Proofs.Gates.kissat_eliminate_variable_score
import LeanQbe.T.Examples.Kissat.Proofs.Gates.kissat_elim_heap_up
import LeanQbe.T.Examples.Kissat.Proofs.Gates.kissat_elim_heap_down
import LeanQbe.T.Examples.Kissat.Proofs.Gates.kissat_elim_heap_push
import LeanQbe.T.Examples.Kissat.Proofs.Gates.kissat_bve_elim_clause
import LeanQbe.T.Examples.Kissat.Proofs.Gates.kissat_find_and_gate
import LeanQbe.T.Examples.Kissat.Proofs.Gates.kissat_bve_get_ternary_clause
import LeanQbe.T.Examples.Kissat.Proofs.Gates.kissat_match_ternary_clause
import LeanQbe.T.Examples.Kissat.Proofs.Gates.kissat_find_ite_gate_side
import LeanQbe.T.Examples.Kissat.Proofs.Lucky.kissat_lucky_order
import LeanQbe.T.Examples.Kissat.Proofs.Lucky.kissat_lucky_polar
import LeanQbe.T.Examples.Kissat.Proofs.Lucky.kissat_lucky_scan
import LeanQbe.T.Examples.Kissat.Proofs.Lucky.kissat_lucky
import LeanQbe.T.Examples.Kissat.Proofs.Lib.CertTactics
import LeanQbe.T.Examples.Kissat.Proofs.Probe.Calls
import LeanQbe.T.Examples.Kissat.Proofs.Probe.kissat_probe_delta_ticks
import LeanQbe.T.Examples.Kissat.Proofs.Probe.kissat_probe
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.Basic
import LeanQbe.T.Examples.Kissat.Spec.Config.Base
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_apply_core
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_add_imported_clause
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_add_cone
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_refine_signatures
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_randomize_phases
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_solve
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_simulate
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_refine_partition_stack
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_backbone_units
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_substitute_arena
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_substitute_literal
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_equivalence_classes
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_variable
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_schedule_inner
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_schedule_outer
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_next_scheduled
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_collect_candidates
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep_variables
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.kissat_sweep
import LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_vector_sift
import LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_vector_radix_sort
import LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_defrag_vectors_impl
import LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_push_watch_slow
import LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_push_watch_impl
import LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_defrag_vectors
import LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_push_watch
import LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_pop_watch
import LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_unwatch_large
import LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_has_binary
import LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_remove_binary_watch
import LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_delete_binary
import LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_prioritize_binaries
import LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_sort_binary_watches
import LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_has_ternary
import LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_factor_unwatch_large
import LeanQbe.T.Examples.Kissat.Proofs.Watch.kissat_factor_flush_large

/-!
# Coalesced Kissat `SegCert` Aggregator Batch 2 (`Proofs.SegCertBatch2`)

Coalesces `FullLeaf`-only `SegCert` subsystem hubs preserving exact
`LeanQbe.T.Examples.Kissat.Proofs.<Sub>` namespaces and `deps`/`specs_sigs`/`cert`
declarations verbatim (`0` `Proof.*` imports, `0` `public section`,
`framecalc.check = true`).

Subsystems: `Backbone`, `Dense`, `Gates`, `Lucky`, `Probe`, `Sweep`, `Watch`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Backbone

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Src.Backbone
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Spec.Backbone

/-- Small-footprint upstream specification table for `Src.Backbone.fns`. -/
@[expose] public def deps : List SpecEntry :=
  Spec.Float64.specs ++
    [ ⟨"kissat_backtrack",           [i64, i64], [],      bbBacktrackSpec,     true⟩
    , ⟨"kissat_assign_unit",         [i64, i32], [.bool], bbAssignUnitSpec,    true⟩
    , ⟨"kissat_add_ticks",           [i64, i64], [],      bbAddTicksSpec,      true⟩
    , ⟨"kissat_search_propagate",    [i64],      [i64],   bbSearchPropSpec,    true⟩
    , ⟨"kissat_flush_trail",         [i64],      [i64],   bbFlushTrailSpec,    true⟩ ]

public theorem specs_sigs :
    Spec.Backbone.specs.map SpecEntry.sig = Src.Backbone.fns.map Fn.sig := by
  decide

public theorem specs_nodup :
    (Spec.Backbone.specs.map SpecEntry.name).Nodup := by
  decide

public theorem specs_noExit :
    Spec.Backbone.specs.all SpecEntry.noExit = true := rfl

/-- Canonical `FrameCalc` segment certificate for `Kissat.Src.Backbone.fns`. -/
public theorem cert : SegCert deps Src.Backbone.fns Spec.Backbone.specs := by
  intro Γ hDeps hRows
  have hF64 := hDeps.left
  have hBb := hDeps.right
  have hWm4Get : Γ.Has "kissat_get_watermark4" Spec.Float64.getWatermark4Spec :=
    SpecTable.has_at hF64 14 rfl (by xfree)
  have hWm4Set : Γ.Has "kissat_set_watermark4" Spec.Float64.setWatermark4Spec :=
    SpecTable.has_at hF64 15 rfl (by xfree)
  have hBacktrack : Γ.Has "kissat_backtrack" bbBacktrackSpec :=
    SpecTable.has_at hBb 0 rfl bbBacktrackSpec_xfree
  have hAssign : Γ.Has "kissat_assign_unit" bbAssignUnitSpec :=
    SpecTable.has_at hBb 1 rfl bbAssignUnitSpec_xfree
  have hAddTicks : Γ.Has "kissat_add_ticks" bbAddTicksSpec :=
    SpecTable.has_at hBb 2 rfl bbAddTicksSpec_xfree
  have hSearchProp : Γ.Has "kissat_search_propagate" bbSearchPropSpec :=
    SpecTable.has_at hBb 3 rfl bbSearchPropSpec_xfree
  have hFlushTrail : Γ.Has "kissat_flush_trail" bbFlushTrailSpec :=
    SpecTable.has_at hBb 4 rfl bbFlushTrailSpec_xfree
  have hSched : Γ.Has "kissat_schedule_backbone_candidates" scheduleBackboneCandidatesSpec :=
    SpecTable.has_at hRows 0 rfl (by xfree)
  have hKeep : Γ.Has "kissat_keep_backbone_candidates" keepBackboneCandidatesSpec :=
    SpecTable.has_at hRows 1 rfl (by xfree)
  have hUnwind : Γ.Has "kissat_backbone_backtrack" backboneBacktrackSpec :=
    SpecTable.has_at hRows 2 rfl (by xfree)
  have hProp : Γ.Has "kissat_backbone_propagate" backbonePropagateSpec :=
    SpecTable.has_at hRows 3 rfl (by xfree)
  have hAnalyze : Γ.Has "kissat_backbone_analyze" backboneAnalyzeSpec :=
    SpecTable.has_at hRows 4 rfl (by xfree)
  have hRound : Γ.Has "kissat_backbone_round" backboneRoundSpec :=
    SpecTable.has_at hRows 5 rfl (by xfree)
  unfold Src.Backbone.fns Spec.Backbone.specs
  exact
    ⟨ SpecEntry.Impl.of (kissat_schedule_backbone_candidates_wp Γ)
    , SpecEntry.Impl.of (kissat_keep_backbone_candidates_wp Γ)
    , SpecEntry.Impl.of (kissat_backbone_backtrack_wp Γ)
    , SpecEntry.Impl.of (kissat_backbone_propagate_wp Γ hAddTicks)
    , SpecEntry.Impl.of (kissat_backbone_analyze_wp Γ)
    , SpecEntry.Impl.of (kissat_backbone_round_wp Γ hProp hAnalyze hUnwind)
    , SpecEntry.Impl.of (kissat_binary_clauses_backbone_wp Γ hBacktrack hSearchProp hFlushTrail
        hAssign hSched hKeep hRound hWm4Get hWm4Set)
    , SpecEntry.Impl.of (kissat_count_watches_wp Γ)
    , ⟨⟩ ⟩

@[expose] public def subsysCert : SubsystemCert :=
  ⟨Src.Backbone.fns, Spec.Backbone.specs, deps, specs_sigs, specs_noExit, cert⟩

end LeanQbe.T.Examples.Kissat.Proofs.Backbone

namespace LeanQbe.T.Examples.Kissat.Proofs.Dense

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Src.Dense

/-- Small-footprint upstream specification table covering all `extern` callees of `Src.Dense`. -/
@[expose] public def deps : List SpecEntry :=
  Spec.Arena.specs ++
    [ ⟨"kissat_dec_clause_count", [i64, i32], [], Spec.Limits.decClauseCountSpec, true⟩
    , ⟨"kissat_push_watch", [i64, i32, i32, i32, i32], [.bool], pushWatchSpec, true⟩
    , ⟨"kissat_assign_at_level", [i64, i32, i32, i32], [], assignAtLevelSpec, true⟩
    , ⟨"kissat_backtrack", [i64, i64], [], backtrackSpec, true⟩
    , ⟨"kissat_assign_unit", [i64, i32], [.bool], assignUnitSpec, true⟩
    , ⟨"kissat_search_propagate", [i64], [i64], searchPropagateSpec, true⟩
    , ⟨"kissat_flush_trail", [i64], [i64], Spec.PropSearch.flushTrailSpec, true⟩
    , ⟨"kissat_watch_large_clauses", [i64], [], Spec.Collect.watchLargeClausesSpec, true⟩
    , ⟨"kissat_flush_large_connected", [i64], [], Spec.Collect.flushLargeConnectedSpec, true⟩
    , ⟨"kissat_flush_large_watches_dedup", [i64], [],
        Spec.Collect.flushLargeWatchesDedupSpec, true⟩
    , ⟨"kissat_flush_elim_large_clauses", [i64], [],
        Spec.Collect.flushElimLargeClausesSpec, true⟩
    , ⟨"kissat_flush_binary_watches", [i64], [], flushBinaryWatchesSpec, true⟩
    , ⟨"kissat_sparse_collect", [i64], [i64], sparseCollectSpec, true⟩ ]

public theorem specs_sigs :
    Spec.Dense.specs.map SpecEntry.sig = Src.Dense.fns.map Fn.sig := rfl

public theorem specs_noExit :
    Spec.Dense.specs.all SpecEntry.noExit = true := rfl

public theorem cert : SegCert deps Src.Dense.fns Spec.Dense.specs := by
  intro Γ hDeps hOwn
  have hAr : Γ.Sat Spec.Arena.specs := hDeps.left
  have hExt := hDeps.right
  have hNext := SpecTable.has_at hAr 0 rfl (fun _ _ _ _ _ h => h)
  have hDec : Γ.Has "kissat_dec_clause_count" Spec.Limits.decClauseCountSpec :=
    SpecTable.has_at hExt 0 rfl (by xfree)
  have hPush : Γ.Has "kissat_push_watch" pushWatchSpec :=
    SpecTable.has_at hExt 1 rfl pushWatchSpec_xfree
  have hAssign : Γ.Has "kissat_assign_at_level" assignAtLevelSpec :=
    SpecTable.has_at hExt 2 rfl assignAtLevelSpec_xfree
  have hBt : Γ.Has "kissat_backtrack" backtrackSpec :=
    SpecTable.has_at hExt 3 rfl backtrackSpec_xfree
  have hProp : Γ.Has "kissat_search_propagate" searchPropagateSpec :=
    SpecTable.has_at hExt 5 rfl searchPropagateSpec_xfree
  have hFlush : Γ.Has "kissat_flush_trail" Spec.PropSearch.flushTrailSpec :=
    SpecTable.has_at hExt 6 rfl (fun _ _ _ _ _ h => h)
  have hFlushDense : Γ.Has "kissat_flush_trail" flushTrailSpec :=
    fun a m Q X hs => hFlush a m Q X (dense_flushTrail_le_propSearch a m Q X hs)
  have hWatchLarge : Γ.Has "kissat_watch_large_clauses" Spec.Collect.watchLargeClausesSpec :=
    SpecTable.has_at hExt 7 rfl (by xfree)
  have hFlushConn : Γ.Has "kissat_flush_large_connected" Spec.Collect.flushLargeConnectedSpec :=
    SpecTable.has_at hExt 8 rfl (by xfree)
  have hFlushDedup : Γ.Has "kissat_flush_large_watches_dedup"
      Spec.Collect.flushLargeWatchesDedupSpec :=
    SpecTable.has_at hExt 9 rfl (by xfree)
  have hFlushElim : Γ.Has "kissat_flush_elim_large_clauses"
      Spec.Collect.flushElimLargeClausesSpec :=
    SpecTable.has_at hExt 10 rfl (by xfree)
  have hFlushBin : Γ.Has "kissat_flush_binary_watches" flushBinaryWatchesSpec :=
    SpecTable.has_at hExt 11 rfl flushBinaryWatchesSpec_xfree
  have hCollect : Γ.Has "kissat_sparse_collect" sparseCollectSpec :=
    SpecTable.has_at hExt 12 rfl sparseCollectSpec_xfree
  have hOpts : Γ.Has "kissat_enter_dense_mode_opts" Spec.Dense.enterDenseModeOptsSpec :=
    SpecTable.has_at hOwn 1 rfl (by xfree)
  have hLit : Γ.Has "kissat_dense_propagate_literal" Spec.Dense.densePropagateLiteralSpec :=
    SpecTable.has_at hOwn 7 rfl (by xfree)
  have hDenseProp : Γ.Has "kissat_dense_propagate" Spec.Dense.densePropagateSpec :=
    SpecTable.has_at hOwn 8 rfl (fun _ _ _ _ _ h => h)
  simp only [Src.Dense.fns, Spec.Dense.specs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_count_occurrences_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_enter_dense_mode_opts_wp Γ hBt hFlushDense hCollect hFlushBin hFlushDedup hPush hNext⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_enter_dense_mode_extended_wp Γ hOpts⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_enter_dense_mode_cong_wp Γ hOpts⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_enter_dense_mode_wp Γ hOpts⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_resume_sparse_nosort_wp Γ hFlushConn hWatchLarge hProp hFlush⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_resume_sparse_mode_wp Γ hFlushConn hFlushElim hWatchLarge hProp hFlush⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_dense_propagate_literal_wp Γ hAssign hDec⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_dense_propagate_wp Γ hLit⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_dense_flush_units_wp Γ hDenseProp hDec⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_forward_mark_removed_clause_wp Γ⟩

@[expose] public def subsysCert : SubsystemCert :=
  ⟨Src.Dense.fns, Spec.Dense.specs, deps, specs_sigs, specs_noExit, cert⟩

end LeanQbe.T.Examples.Kissat.Proofs.Dense

namespace LeanQbe.T.Examples.Kissat.Proofs.Gates

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Src
open LeanQbe.T.Examples.Kissat.Spec.Gates

public theorem specs_sigs :
    Spec.Gates.specs.map SpecEntry.sig = Src.Gates.fns.map Fn.sig := by
  decide

public theorem specs_nodup : (Spec.Gates.specs.map SpecEntry.name).Nodup := by decide

public theorem specs_noExit : Spec.Gates.specs.all SpecEntry.noExit = true := rfl

/-- Canonical `SegCert` for all `10` functions of `Src.Gates.fns` against `deps`. -/
public theorem cert : SegCert deps Src.Gates.fns Spec.Gates.specs := by
  intro Γ hExt hSat
  have hScore : Γ.Has "kissat_eliminate_variable_score" eliminateVariableScoreSpec :=
    SpecTable.has_at hSat 1 rfl eliminateVariableScoreSpec_xfree
  have hUp : Γ.Has "kissat_elim_heap_up" elimHeapUpSpec :=
    SpecTable.has_at hSat 2 rfl elimHeapUpSpec_xfree
  have hDown : Γ.Has "kissat_elim_heap_down" elimHeapDownSpec :=
    SpecTable.has_at hSat 3 rfl elimHeapDownSpec_xfree
  have hPush : Γ.Has "kissat_elim_heap_push" elimHeapPushSpec :=
    SpecTable.has_at hSat 4 rfl elimHeapPushSpec_xfree
  have hElimCl : Γ.Has "kissat_bve_elim_clause" bveElimClauseSpec :=
    SpecTable.has_at hSat 5 rfl bveElimClauseSpec_xfree
  have hGetTern : Γ.Has "kissat_bve_get_ternary_clause" bveGetTernaryClauseSpec :=
    SpecTable.has_at hSat 7 rfl bveGetTernaryClauseSpec_xfree
  have hMatchTern : Γ.Has "kissat_match_ternary_clause" matchTernaryClauseSpec :=
    SpecTable.has_at hSat 8 rfl matchTernaryClauseSpec_xfree
  simp only [Gates.fns, Gates.gates_fns, Spec.Gates.specs, TableImpl]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact SpecEntry.Impl.of (kissat_find_equivalence_gate_dir_wp Γ)
  · exact SpecEntry.Impl.of
      (kissat_eliminate_variable_score_wp Γ
        (has_kissat_count_watches hExt) (has_f64u_from_u64 hExt) (has_f64s_add hExt))
  · exact SpecEntry.Impl.of (kissat_elim_heap_up_wp Γ)
  · exact SpecEntry.Impl.of (kissat_elim_heap_down_wp Γ)
  · exact SpecEntry.Impl.of (kissat_elim_heap_push_wp Γ hScore hUp hDown)
  · exact SpecEntry.Impl.of (kissat_bve_elim_clause_wp Γ (has_kissat_dec_clause_count hExt) hPush)
  · exact SpecEntry.Impl.of (kissat_find_and_gate_wp Γ hElimCl)
  · exact SpecEntry.Impl.of (kissat_bve_get_ternary_clause_wp Γ hElimCl)
  · exact SpecEntry.Impl.of (kissat_match_ternary_clause_wp Γ hElimCl)
  · exact SpecEntry.Impl.of (kissat_find_ite_gate_side_wp Γ hGetTern hMatchTern)

@[expose] public def subsysCert : SubsystemCert :=
  ⟨Src.Gates.fns, Spec.Gates.specs, deps, specs_sigs, specs_noExit, cert⟩

end LeanQbe.T.Examples.Kissat.Proofs.Gates

namespace LeanQbe.T.Examples.Kissat.Proofs.Lucky

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Src.Lucky

/-- Small-footprint upstream specification table covering all `extern` callees of `Src.Lucky`
(`Arena`, `Analyze`, plus `kissat_assign`, `kissat_backtrack`, `kissat_search_propagate`). -/
@[expose] public def deps : List SpecEntry :=
  Spec.Arena.specs ++ Spec.Analyze.specs ++
    [ ⟨"kissat_assign", [i64, i32, i32], [], luckyAssignSpec, true⟩
    , ⟨"kissat_backtrack", [i64, i64], [], luckyBacktrackSpec, true⟩
    , ⟨"kissat_search_propagate", [i64], [i64], luckyPropagateSpec, true⟩ ]

public theorem specs_sigs :
    Spec.Lucky.specs.map SpecEntry.sig = Src.Lucky.fns.map Fn.sig := rfl

public theorem cert : SegCert deps Src.Lucky.fns Spec.Lucky.specs := by
  intro Γ hDeps hOwn
  have hAr : Γ.Sat Spec.Arena.specs := hDeps.left.left
  have hAn : Γ.Sat Spec.Analyze.specs := hDeps.left.right
  have hExt := hDeps.right
  have hNext := SpecTable.has_at hAr 0 rfl (fun _ _ _ _ _ h => h)
  have hAna : Γ.Has "kissat_analyze" Spec.Analyze.analyzeSpec :=
    SpecTable.has_at hAn 4 rfl (fun _ _ _ _ _ h => h)
  have hAssign : Γ.Has "kissat_assign" luckyAssignSpec :=
    SpecTable.has_at hExt 0 rfl luckyAssignSpec_xfree
  have hBt : Γ.Has "kissat_backtrack" luckyBacktrackSpec :=
    SpecTable.has_at hExt 1 rfl luckyBacktrackSpec_xfree
  have hProp : Γ.Has "kissat_search_propagate" luckyPropagateSpec :=
    SpecTable.has_at hExt 2 rfl luckyPropagateSpec_xfree
  have hOrd : Γ.Has "kissat_lucky_order" Spec.Lucky.luckyOrderSpec :=
    SpecTable.has_at hOwn 0 rfl (by xfree)
  have hScan : Γ.Has "kissat_lucky_scan" Spec.Lucky.luckyScanSpec :=
    SpecTable.has_at hOwn 1 rfl (by xfree)
  have hPolar : Γ.Has "kissat_lucky_polar" Spec.Lucky.luckyPolarSpec :=
    SpecTable.has_at hOwn 2 rfl (by xfree)
  simp only [Src.Lucky.fns, Spec.Lucky.specs]
  refine ⟨?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_lucky_order_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_lucky_scan_wp Γ hOrd hAssign hBt hProp hAna⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_lucky_polar_wp Γ hNext⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_lucky_wp Γ hPolar hScan hAssign hBt hProp⟩

public theorem specs_noExit : Spec.Lucky.specs.all SpecEntry.noExit = true := rfl

@[expose] public def subsysCert : SubsystemCert :=
  ⟨Src.Lucky.fns, Spec.Lucky.specs, deps, specs_sigs, specs_noExit, cert⟩

end LeanQbe.T.Examples.Kissat.Proofs.Lucky

namespace LeanQbe.T.Examples.Kissat.Proofs.Probe

open Std Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Src.Probe
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.PropSearch
open LeanQbe.T.Examples.Kissat.Spec.Transitive
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Probe
open LeanQbe.T.Examples.Kissat.Proofs.Tiers
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-- Small-footprint upstream specification table covering all external callees of `Src.Probe`. -/
@[expose] public def deps : List SpecEntry :=
  Spec.Tiers.specs ++ Spec.Dense.specs ++ Spec.PropSearch.specs ++ Spec.Transitive.specs ++
    Spec.Float64.specs ++ Spec.Limits.specs ++
    [ ⟨"kissat_classify", [i64], [], classifySpecWith probeEmpFrame, true⟩
    , ⟨"kissat_congruence", [i64, i64], [i64],
        probeDenseCallSpec [i64] true probeEmpFrame, true⟩
    , ⟨"kissat_substitute", [i64], [i64], probeSparseM6CallSpec [] probeEmpFrame false, true⟩
    , ⟨"kissat_binary_clauses_backbone", [i64, i64], [i64],
        probeSparseM6CallSpec [i64] probeEmpFrame, true⟩
    , ⟨"kissat_vivify", [i64], [i64], probeSparseM6CallSpec [] probeEmpFrame, true⟩
    , ⟨"kissat_sweep", [i64, i64, i64], [i64],
        probeDenseCallSpec [i64, i64] true probeEmpFrame, true⟩
    , ⟨"kissat_factor", [i64, i64], [i64], probeDenseCallSpec [i64] false probeEmpFrame, true⟩ ]

public theorem specs_sigs :
    Spec.Probe.specs.map SpecEntry.sig = Src.Probe.fns.map Fn.sig := by
  decide

public theorem specs_nodup :
    (Spec.Probe.specs.map SpecEntry.name).Nodup := by
  decide

public theorem specs_noExit :
    Spec.Probe.specs.all SpecEntry.noExit = true := rfl

local fc_recipe! probe_hpres_1 (hFn) := "
  rintro ⟨hp, arg, ⟨⟩⟩ m Q X ⟨h, ext, vs, R, hm6, hb, hl, hm, hQ⟩
  refine $hFn (hp, arg, ()) m Q X ⟨h, ext,
    ArrSet h probeArrs vs ⋆ swpSchedRegion h ⋆ probeEmpFrame hp h ⋆ R, hm6,
    by fperm [ProbeMem, probeEmpFrame] hm, fun r ext' m' hm6' _ hm' =>
      hQ (r, ()) h ext' vs m' hm6' rfl (FullHdr.CfgEq.refl h) hb hl rfl rfl
        (ProbeCoreArrsEq.refl vs) (by fperm [ProbeMem, probeEmpFrame] hm')⟩
"

local fc_recipe! probe_hpres_0 (hFn) := "
  rintro ⟨hp, arg, ⟨⟩⟩ m Q X ⟨h, ext, vs, R, hm6, hb, hl, hm, hQ⟩
  refine $hFn (hp, arg, ()) m Q X ⟨h, ext,
    ArrSet h probeArrs vs ⋆ swpSchedRegion h ⋆ probeEmpFrame hp h ⋆ R, hm6,
    by fperm [ProbeMem, probeEmpFrame] hm, fun ext' m' hm6' _ hm' =>
      hQ () h ext' vs m' hm6' rfl (FullHdr.CfgEq.refl h) hb hl rfl rfl
        (ProbeCoreArrsEq.refl vs) (by fperm [ProbeMem, probeEmpFrame] hm')⟩
"

private theorem probeDt_implies_hPres {Γ : Env}
    (hDt : Γ.Has "kissat_probe_delta_ticks" probeDeltaTicksSpec) :
    Γ.Has "kissat_probe_delta_ticks" (probeHPresSpec [.bool] [i64] probeEmpFrame) := by
  frecipe probe_hpres_1 hDt

private theorem delaying_implies_hPres {Γ : Env}
    (hDel : Γ.Has "kissat_delaying" delayingSpec) :
    Γ.Has "kissat_delaying" (probeHPresSpec [i64] [.bool] probeEmpFrame) := by
  frecipe probe_hpres_1 hDel

private theorem reduceDelay_implies_hPres {Γ : Env}
    (hRed : Γ.Has "kissat_reduce_delay" reduceDelaySpec) :
    Γ.Has "kissat_reduce_delay" (probeHPresSpec [i64] [] probeEmpFrame) := by
  frecipe probe_hpres_0 hRed

private theorem bumpDelay_implies_hPres {Γ : Env}
    (hBmp : Γ.Has "kissat_bump_delay" bumpDelaySpec) :
    Γ.Has "kissat_bump_delay" (probeHPresSpec [i64] [] probeEmpFrame) := by
  frecipe probe_hpres_0 hBmp

private theorem getWm_implies_probeWm {Γ : Env}
    (hWm : Γ.Has "kissat_get_watermark" getWatermarkSpec) :
    Γ.Has "kissat_get_watermark" (probeWmCallSpec [] [i64] probeEmpFrame) := by
  rintro ⟨hp, kind, ⟨⟩⟩ m Q X ⟨h, ext, vs, R, hk8, hm6, hb, hl, hm, hQ⟩
  refine hWm (hp, kind, ()) m Q X ?_
  dsimp only [getWatermarkSpec]
  simp only [hk8, ite_true]
  rw [sep_assoc, probeMem_to_wmMem] at hm
  refine ⟨false, ext, h.switched,
    (bytes hp ((FullHdr.toBytes h).take 560) ⋆
      bytes (hp + 568#64) ((FullHdr.toBytes h).drop 568)) ⋆
      ArrSet h probeArrs vs ⋆ swpSchedRegion h ⋆ (probeEmpFrame hp h ⋆ R),
    hk8, hm6.len, (fun hc => by cases hc), hm, ?_⟩
  intro r ext' m' hinit' _ _ _ hm'
  rw [← probeMem_to_wmMem, ← sep_assoc] at hm'
  exact hQ (r, ()) h ext' vs m' ⟨hm6.cfg, hinit'.1⟩ rfl (FullHdr.CfgEq.refl h) hb hl rfl rfl
    (ProbeCoreArrsEq.refl vs) hm'

private theorem setWm_implies_probeWm {Γ : Env}
    (hWm : Γ.Has "kissat_set_watermark" setWatermarkSpec) :
    Γ.Has "kissat_set_watermark" (probeWmCallSpec [i64] [] probeEmpFrame) := by
  rintro ⟨hp, kind, val, ⟨⟩⟩ m Q X ⟨h, ext, vs, R, hk8, hm6, hb, hl, hm, hQ⟩
  refine hWm (hp, kind, val, ()) m Q X ?_
  dsimp only [setWatermarkSpec]
  simp only [hk8, ite_true]
  rw [sep_assoc, probeMem_to_wmMem] at hm
  refine ⟨false, ext, h.switched,
    (bytes hp ((FullHdr.toBytes h).take 560) ⋆
      bytes (hp + 568#64) ((FullHdr.toBytes h).drop 568)) ⋆
      ArrSet h probeArrs vs ⋆ swpSchedRegion h ⋆ (probeEmpFrame hp h ⋆ R),
    hk8, hm6.len, (fun hc => by cases hc), hm, ?_⟩
  intro ext' m' hinit' _ _ hm'
  rw [← probeMem_to_wmMem, ← sep_assoc] at hm'
  exact hQ () h ext' vs m' ⟨hm6.cfg, hinit'.1⟩ rfl (FullHdr.CfgEq.refl h) hb hl rfl rfl
    (ProbeCoreArrsEq.refl vs) hm'

private theorem scaleDelta_implies_with {Γ : Env}
    (hSc : Γ.Has "kissat_scale_delta_probe" scaleDeltaProbeSpec) :
    Γ.Has "kissat_scale_delta_probe" (scaleDeltaProbeSpecWith probeEmpFrame) := by
  rintro ⟨hp, delta, ⟨⟩⟩ m Q X ⟨h, ext, vs, R, _, _, _, hm, hQ⟩
  exact hSc (hp, delta, ()) m Q X ⟨h, array64 (hp - 2304#64) ext ⋆ ArrSet h probeArrs vs ⋆
    swpSchedRegion h ⋆ probeEmpFrame hp h ⋆ R, by fperm [ProbeMem] hm, hQ⟩

private theorem extGet64_implies_hPres {Γ : Env}
    (hExt : Γ.Has "kissat_ext_get64" extGet64Spec) :
    Γ.Has "kissat_ext_get64" (probeHPresSpec [i64] [i64] probeEmpFrame) := by
  rintro ⟨hp, idx, ⟨⟩⟩ m Q X ⟨h, ext, vs, R, hm6, hb, hl, hm, hQ⟩
  have hm0 := hm
  unfold ProbeMem at hm
  rw [ArrSet.extract glueUsed_mem_probeArrs] at hm
  dsimp only [arrAtom] at hm
  exact hExt (hp, idx, ()) m Q X ⟨h, vs.glue_used,
    array64 (hp - 2304#64) ext ⋆ ArrSet h (probeArrs.erase .glue_used) vs ⋆
      swpSchedRegion h ⋆ probeEmpFrame hp h ⋆ R,
    hl .glue_used glueUsed_mem_probeArrs, by fperm hm,
    hQ (_, ()) h ext vs m hm6 rfl (FullHdr.CfgEq.refl h) hb hl rfl rfl
      (ProbeCoreArrsEq.refl vs) hm0⟩

private theorem enterDense_adapter {as : List Ty} {fn : Sym} {Γ : Env}
    (hEn : ∀ (xs : Tup Val (i64 :: as)) m Q X,
      enterDenseModeSpec (xs.1, ()) m Q X → Γ fn (i64 :: as) [.bool] xs m Q X) :
    Γ.Has fn (probeEnterDenseCallSpec as probeEmpFrame) := by
  intro xs m Q X ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hm, hQ⟩
  let hp := xs.1
  have ⟨F_cur, hspW⟩ := hsp
  have hcarve := probeMem_carve_sub enterDenseArrs enterDenseArrs_subset_probeArrs
    enterDenseArrs_nodup hp h ext vs (probeEmpFrame hp h ⋆ R) m (by rwa [sep_assoc] at hm)
  refine hEn xs m Q X ⟨h, F0, ext, vs,
    ArrSet h (probeArrs.filter (· ∉ enterDenseArrs)) vs ⋆ swpSchedRegion h ⋆
      probeEmpFrame hp h ⋆ R,
    hm6, hb.dense, hb.caps, arrLensOk_mono enterDenseArrs_subset_probeArrs hl,
    ⟨F_cur, hspW.witness⟩, hspW.watch_ok, hspW.arena_nodup, hspW.last_learned, hspW.first_red_ok,
    (fun hc => absurd hspW.dense_zero hc), by simpa only [sep_assoc] using hcarve, ?_⟩
  intro ok h' ext' vs' m' hm6' _ hfr' hd' hl' hnd' hll' hfrok' hfl' hcl0' hw' hnz h0' hwat'
    hgu23 hlm' hm'
  let vs'' := mergeArrVals enterDenseArrs vs' vs
  have hm_all : (ProbeMem hp h' ext' vs'' ⋆ probeEmpFrame hp h' ⋆ R) m' := by
    have hm1 := probeMem_merge_sub enterDenseArrs enterDenseArrs_subset_probeArrs
      enterDenseArrs_nodup hp hfr'.cfg (Rest := probeEmpFrame hp h ⋆ R)
      (by simpa only [sep_assoc] using hm')
    rw [← probeEmpFrame_ok hp h h' hfr', sep_assoc]; exact hm1
  exact hQ ok h' ext' vs'' m' hm6' hfr'.cfg (probeHdrBounds_of_denseFrame hfr' hd' hb)
    (arrLensOk_merge_sub hfr'.cfg hl' hl) hfr'.cur_vars hfl'
    (fun hok =>
      probeDenseInv_of_enterDense hfr' hsp hw' hnd' hll' hfrok' hcl0' (hnz hok) hgu23 hlm')
    (fun hok =>
      probeSparseInv_of_enterDense_fail hfr' hsp hw' (hwat' hok) hnd' hll' hfrok' hcl0' (h0' hok)
        hgu23 hlm')
    hm_all

private theorem enterDense_implies_call {Γ : Env}
    (hEn : Γ.Has "kissat_enter_dense_mode" enterDenseModeSpec) :
    Γ.Has "kissat_enter_dense_mode" (probeEnterDenseCallSpec [] probeEmpFrame) :=
  enterDense_adapter fun ⟨_, ⟨⟩⟩ => hEn _

private theorem enterDenseCong_implies_call {Γ : Env}
    (hEn : Γ.Has "kissat_enter_dense_mode_cong" enterDenseModeCongSpec) :
    Γ.Has "kissat_enter_dense_mode_cong" (probeEnterDenseCallSpec [] probeEmpFrame) :=
  enterDense_adapter fun ⟨_, ⟨⟩⟩ => hEn _

private theorem enterDenseEx_implies_call {Γ : Env}
    (hEn : Γ.Has "kissat_enter_dense_mode_extended" enterDenseModeExtendedSpec) :
    Γ.Has "kissat_enter_dense_mode_extended" (probeEnterDenseCallSpec [.bool] probeEmpFrame) :=
  enterDense_adapter fun ⟨_, _, ⟨⟩⟩ => hEn _

private theorem flushTrail_implies_with {Γ : Env}
    (hFl : Γ.Has "kissat_flush_trail" PropSearch.flushTrailSpec) :
    Γ.Has "kissat_flush_trail" (probeFlushTrailSpecWith probeEmpFrame) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hm, hQ⟩
  obtain ⟨F_cur, hspW⟩ := hsp
  have hft_sub : flushTrailArrs ⊆ probeArrs := by decide
  have hcarve := probeMem_carve_sub flushTrailArrs hft_sub flushTrailArrs_nodup hp h ext vs
    (probeEmpFrame hp h ⋆ R) m (by rwa [sep_assoc] at hm)
  refine hFl (hp, ()) m Q X ⟨F0, F_cur, h, ext, vs,
    ArrSet h (probeArrs.filter (· ∉ flushTrailArrs)) vs ⋆ swpSchedRegion h ⋆
      probeEmpFrame hp h ⋆ R,
    hm6, PropSearchHdrBounds.ofDenseCaps hb.dense hb.caps, arrLensOk_mono hft_sub hl,
    hspW.witness, hspW.watch_ok, hspW.arena_nodup, hspW.dense_zero,
    by unfold FlushTrailM6Mem; simpa only [sep_assoc] using hcarve, ?_⟩
  intro r h' ext' vs' m' hm6' _ hfp' hb_ps' hl_ft' _ hgu23 _ hcr_ne20 _ hwat' hnd' hperm'
    hr _ hfl_le _ _ _ hr20 hr0 hr1 hm'
  let vs'' := mergeArrVals flushTrailArrs vs' vs
  have hm_all : (ProbeMem hp h' ext' vs'' ⋆ probeEmpFrame hp h' ⋆ R) m' := by
    have hm1 := probeMem_merge_sub flushTrailArrs hft_sub flushTrailArrs_nodup hp hfp'.cfg
      (Rest := probeEmpFrame hp h ⋆ R)
      (by unfold FlushTrailM6Mem at hm'; simpa only [sep_assoc] using hm')
    have hmc : probeEmpFrame hp h = probeEmpFrame hp h' := rfl
    rw [← hmc, sep_assoc]; exact hm1
  have hmax : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfp'.cfg
  have htmp : h'.tmp_len = h.tmp_len := by rw [hfp'.exact_eq]; rfl
  have hmc : h'.min_clr_len = h.min_clr_len := by rw [hfp'.exact_eq]; rfl
  have hel : h'.extend_len = h.extend_len := by rw [hfp'.exact_eq]; rfl
  have hdl : h'.delayed_cap = h.delayed_cap := congrArg FullHdrCfg.delayed_cap hfp'.cfg
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hfp'.cfg
  have hex : h'.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hfp'.cfg
  have hrd : h'.red_cap = h.red_cap := congrArg FullHdrCfg.red_cap hfp'.cfg
  have hb' : ProbeHdrBounds h' :=
    { dense := hb_ps'.dense
      caps := ⟨hdl ▸ hb.caps.delayed_cap_lt, hsc ▸ hb.caps.scratch_cap_lt⟩
      tmp_len_le := htmp ▸ hmax ▸ hb.tmp_len_le
      min_clr_len_le := hmc ▸ hmax ▸ hb.min_clr_len_le
      extend_cap_lt := hex ▸ hb.extend_cap_lt
      red_cap_lt := hrd ▸ hb.red_cap_lt
      extend_len_le := hel ▸ hex ▸ hb.extend_len_le }
  refine hQ r h' ext' vs'' m' hm6' hfp'.cfg hb' (arrLensOk_merge_sub hfp'.cfg hl_ft' hl)
    hfl_le hr (fun h20 => (hr20 h20).1) (fun hne => ?_) hfp'.probing hm_all
  have hcl0' : h'.cur_level = 0#64 := by
    rcases hr with rfl | rfl | rfl
    · exact (hr0 rfl).1
    · exact (hr1 rfl).1
    · exact absurd rfl hne
  have hw'' : CoreWitnessInv F0 F_cur h' vs'' :=
    coreWitnessInv_congr_vals (vs₁ := vs') (vs₂ := vs'')
      (mergeArrVals_mem (a := .values) (by decide))
      (mergeArrVals_mem (a := .level) (by decide))
      (mergeArrVals_mem (a := .reason) (by decide))
      (mergeArrVals_mem (a := .trail) (by decide))
      (mergeArrVals_mem (a := .trail_pos) (by decide))
      (mergeArrVals_mem (a := .frame_trail) (by decide))
      (mergeArrVals_mem (a := .watch_vec) (by decide))
      (mergeArrVals_mem (a := .arena) (by decide))
      (mergeArrVals_mem (a := .watch_stk) (by decide)) (hcr_ne20 hne)
  have hmk : vs''.mark = vs.mark := mergeArrVals_not_mem (a := .mark) (by decide)
  have hlm : vs''.lit_mark = vs.lit_mark := mergeArrVals_not_mem (a := .lit_mark) (by decide)
  have har : vs''.arena = vs'.arena := mergeArrVals_mem (a := .arena) (by decide)
  have hwv : vs''.watch_vec = vs'.watch_vec := mergeArrVals_mem (a := .watch_vec) (by decide)
  have hws : vs''.watch_stk = vs'.watch_stk := mergeArrVals_mem (a := .watch_stk) (by decide)
  have hll : vs''.last_learned = vs.last_learned :=
    mergeArrVals_not_mem (a := .last_learned) (by decide)
  have hgu : vs''.glue_used = vs'.glue_used := mergeArrVals_mem (a := .glue_used) (by decide)
  exact ⟨F_cur,
    { witness := hw''
      watch_ok := fun hoom' => denseWatchLargeOk_congr (hwat'.2 hoom') rfl rfl rfl rfl har hwv hws
      cur_level_zero := hcl0'
      marks_clear := ⟨fun v hv => by rw [hmk]; exact hspW.marks_clear.1 v (hmax ▸ hv),
        fun l hl => by rw [hlm]; exact hspW.marks_clear.2 l (hmax ▸ hl)⟩
      arena_nodup := har ▸ hnd'
      last_learned := by
        rw [hfp'.arena_len, har, hll]
        exact arenaPermEq_pres_lastLearned hperm' hspW.last_learned
      first_red_ok := by
        have hfr : h'.first_reducible = h.first_reducible := by rw [hfp'.exact_eq]; rfl
        rw [FirstReducibleOk, hfp'.arena_len, hfr, har]
        exact arenaPermEq_pres_firstReducible hperm' hspW.first_red_ok
      dense_zero := hfp'.dense_mode.trans hspW.dense_zero
      swp_sched_len_le := by rw [hgu, hgu23, hmax]; exact hspW.swp_sched_len_le }⟩

private theorem resumeSparse_implies_with {Γ : Env}
    (hRes : Γ.Has "kissat_resume_sparse_nosort" resumeSparseNosortSpec) :
    Γ.Has "kissat_resume_sparse_nosort" (probeResumeSparseSpecWith probeEmpFrame) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hl, hdn, hm, hQ⟩
  have ⟨F_cur, hdW⟩ := hdn
  have hcarve := probeMem_carve_sub resumeSparseArrs resumeSparseArrs_subset_probeArrs
    resumeSparseArrs_nodup hp h ext vs (probeEmpFrame hp h ⋆ R) m (by rwa [sep_assoc] at hm)
  refine hRes (hp, ()) m Q X ⟨h, F0, ext, vs,
    ArrSet h (probeArrs.filter (· ∉ resumeSparseArrs)) vs ⋆ swpSchedRegion h ⋆
      probeEmpFrame hp h ⋆ R,
    hm6, hb.dense, hb.caps, arrLensOk_mono resumeSparseArrs_subset_probeArrs hl,
    ⟨F_cur, hdW.witness.toLevel0 hdW.cur_level_zero⟩,
    hdW.arena_nodup, hdW.last_learned, hdW.first_red_ok, hdW.dense_nz,
    by simpa only [sep_assoc] using hcarve, ?_⟩
  intro r h' ext' vs' m' hm6' _ hfr' hd' hl' hw' hnd' hll' hfrok' hdm0 hwat' hfl' hr h20
    hgu23 hm'
  let vs'' := mergeArrVals resumeSparseArrs vs' vs
  have hm_all : (ProbeMem hp h' ext' vs'' ⋆ probeEmpFrame hp h' ⋆ R) m' := by
    have hm1 := probeMem_merge_sub resumeSparseArrs resumeSparseArrs_subset_probeArrs
      resumeSparseArrs_nodup hp hfr'.cfg (Rest := probeEmpFrame hp h ⋆ R)
      (by simpa only [sep_assoc] using hm')
    rw [← probeEmpFrame_ok hp h h' hfr', sep_assoc]; exact hm1
  exact hQ r h' ext' vs'' m' hm6' hfr'.cfg (probeHdrBounds_of_denseFrame hfr' hd' hb)
    (arrLensOk_merge_sub hfr'.cfg hl' hl)
    (fun hne =>
      probeSparseInv_of_resume hfr' hdn hw' (hwat' hne) hnd' hll' hfrok' hdm0 hgu23)
    hfl' hr h20 hm_all

private theorem transRed_implies_with {Γ : Env}
    (hTr : Γ.Has "kissat_transitive_reduction" transitiveReductionSpec) :
    Γ.Has "kissat_transitive_reduction" (probeTransRedSpecWith probeEmpFrame) := by
  rintro ⟨hp, tl, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hm, hQ⟩
  have ⟨F_cur, hspW⟩ := hsp
  have hcarve := probeMem_carve_sub transReductionArrs transReductionArrs_subset_probeArrs
    (by decide) hp h ext vs (probeEmpFrame hp h ⋆ R) m (by rwa [sep_assoc] at hm)
  refine hTr (hp, tl, ()) m Q X ⟨h, F0, F_cur, ext, vs,
    ArrSet h (probeArrs.filter (· ∉ transReductionArrs)) vs ⋆ swpSchedRegion h ⋆
      probeEmpFrame hp h ⋆ R,
    hm6, hb.dense, hb.caps, arrLensOk_mono transReductionArrs_subset_probeArrs hl,
    hspW.witness, hspW.watch_ok, hspW.arena_nodup, hspW.dense_zero,
    by simpa only [sep_assoc] using hcarve, ?_⟩
  intro r h' ext' vs' m' hm6' _ hfr' hd' hl' hw' hwat' hperm hr h20 hgu23 hm'
  let vs'' := mergeArrVals transReductionArrs vs' vs
  have hm_all : (ProbeMem hp h' ext' vs'' ⋆ probeEmpFrame hp h' ⋆ R) m' := by
    have hm1 := probeMem_merge_sub transReductionArrs transReductionArrs_subset_probeArrs
      (by decide) hp hfr'.hdr.cfg (Rest := probeEmpFrame hp h ⋆ R)
      (by simpa only [sep_assoc] using hm')
    rw [← probeEmpFrame_ok hp h h' hfr'.hdr, sep_assoc]; exact hm1
  exact hQ r h' ext' vs'' m' hm6' hfr'.hdr.cfg
    (probeHdrBounds_of_denseFrame hfr'.hdr hd' hb)
    (arrLensOk_merge_sub hfr'.hdr.cfg hl' hl)
    (probeSparseInv_of_transReduction hfr' hsp hw' hwat' hperm hgu23)
    hfr'.fuel_le hfr'.probing hr h20 hm_all

private theorem mkProbeDeps {Γ : Env} (hDeps : Γ.Sat deps) (hOwn : Γ.Sat Spec.Probe.specs) :
    ProbeFramedDeps Γ probeEmpFrame :=
  have hTiers : Γ.Sat Spec.Tiers.specs := by sat_proj hDeps
  have hDense : Γ.Sat Spec.Dense.specs := by sat_proj hDeps
  have hPS : Γ.Sat Spec.PropSearch.specs := by sat_proj hDeps
  have hTrans : Γ.Sat Spec.Transitive.specs := by sat_proj hDeps
  have hF64 : Γ.Sat Spec.Float64.specs := by sat_proj hDeps
  have hLim : Γ.Sat Spec.Limits.specs := by sat_proj hDeps
  { probeDt := probeDt_implies_hPres <| SpecTable.has_at hOwn 0 rfl (by xfree)
  , delaying := delaying_implies_hPres <| SpecTable.has_at hTiers 10 rfl (by xfree)
  , reduceDelay := reduceDelay_implies_hPres <| SpecTable.has_at hTiers 12 rfl (by xfree)
  , bumpDelay := bumpDelay_implies_hPres <| SpecTable.has_at hTiers 11 rfl (by xfree)
  , extGet64 := extGet64_implies_hPres <| SpecTable.has_at hLim 11 rfl (by xfree)
  , getWm := getWm_implies_probeWm <| SpecTable.has_at hTiers 13 rfl (by
      rintro ⟨_, k, ⟨⟩⟩ _ _ _ _ hwm
      by_cases hk : k.toNat < 8 <;>
        simpa [Spec.Tiers.getWatermarkSpec, Spec.Tiers.wmGetSpec, hk] using hwm)
  , setWm := setWm_implies_probeWm <| SpecTable.has_at hTiers 14 rfl (by
      rintro ⟨_, k, _, ⟨⟩⟩ _ _ _ _ hwm
      by_cases hk : k.toNat < 8 <;>
        simpa [Spec.Tiers.setWatermarkSpec, Spec.Tiers.wmSetSpec, hk] using hwm)
  , flushTrail := flushTrail_implies_with <| SpecTable.has_at hPS 6 rfl (by xfree)
  , enterDense := enterDense_implies_call <|
      SpecTable.has_at hDense 4 rfl (by xfree)
  , enterDenseCong := enterDenseCong_implies_call <|
      SpecTable.has_at hDense 3 rfl (by xfree)
  , enterDenseEx := enterDenseEx_implies_call <|
      SpecTable.has_at hDense 2 rfl (fun _ _ _ _ _ h => h)
  , resumeSparse := resumeSparse_implies_with <|
      SpecTable.has_at hDense 5 rfl (fun _ _ _ _ _ h => h)
  , transRed := transRed_implies_with <|
      SpecTable.has_at hTrans 3 rfl (by xfree)
  , nlogpown := SpecTable.has_at hF64 13 rfl (by xfree)
  , f64Mul := SpecTable.has_at hF64 5 rfl (by xfree)
  , f64ToU64 := SpecTable.has_at hF64 9 rfl (by xfree)
  , scaleDeltaProbe := scaleDelta_implies_with <| SpecTable.has_at hLim 3 rfl (by xfree)
  , classify := SpecTable.has_at hDeps.right 0 rfl (classifySpecWith_xfree probeEmpFrame)
  , congruence := SpecTable.has_at hDeps.right 1 rfl
      (probeDenseCallSpec_xfree [i64] true probeEmpFrame)
  , substitute := SpecTable.has_at hDeps.right 2 rfl
      (probeSparseM6CallSpec_xfree [] probeEmpFrame false)
  , backbone := SpecTable.has_at hDeps.right 3 rfl
      (probeSparseM6CallSpec_xfree [i64] probeEmpFrame)
  , vivify := SpecTable.has_at hDeps.right 4 rfl
      (probeSparseM6CallSpec_xfree [] probeEmpFrame)
  , sweep := SpecTable.has_at hDeps.right 5 rfl
      (probeDenseCallSpec_xfree [i64, i64] true probeEmpFrame)
  , factor := SpecTable.has_at hDeps.right 6 rfl
      (probeDenseCallSpec_xfree [i64] false probeEmpFrame) }

public theorem cert : SegCert deps Src.Probe.fns Spec.Probe.specs := by
  intro Γ hDeps hOwn
  have pdeps := mkProbeDeps hDeps hOwn
  have hTiers : Γ.Sat Spec.Tiers.specs := by sat_proj hDeps
  simp only [Src.Probe.fns, Spec.Probe.specs]
  refine ⟨?_, ?_, trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_probe_delta_ticks_wp Γ (SpecTable.has_at hTiers 13 rfl (by
        rintro ⟨_, k, ⟨⟩⟩ _ _ _ _ hwm
        by_cases hk : k.toNat < 8 <;>
          simpa [Spec.Tiers.getWatermarkSpec, Spec.Tiers.wmGetSpec, hk] using hwm))⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_probe_wp Γ pdeps⟩

@[expose] public def subsysCert : SubsystemCert :=
  ⟨Src.Probe.fns, Spec.Probe.specs, deps, specs_sigs, specs_noExit, cert⟩

end LeanQbe.T.Examples.Kissat.Proofs.Probe

namespace LeanQbe.T.Examples.Kissat.Proofs.Sweep

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Src.Sweep

/-- Small-footprint upstream specification table covering all `15` `extern` callees of
`Src.Sweep`. -/
@[expose] public def deps : List SpecEntry := sweepDeps

public theorem specs_sigs :
    Spec.Sweep.specs.map SpecEntry.sig = Src.Sweep.fns.map Fn.sig := rfl

public theorem specs_nodup : (Spec.Sweep.specs.map SpecEntry.name).Nodup := by decide

public theorem specs_noExit : Spec.Sweep.specs.all SpecEntry.noExit = true := rfl

public theorem cert : SegCert deps Src.Sweep.fns Spec.Sweep.specs := by
  intro Γ hDeps hOwn
  have hMaxV := has_kitten_max_vars hDeps
  have hInit := has_kitten_init hDeps
  have hAddCl := has_kitten_add_clause hDeps
  have hSaveCore := has_kitten_save_core_to_top hDeps
  have hKitSolve := has_kitten_solve hDeps
  have hFlip := has_kitten_flip_literal hDeps
  have hUnit := has_kissat_assign_unit hDeps
  have hAddBin := has_kissat_new_binary_clause_raw hDeps
  have hFind := has_kissat_congruence_find hDeps
  have hPush := has_kissat_push_watch hDeps
  have hOcc := has_kissat_count_occurrences hDeps
  have hDenseProp := has_kissat_dense_propagate hDeps
  have hMarkAdd := has_kissat_mark_added_literal hDeps
  have hFwdMark := has_kissat_forward_mark_removed_clause hDeps
  have hArenaNext := has_kissat_arena_next hDeps
  have hApplyCore : Γ.Has "kissat_sweep_apply_core" Spec.Sweep.sweepApplyCoreSpec :=
    SpecTable.has_at hOwn 0 rfl (by xfree)
  have hAddImp : Γ.Has "kissat_sweep_add_imported_clause" Spec.Sweep.sweepAddImportedSpec :=
    SpecTable.has_at hOwn 1 rfl (by xfree)
  have hCone : Γ.Has "kissat_sweep_add_cone" Spec.Sweep.sweepConeSpec :=
    SpecTable.has_at hOwn 2 rfl (by xfree)
  have hSig : Γ.Has "kissat_sweep_refine_signatures" Spec.Sweep.sweepRefineSigSpec :=
    SpecTable.has_at hOwn 3 rfl (by xfree)
  have hRand : Γ.Has "kissat_sweep_randomize_phases" Spec.Sweep.sweepRandPhasesSpec :=
    SpecTable.has_at hOwn 4 rfl (by xfree)
  have hSolve : Γ.Has "kissat_sweep_solve" Spec.Sweep.sweepSolveSpec :=
    SpecTable.has_at hOwn 5 rfl (by xfree)
  have hSim : Γ.Has "kissat_sweep_simulate" Spec.Sweep.sweepSimSpec :=
    SpecTable.has_at hOwn 6 rfl (by xfree)
  have hRefStack :
      Γ.Has "kissat_sweep_refine_partition_stack" Spec.Sweep.sweepRefinePartStackSpec :=
    SpecTable.has_at hOwn 7 rfl (by xfree)
  have hUnits : Γ.Has "kissat_sweep_backbone_units" Spec.Sweep.sweepUnitsSpec :=
    SpecTable.has_at hOwn 8 rfl (by xfree)
  have hElsAr : Γ.Has "kissat_sweep_substitute_arena" Spec.Sweep.sweepElsArSpec :=
    SpecTable.has_at hOwn 9 rfl (by xfree)
  have hElsLit : Γ.Has "kissat_sweep_substitute_literal" Spec.Sweep.sweepElsLitSpec :=
    SpecTable.has_at hOwn 10 rfl (by xfree)
  have hClasses : Γ.Has "kissat_sweep_equivalence_classes" Spec.Sweep.sweepClassesSpec :=
    SpecTable.has_at hOwn 11 rfl (by xfree)
  have hVar : Γ.Has "kissat_sweep_variable" Spec.Sweep.sweepVarSpec :=
    SpecTable.has_at hOwn 12 rfl (by xfree)
  have hSIn : Γ.Has "kissat_sweep_schedule_inner" Spec.Sweep.sweepScheduleInnerSpec :=
    SpecTable.has_at hOwn 13 rfl (by xfree)
  have hSOut : Γ.Has "kissat_sweep_schedule_outer" Spec.Sweep.sweepScheduleOuterSpec :=
    SpecTable.has_at hOwn 14 rfl (by xfree)
  have hSNext : Γ.Has "kissat_sweep_next_scheduled" Spec.Sweep.sweepNextScheduledSpec :=
    SpecTable.has_at hOwn 15 rfl (by xfree)
  have hCands : Γ.Has "kissat_sweep_collect_candidates" Spec.Sweep.sweepCollectCandsSpec :=
    SpecTable.has_at hOwn 16 rfl (by xfree)
  have hVars : Γ.Has "kissat_sweep_variables" Spec.Sweep.sweepVarsSpec :=
    SpecTable.has_at hOwn 17 rfl (by xfree)
  simp only [Src.Sweep.fns, Spec.Sweep.specs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_sweep_apply_core_wp Γ hMaxV hUnit⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_sweep_add_imported_clause_wp Γ hMaxV hAddCl⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_sweep_add_cone_wp Γ hMaxV hInit hAddImp hFwdMark hArenaNext⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_sweep_refine_signatures_wp Γ hMaxV⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_sweep_randomize_phases_wp Γ hMaxV⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_sweep_solve_wp Γ hRand hKitSolve⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_sweep_simulate_wp Γ hMaxV hSolve hSig⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_sweep_refine_partition_stack_wp Γ hMaxV⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_sweep_backbone_units_wp Γ hMaxV hFlip hSolve hRefStack hSaveCore hApplyCore hUnit⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_sweep_substitute_arena_wp Γ hFwdMark hUnit hPush hMarkAdd⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_sweep_substitute_literal_wp Γ hMaxV hUnit hPush hElsAr⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_sweep_equivalence_classes_wp Γ hMaxV hFlip hSolve hRefStack hSaveCore hApplyCore
        hAddBin hElsLit⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_sweep_variable_wp Γ hMaxV hFind hCone hSim hSaveCore hApplyCore hUnits hClasses
        hDenseProp⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_sweep_schedule_inner_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_sweep_schedule_outer_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_sweep_next_scheduled_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_sweep_collect_candidates_wp Γ hOcc⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_sweep_variables_wp Γ hMaxV hDenseProp hOcc hSIn hSOut hSNext hCands hVar hFind⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_sweep_wp Γ hMaxV hVars⟩

@[expose] public def subsysCert : SubsystemCert :=
  ⟨Src.Sweep.fns, Spec.Sweep.specs, deps, specs_sigs, specs_noExit, cert⟩

end LeanQbe.T.Examples.Kissat.Proofs.Sweep

namespace LeanQbe.T.Examples.Kissat.Proofs.Watch

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Src.Watch

public theorem specs_length : Spec.Watch.specs.length = 17 := rfl

public theorem specs_sigs :
    Spec.Watch.specs.map SpecEntry.sig = Src.Watch.fns.map Fn.sig := rfl

public theorem specs_nodup : (Spec.Watch.specs.map SpecEntry.name).Nodup := by decide

public theorem specs_noExit : Spec.Watch.specs.all SpecEntry.noExit = true := rfl

/-- Closed upward-only `SegCert` covering all `17` functions in `Src.Watch.fns` (`0` deps). -/
public theorem cert : SegCert [] Src.Watch.fns Spec.Watch.specs := by
  intro Γ _ hOwn
  have hSift : Γ.Has "kissat_vector_sift" vectorSiftSpec :=
    SpecTable.has_at hOwn 0 rfl vectorSiftSpec_xfree
  have hRadix : Γ.Has "kissat_vector_radix_sort" vectorRadixSortSpec :=
    SpecTable.has_at hOwn 1 rfl vectorRadixSortSpec_xfree
  have hDefragImpl : Γ.Has "kissat_defrag_vectors_impl" defragVectorsImplSpec :=
    SpecTable.has_at hOwn 2 rfl defragVectorsImplSpec_xfree
  have hSlow : Γ.Has "kissat_push_watch_slow" pushWatchSlowSpec :=
    SpecTable.has_at hOwn 3 rfl pushWatchSlowSpec_xfree
  have hImpl : Γ.Has "kissat_push_watch_impl" pushWatchImplSpec :=
    SpecTable.has_at hOwn 4 rfl pushWatchImplSpec_xfree
  have hDefrag : Γ.Has "kissat_defrag_vectors" defragVectorsSpec :=
    SpecTable.has_at hOwn 5 rfl defragVectorsSpec_xfree
  have hRem : Γ.Has "kissat_remove_binary_watch" removeBinaryWatchSpec :=
    SpecTable.has_at hOwn 10 rfl removeBinaryWatchSpec_xfree
  simp only [Src.Watch.fns, Spec.Watch.specs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_vector_sift_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_vector_radix_sort_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_defrag_vectors_impl_wp Γ hSift hRadix⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_push_watch_slow_wp Γ hDefragImpl⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_push_watch_impl_wp Γ hSlow⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_defrag_vectors_wp Γ hDefragImpl⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_push_watch_wp Γ hImpl⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_pop_watch_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_unwatch_large_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_has_binary_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_remove_binary_watch_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_delete_binary_wp Γ hRem⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_prioritize_binaries_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_sort_binary_watches_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_has_ternary_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_factor_unwatch_large_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_factor_flush_large_wp Γ hDefrag⟩

@[expose] public def subsysCert : SubsystemCert :=
  ⟨Src.Watch.fns, Spec.Watch.specs, [], specs_sigs, specs_noExit, cert⟩

end LeanQbe.T.Examples.Kissat.Proofs.Watch
