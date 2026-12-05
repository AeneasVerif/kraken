/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Arena
public import LeanQbe.T.Examples.Kissat.Spec.Dense
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch
public import LeanQbe.T.Examples.Kissat.Src.Dense
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Deps
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Dense.kissat_count_occurrences
import LeanQbe.T.Examples.Kissat.Proofs.Dense.kissat_enter_dense_mode_opts
import LeanQbe.T.Examples.Kissat.Proofs.Dense.kissat_enter_dense_mode_extended
import LeanQbe.T.Examples.Kissat.Proofs.Dense.kissat_enter_dense_mode_cong
import LeanQbe.T.Examples.Kissat.Proofs.Dense.kissat_enter_dense_mode
import LeanQbe.T.Examples.Kissat.Proofs.Dense.kissat_resume_sparse_nosort
import LeanQbe.T.Examples.Kissat.Proofs.Dense.kissat_resume_sparse_mode
import LeanQbe.T.Examples.Kissat.Proofs.Dense.kissat_dense_propagate_literal
import LeanQbe.T.Examples.Kissat.Proofs.Dense.kissat_dense_propagate
import LeanQbe.T.Examples.Kissat.Proofs.Dense.kissat_dense_propagate_unit
import LeanQbe.T.Examples.Kissat.Proofs.Dense.kissat_dense_flush_units
import LeanQbe.T.Examples.Kissat.Proofs.Dense.kissat_forward_mark_removed_clause

/-!
# Canonical Upward-Only Certificate Hub for `Dense` (`Proofs.Dense`)

Assembles `SegCert deps Src.Dense.fns Spec.Dense.specs` from the `12` per-function FrameCalc
WP proofs under `LeanQbe.T.Examples.Kissat.Proofs.Dense.*` (`0` `Proof.*` imports, `0` `FullMem`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Dense

open LeanQbe.T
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

public theorem cert : SegCert deps Src.Dense.fns Spec.Dense.specs := by
  intro Γ hDeps hOwn
  have hAr : Γ.Sat Spec.Arena.specs := fun e he => hDeps e (by
    simp only [deps, List.mem_append]; exact Or.inl he)
  have hNext := Spec.Arena.has_kissat_arena_next hAr
  have hDec : Γ.Has "kissat_dec_clause_count" Spec.Limits.decClauseCountSpec :=
    Env.Sat.has hDeps
      (e := ⟨"kissat_dec_clause_count", [i64, i32], [], Spec.Limits.decClauseCountSpec, true⟩)
      (by simp [deps]) (by xfree)
  have hBt : Γ.Has "kissat_backtrack" backtrackSpec :=
    Env.Sat.has hDeps
      (e := ⟨"kissat_backtrack", [i64, i64], [], backtrackSpec, true⟩)
      (by simp [deps]) backtrackSpec_xfree
  have hFlush : Γ.Has "kissat_flush_trail" Spec.PropSearch.flushTrailSpec :=
    Env.Sat.has hDeps
      (e := ⟨"kissat_flush_trail", [i64], [i64], Spec.PropSearch.flushTrailSpec, true⟩)
      (by simp [deps]) Spec.PropSearch.flushTrailSpec_xfree
  have hFlushDense : Γ.Has "kissat_flush_trail" flushTrailSpec :=
    fun a m Q X hs => hFlush a m Q X (dense_flushTrail_le_propSearch a m Q X hs)
  have hCollect : Γ.Has "kissat_sparse_collect" sparseCollectSpec :=
    Env.Sat.has hDeps
      (e := ⟨"kissat_sparse_collect", [i64], [i64], sparseCollectSpec, true⟩)
      (by simp [deps]) sparseCollectSpec_xfree
  have hProp : Γ.Has "kissat_search_propagate" searchPropagateSpec :=
    Env.Sat.has hDeps
      (e := ⟨"kissat_search_propagate", [i64], [i64], searchPropagateSpec, true⟩)
      (by simp [deps]) searchPropagateSpec_xfree
  have hFlushBin : Γ.Has "kissat_flush_binary_watches" flushBinaryWatchesSpec :=
    Env.Sat.has hDeps
      (e := ⟨"kissat_flush_binary_watches", [i64], [], flushBinaryWatchesSpec, true⟩)
      (by simp [deps]) flushBinaryWatchesSpec_xfree
  have hFlushDedup : Γ.Has "kissat_flush_large_watches_dedup"
      Spec.Collect.flushLargeWatchesDedupSpec :=
    Env.Sat.has hDeps
      (e := ⟨"kissat_flush_large_watches_dedup", [i64], [],
        Spec.Collect.flushLargeWatchesDedupSpec, true⟩)
      (by simp [deps]) Spec.Collect.flushLargeWatchesDedupSpec_xfree
  have hFlushConn : Γ.Has "kissat_flush_large_connected" Spec.Collect.flushLargeConnectedSpec :=
    Env.Sat.has hDeps
      (e := ⟨"kissat_flush_large_connected", [i64], [],
        Spec.Collect.flushLargeConnectedSpec, true⟩)
      (by simp [deps]) Spec.Collect.flushLargeConnectedSpec_xfree
  have hFlushElim : Γ.Has "kissat_flush_elim_large_clauses"
      Spec.Collect.flushElimLargeClausesSpec :=
    Env.Sat.has hDeps
      (e := ⟨"kissat_flush_elim_large_clauses", [i64], [],
        Spec.Collect.flushElimLargeClausesSpec, true⟩)
      (by simp [deps]) Spec.Collect.flushElimLargeClausesSpec_xfree
  have hWatchLarge : Γ.Has "kissat_watch_large_clauses" Spec.Collect.watchLargeClausesSpec :=
    Env.Sat.has hDeps
      (e := ⟨"kissat_watch_large_clauses", [i64], [],
        Spec.Collect.watchLargeClausesSpec, true⟩)
      (by simp [deps]) Spec.Collect.watchLargeClausesSpec_xfree
  have hPush : Γ.Has "kissat_push_watch" pushWatchSpec :=
    Env.Sat.has hDeps
      (e := ⟨"kissat_push_watch", [i64, i32, i32, i32, i32], [.bool], pushWatchSpec, true⟩)
      (by simp [deps]) pushWatchSpec_xfree
  have hAssign : Γ.Has "kissat_assign_at_level" assignAtLevelSpec :=
    Env.Sat.has hDeps
      (e := ⟨"kissat_assign_at_level", [i64, i32, i32, i32], [], assignAtLevelSpec, true⟩)
      (by simp [deps]) assignAtLevelSpec_xfree
  have hUnit : Γ.Has "kissat_assign_unit" assignUnitSpec :=
    Env.Sat.has hDeps
      (e := ⟨"kissat_assign_unit", [i64, i32], [.bool], assignUnitSpec, true⟩)
      (by simp [deps]) assignUnitSpec_xfree
  have hOpts := Spec.Dense.has_kissat_enter_dense_mode_opts hOwn
  have hLit := Spec.Dense.has_kissat_dense_propagate_literal hOwn
  have hDenseProp := Spec.Dense.has_kissat_dense_propagate hOwn
  have hPUnit := Spec.Dense.has_kissat_dense_propagate_unit hOwn
  simp only [Src.Dense.fns, Spec.Dense.specs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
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
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_dense_propagate_unit_wp Γ hUnit hDec⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_dense_flush_units_wp Γ hDenseProp hDec⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_forward_mark_removed_clause_wp Γ⟩

end LeanQbe.T.Examples.Kissat.Proofs.Dense
