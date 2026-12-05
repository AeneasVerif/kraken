/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Compact
public import LeanQbe.T.Examples.Kissat.Spec.Arena
public import LeanQbe.T.Examples.Kissat.Spec.Float64
public import LeanQbe.T.Examples.Kissat.Spec.Collect
public import LeanQbe.T.Examples.Kissat.Spec.Heap
public import LeanQbe.T.Examples.Kissat.Spec.Compact
public import LeanQbe.T.Examples.Kissat.Proofs.Compact.Callees
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Learn.Deps
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Compact.kissat_compacting
import LeanQbe.T.Examples.Kissat.Proofs.Compact.kissat_compact_flush_trail
import LeanQbe.T.Examples.Kissat.Proofs.Compact.kissat_compact_mark_live
import LeanQbe.T.Examples.Kissat.Proofs.Compact.kissat_compact_assign_map
import LeanQbe.T.Examples.Kissat.Proofs.Compact.kissat_compact_record_extend
import LeanQbe.T.Examples.Kissat.Proofs.Compact.kissat_compact_binaries
import LeanQbe.T.Examples.Kissat.Proofs.Compact.kissat_compact_arena
import LeanQbe.T.Examples.Kissat.Proofs.Compact.kissat_compact_variables
import LeanQbe.T.Examples.Kissat.Proofs.Compact.kissat_compact_queue_sift
import LeanQbe.T.Examples.Kissat.Proofs.Compact.kissat_compact_queue
import LeanQbe.T.Examples.Kissat.Proofs.Compact.kissat_compact_heap_sift
import LeanQbe.T.Examples.Kissat.Proofs.Compact.kissat_compact_heap
import LeanQbe.T.Examples.Kissat.Proofs.Compact.kissat_compact

/-!
# Canonical Upward-Only Certificate Hub for `Compact` (`Proofs.Compact`)

Assembles `SegCert compactDeps Src.Compact.fns Spec.Compact.specs` over all `13` migrated
Kissat `Compact` functions with `0` `Proof.*` imports, `0` `FullMem`, and `0` `public section`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Compact

open LeanQbe.T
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

/-- Canonical segment certificate covering all `13` functions of `Kissat.Src.Compact`. -/
public theorem cert : SegCert compactDeps Src.Compact.fns Spec.Compact.specs := by
  intro Γ hDeps hOwn
  have hArena : Γ.Sat Spec.Arena.specs := fun e he => hDeps e (by simp [compactDeps, he])
  have hNext : Γ.Has "kissat_arena_next" arenaNextSpec :=
    Spec.Arena.has_kissat_arena_next hArena
  have hMul : Γ.Has "f64u_mul" Spec.Float64.f64uMulSpec :=
    hDeps.has (e := ⟨"f64u_mul", [i64, i64], [i64], Spec.Float64.f64uMulSpec, true⟩)
      (by simp [compactDeps]) Spec.Float64.f64uMulSpec_xfree
  have hDiv : Γ.Has "f64u_div" Spec.Float64.f64uDivSpec :=
    hDeps.has (e := ⟨"f64u_div", [i64, i64], [i64], Spec.Float64.f64uDivSpec, true⟩)
      (by simp [compactDeps]) Spec.Float64.f64uDivSpec_xfree
  have hFrom : Γ.Has "f64u_from_u64" Spec.Float64.f64uFromU64Spec :=
    hDeps.has (e := ⟨"f64u_from_u64", [i64], [i64], Spec.Float64.f64uFromU64Spec, true⟩)
      (by simp [compactDeps]) Spec.Float64.f64uFromU64Spec_xfree
  have hTo : Γ.Has "f64u_to_u64" Spec.Float64.f64uToU64Spec :=
    hDeps.has (e := ⟨"f64u_to_u64", [i64], [i64], Spec.Float64.f64uToU64Spec, true⟩)
      (by simp [compactDeps]) Spec.Float64.f64uToU64Spec_xfree
  have hPush : Γ.Has "kissat_push_watch" Dense.pushWatchSpec :=
    hDeps.has (e := ⟨"kissat_push_watch", [i64, i32, i32, i32, i32], [.bool],
      Dense.pushWatchSpec, true⟩)
      (by simp [compactDeps]) Dense.pushWatchSpec_xfree
  have hPushHeap : Γ.Has "kissat_push_heap" Spec.Heap.pushHeapSpec :=
    hDeps.has (e := ⟨"kissat_push_heap", [i64, i32], [], Spec.Heap.pushHeapSpec, true⟩)
      (by simp [compactDeps]) Spec.Heap.pushHeapSpec_xfree
  have hDefrag : Γ.Has "kissat_defrag_vectors" Learn.defragVectorsSpec :=
    hDeps.has (e := ⟨"kissat_defrag_vectors", [i64], [], Learn.defragVectorsSpec, true⟩)
      (by simp [compactDeps]) Learn.defragVectorsSpec_xfree
  have hFlushExt : Γ.Has "kissat_flush_trail" compactFlushSpec :=
    hDeps.has (e := ⟨"kissat_flush_trail", [i64], [i64], compactFlushSpec, true⟩)
      (by simp [compactDeps]) compactFlushSpec_xfree
  have hMarkReasons : Γ.Has "kissat_mark_reason_clauses_impl" Spec.Collect.markReasonsSpec :=
    hDeps.has (e := ⟨"kissat_mark_reason_clauses_impl", [i64, .bool], [],
      Spec.Collect.markReasonsSpec, true⟩)
      (by simp [compactDeps]) Spec.Collect.markReasonsSpec_xfree
  have hRewatch : Γ.Has "kissat_rewatch_arena" Spec.Collect.rewatchArenaSpec :=
    hDeps.has (e := ⟨"kissat_rewatch_arena", [i64, i64], [.bool],
      Spec.Collect.rewatchArenaSpec, true⟩)
      (by simp [compactDeps]) rewatchArenaSpec_xfree
  have hFl := Spec.Compact.has_kissat_compact_flush_trail hOwn
  have hMp := Spec.Compact.has_kissat_compact_assign_map hOwn
  have hRe := Spec.Compact.has_kissat_compact_record_extend hOwn
  have hBn := Spec.Compact.has_kissat_compact_binaries hOwn
  have hAr := Spec.Compact.has_kissat_compact_arena hOwn
  have hVr := Spec.Compact.has_kissat_compact_variables hOwn
  have hSiftQ := Spec.Compact.has_kissat_compact_queue_sift hOwn
  have hQu := Spec.Compact.has_kissat_compact_queue hOwn
  have hHp := Spec.Compact.has_kissat_compact_heap hOwn
  simp only [Src.Compact.fns, compact_fns, Spec.Compact.specs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact SpecEntry.Impl.of (kissat_compacting_wp Γ hMul hDiv hFrom hTo)
  · exact SpecEntry.Impl.of (kissat_compact_flush_trail_wp Γ hFlushExt)
  · exact SpecEntry.Impl.of (kissat_compact_mark_live_wp Γ hNext)
  · exact SpecEntry.Impl.of (kissat_compact_assign_map_wp Γ)
  · exact SpecEntry.Impl.of (kissat_compact_record_extend_wp Γ)
  · exact SpecEntry.Impl.of (kissat_compact_binaries_wp Γ)
  · exact SpecEntry.Impl.of (kissat_compact_arena_wp Γ hNext hPush)
  · exact SpecEntry.Impl.of (kissat_compact_variables_wp Γ)
  · exact SpecEntry.Impl.of (kissat_compact_queue_sift_wp Γ)
  · exact SpecEntry.Impl.of (kissat_compact_queue_wp Γ hSiftQ)
  · exact SpecEntry.Impl.of (kissat_compact_heap_sift_wp Γ)
  · exact SpecEntry.Impl.of (kissat_compact_heap_wp Γ hPushHeap)
  · exact SpecEntry.Impl.of
      (kissat_compact_wp Γ hFl hMp hRe hMarkReasons hBn hDefrag hAr hVr hQu hHp hRewatch)

end LeanQbe.T.Examples.Kissat.Proofs.Compact
