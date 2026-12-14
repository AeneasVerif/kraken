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
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.SubsystemCert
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

/-!
# Canonical Upward-Only Certificate Hub for `Compact` (`Proofs.Compact`)

Assembles `SegCert compactDeps Src.Compact.fns Spec.Compact.specs` over all `11` migrated
Kissat `Compact` functions with `0` `Proof.*` imports, `0` `FullMem`, and `0` `public section`.
-/

set_option autoImplicit false
set_option framecalc.check true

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
  have hNext := Spec.Arena.has_kissat_arena_next hDeps.left
  have hExt := hDeps.right
  have hMul : Γ.Has "f64u_mul" Spec.Float64.f64uMulSpec :=
    SpecTable.has_at hExt 0 rfl Spec.Float64.f64uMulSpec_xfree
  have hDiv : Γ.Has "f64u_div" Spec.Float64.f64uDivSpec :=
    SpecTable.has_at hExt 1 rfl (by xfree)
  have hFrom : Γ.Has "f64u_from_u64" Spec.Float64.f64uFromU64Spec :=
    SpecTable.has_at hExt 2 rfl Spec.Float64.f64uFromU64Spec_xfree
  have hTo : Γ.Has "f64u_to_u64" Spec.Float64.f64uToU64Spec :=
    SpecTable.has_at hExt 3 rfl (by xfree)
  have hPush : Γ.Has "kissat_push_watch" Dense.pushWatchSpec :=
    SpecTable.has_at hExt 4 rfl Dense.pushWatchSpec_xfree
  have hPushHeap : Γ.Has "kissat_push_heap" Spec.Heap.pushHeapSpec :=
    SpecTable.has_at hExt 5 rfl Spec.Heap.pushHeapSpec_xfree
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
