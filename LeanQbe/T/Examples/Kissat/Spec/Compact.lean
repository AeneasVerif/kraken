/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Compact.Base
public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compacting
public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_flush_trail
public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_mark_live
public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_assign_map
public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_record_extend
public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_binaries
public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_arena
public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_variables
public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_queue_sift
public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_queue
public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_heap_sift
public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_heap
public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `Compact` (`Spec.Compact`)

Re-exports all `13` per-function `Compact` contracts and defines `specs`, `specs_nodup`,
`specs_noExit`, `specs_xfree`, `mem_*`, and `has_*` (`0` `Src.*` imports, `0` `Proof.*` imports,
`0` `: Spec` contracts in hub).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Compact

open LeanQbe.T

/-- Canonical `SpecEntry` table matching `Src.Compact.fns` 1-to-1 (`13` rows). -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_compacting", [i64], [.bool], compactNeededSpec, true⟩
  , ⟨"kissat_compact_flush_trail", [i64], [i64], compactFlushSpec, true⟩
  , ⟨"kissat_compact_mark_live", [i64], [], compactMarkLiveSpec, true⟩
  , ⟨"kissat_compact_assign_map", [i64], [i64], compactAssignMapSpec, true⟩
  , ⟨"kissat_compact_record_extend", [i64, i64, i64], [.bool], compactRecordExtSpec, true⟩
  , ⟨"kissat_compact_binaries", [i64, i64, i64], [], compactBinsSpec, true⟩
  , ⟨"kissat_compact_arena", [i64, i64], [i64], compactArenaSpec, true⟩
  , ⟨"kissat_compact_variables", [i64, i64, i64], [], compactVarsSpec, true⟩
  , ⟨"kissat_compact_queue_sift", [i64, i64, i64, i64], [], compactSiftQSpec, true⟩
  , ⟨"kissat_compact_queue", [i64, i64], [], compactQueueSpec, true⟩
  , ⟨"kissat_compact_heap_sift", [i64, i64, i64, i64, i64], [], compactSiftHSpec, true⟩
  , ⟨"kissat_compact_heap", [i64, i64], [], compactHeapSpec, true⟩
  , ⟨"kissat_compact", [i64], [i64], compactSpec, true⟩ ]

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

theorem specs_noExit : specs.all SpecEntry.noExit = true := rfl

theorem specs_xfree : ∀ e ∈ specs, Spec.XFree e.spec := by
  intro e he
  simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact compactNeededSpec_xfree
  · exact compactFlushSpec_xfree
  · exact compactMarkLiveSpec_xfree
  · exact compactAssignMapSpec_xfree
  · exact compactRecordExtSpec_xfree
  · exact compactBinsSpec_xfree
  · exact compactArenaSpec_xfree
  · exact compactVarsSpec_xfree
  · exact compactSiftQSpec_xfree
  · exact compactQueueSpec_xfree
  · exact compactSiftHSpec_xfree
  · exact compactHeapSpec_xfree
  · exact compactSpec_xfree

theorem mem_kissat_compacting :
    ⟨"kissat_compacting", [i64], [.bool], compactNeededSpec, true⟩ ∈ specs :=
  List.mem_cons_self

theorem mem_kissat_compact_flush_trail :
    ⟨"kissat_compact_flush_trail", [i64], [i64], compactFlushSpec, true⟩ ∈ specs :=
  .tail _ List.mem_cons_self

theorem mem_kissat_compact_mark_live :
    ⟨"kissat_compact_mark_live", [i64], [], compactMarkLiveSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ List.mem_cons_self)

theorem mem_kissat_compact_assign_map :
    ⟨"kissat_compact_assign_map", [i64], [i64], compactAssignMapSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ List.mem_cons_self))

theorem mem_kissat_compact_record_extend :
    ⟨"kissat_compact_record_extend", [i64, i64, i64], [.bool],
      compactRecordExtSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))

theorem mem_kissat_compact_binaries :
    ⟨"kissat_compact_binaries", [i64, i64, i64], [], compactBinsSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))

theorem mem_kissat_compact_arena :
    ⟨"kissat_compact_arena", [i64, i64], [i64], compactArenaSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))

theorem mem_kissat_compact_variables :
    ⟨"kissat_compact_variables", [i64, i64, i64], [], compactVarsSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))

theorem mem_kissat_compact_queue_sift :
    ⟨"kissat_compact_queue_sift", [i64, i64, i64, i64], [], compactSiftQSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))))

theorem mem_kissat_compact_queue :
    ⟨"kissat_compact_queue", [i64, i64], [], compactQueueSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ List.mem_cons_self))))))))

theorem mem_kissat_compact_heap_sift :
    ⟨"kissat_compact_heap_sift", [i64, i64, i64, i64, i64], [], compactSiftHSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ List.mem_cons_self)))))))))

theorem mem_kissat_compact_heap :
    ⟨"kissat_compact_heap", [i64, i64], [], compactHeapSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))))))

theorem mem_kissat_compact :
    ⟨"kissat_compact", [i64], [i64], compactSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))))))))

theorem has_kissat_compacting {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_compacting" compactNeededSpec :=
  Env.Sat.has h mem_kissat_compacting compactNeededSpec_xfree

theorem has_kissat_compact_flush_trail {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_compact_flush_trail" compactFlushSpec :=
  Env.Sat.has h mem_kissat_compact_flush_trail compactFlushSpec_xfree

theorem has_kissat_compact_mark_live {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_compact_mark_live" compactMarkLiveSpec :=
  Env.Sat.has h mem_kissat_compact_mark_live compactMarkLiveSpec_xfree

theorem has_kissat_compact_assign_map {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_compact_assign_map" compactAssignMapSpec :=
  Env.Sat.has h mem_kissat_compact_assign_map compactAssignMapSpec_xfree

theorem has_kissat_compact_record_extend {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_compact_record_extend" compactRecordExtSpec :=
  Env.Sat.has h mem_kissat_compact_record_extend compactRecordExtSpec_xfree

theorem has_kissat_compact_binaries {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_compact_binaries" compactBinsSpec :=
  Env.Sat.has h mem_kissat_compact_binaries compactBinsSpec_xfree

theorem has_kissat_compact_arena {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_compact_arena" compactArenaSpec :=
  Env.Sat.has h mem_kissat_compact_arena compactArenaSpec_xfree

theorem has_kissat_compact_variables {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_compact_variables" compactVarsSpec :=
  Env.Sat.has h mem_kissat_compact_variables compactVarsSpec_xfree

theorem has_kissat_compact_queue_sift {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_compact_queue_sift" compactSiftQSpec :=
  Env.Sat.has h mem_kissat_compact_queue_sift compactSiftQSpec_xfree

theorem has_kissat_compact_queue {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_compact_queue" compactQueueSpec :=
  Env.Sat.has h mem_kissat_compact_queue compactQueueSpec_xfree

theorem has_kissat_compact_heap_sift {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_compact_heap_sift" compactSiftHSpec :=
  Env.Sat.has h mem_kissat_compact_heap_sift compactSiftHSpec_xfree

theorem has_kissat_compact_heap {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_compact_heap" compactHeapSpec :=
  Env.Sat.has h mem_kissat_compact_heap compactHeapSpec_xfree

theorem has_kissat_compact {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_compact" compactSpec :=
  Env.Sat.has h mem_kissat_compact compactSpec_xfree

end LeanQbe.T.Examples.Kissat.Spec.Compact
