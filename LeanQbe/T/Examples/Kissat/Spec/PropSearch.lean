/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.Base
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_propagate_watch_overflow
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_flush_delayed_slow
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_flush_delayed_watches
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_propagate_ignore_hot
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_propagate_ignore
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_search_propagate
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_flush_trail
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch.kissat_propagate_beyond_conflicts
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `PropSearch` (`Spec.PropSearch`)

Re-exports all `8` per-function canonical small-footprint specifications and defines `specs`
matching `Src.PropSearch.fns` 1-to-1 (`0` `Src.*` imports, `0` `Proof.*` imports,
`0` `: Spec` declarations in hub, `0` `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Spec.PropSearch

open LeanQbe.T

/-- Canonical `8`-row `SpecEntry` table matching `Src.PropSearch.fns` 1-to-1. -/
@[expose] public def specs : List SpecEntry :=
  [ ⟨"kissat_propagate_watch_overflow", [i64, i32, i32, i32], [.bool],
      propagateWatchOverflowSpec, true⟩
  , ⟨"kissat_flush_delayed_slow", [i64, i64, i64], [.bool],
      flushDelayedSlowSpec, true⟩
  , ⟨"kissat_flush_delayed_watches", [i64, i64], [.bool],
      flushDelayedWatchesSpec, true⟩
  , ⟨"kissat_propagate_ignore_hot", [i64, i64], [i64],
      propagateIgnoreHotSpec, true⟩
  , ⟨"kissat_propagate_ignore", [i64, i64], [i64],
      propagateIgnoreSpec, true⟩
  , ⟨"kissat_search_propagate", [i64], [i64],
      searchPropagateSpec, true⟩
  , ⟨"kissat_flush_trail", [i64], [i64],
      flushTrailSpec, true⟩
  , ⟨"kissat_propagate_beyond_conflicts", [i64], [i64],
      propagateBeyondConflictsSpec, true⟩ ]

public theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

public theorem specs_noExit : specs.all SpecEntry.noExit = true := rfl

public theorem specs_xfree : ∀ e ∈ specs, Spec.XFree e.spec := by
  intro e he
  simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact propagateWatchOverflowSpec_xfree
  · exact flushDelayedSlowSpec_xfree
  · exact flushDelayedWatchesSpec_xfree
  · exact propagateIgnoreHotSpec_xfree
  · exact propagateIgnoreSpec_xfree
  · exact searchPropagateSpec_xfree
  · exact flushTrailSpec_xfree
  · exact propagateBeyondConflictsSpec_xfree

public theorem mem_kissat_propagate_watch_overflow :
    ⟨"kissat_propagate_watch_overflow", [i64, i32, i32, i32], [.bool],
      propagateWatchOverflowSpec, true⟩ ∈ specs := by
  simp [specs]

public theorem mem_kissat_flush_delayed_slow :
    ⟨"kissat_flush_delayed_slow", [i64, i64, i64], [.bool],
      flushDelayedSlowSpec, true⟩ ∈ specs := by
  simp [specs]

public theorem mem_kissat_flush_delayed_watches :
    ⟨"kissat_flush_delayed_watches", [i64, i64], [.bool],
      flushDelayedWatchesSpec, true⟩ ∈ specs := by
  simp [specs]

public theorem mem_kissat_propagate_ignore_hot :
    ⟨"kissat_propagate_ignore_hot", [i64, i64], [i64],
      propagateIgnoreHotSpec, true⟩ ∈ specs := by
  simp [specs]

public theorem mem_kissat_propagate_ignore :
    ⟨"kissat_propagate_ignore", [i64, i64], [i64],
      propagateIgnoreSpec, true⟩ ∈ specs := by
  simp [specs]

public theorem mem_kissat_search_propagate :
    ⟨"kissat_search_propagate", [i64], [i64],
      searchPropagateSpec, true⟩ ∈ specs := by
  simp [specs]

public theorem mem_kissat_flush_trail :
    ⟨"kissat_flush_trail", [i64], [i64],
      flushTrailSpec, true⟩ ∈ specs := by
  simp [specs]

public theorem mem_kissat_propagate_beyond_conflicts :
    ⟨"kissat_propagate_beyond_conflicts", [i64], [i64],
      propagateBeyondConflictsSpec, true⟩ ∈ specs := by
  simp [specs]

public theorem has_kissat_propagate_watch_overflow {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_propagate_watch_overflow" propagateWatchOverflowSpec :=
  Env.Sat.has h mem_kissat_propagate_watch_overflow propagateWatchOverflowSpec_xfree

public theorem has_kissat_flush_delayed_slow {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_flush_delayed_slow" flushDelayedSlowSpec :=
  Env.Sat.has h mem_kissat_flush_delayed_slow flushDelayedSlowSpec_xfree

public theorem has_kissat_flush_delayed_watches {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_flush_delayed_watches" flushDelayedWatchesSpec :=
  Env.Sat.has h mem_kissat_flush_delayed_watches flushDelayedWatchesSpec_xfree

public theorem has_kissat_propagate_ignore_hot {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_propagate_ignore_hot" propagateIgnoreHotSpec :=
  Env.Sat.has h mem_kissat_propagate_ignore_hot propagateIgnoreHotSpec_xfree

public theorem has_kissat_propagate_ignore {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_propagate_ignore" propagateIgnoreSpec :=
  Env.Sat.has h mem_kissat_propagate_ignore propagateIgnoreSpec_xfree

public theorem has_kissat_search_propagate {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_search_propagate" searchPropagateSpec :=
  Env.Sat.has h mem_kissat_search_propagate searchPropagateSpec_xfree

public theorem has_kissat_flush_trail {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_flush_trail" flushTrailSpec :=
  Env.Sat.has h mem_kissat_flush_trail flushTrailSpec_xfree

public theorem has_kissat_propagate_beyond_conflicts {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_propagate_beyond_conflicts" propagateBeyondConflictsSpec :=
  Env.Sat.has h mem_kissat_propagate_beyond_conflicts propagateBeyondConflictsSpec_xfree

end LeanQbe.T.Examples.Kissat.Spec.PropSearch
