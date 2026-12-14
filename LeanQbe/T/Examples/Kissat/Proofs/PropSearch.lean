/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.PropSearch
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_push_watch
public import LeanQbe.T.Examples.Kissat.Spec.Float64
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_ext_get64
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_ext_set64
public import LeanQbe.T.Examples.Kissat.Spec.Tiers
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.SubsystemCert
import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.kissat_propagate_watch_overflow
import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.kissat_flush_delayed_slow
import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.kissat_flush_delayed_watches
import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.kissat_propagate_ignore_hot
import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.kissat_propagate_ignore
import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.kissat_search_propagate
import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.kissat_flush_trail
import LeanQbe.T.Examples.Kissat.Proofs.PropSearch.kissat_propagate_beyond_conflicts

/-!
# Canonical Upward-Only Certificate Hub for `PropSearch` (`Proofs.PropSearch`)

Assembles `SegCert deps Src.PropSearch.fns Spec.PropSearch.specs` from all `8` per-function
FrameCalc WP proofs under `LeanQbe.T.Examples.Kissat.Proofs.PropSearch.*`
(`set_option framecalc.check true`, `0` `Proof.*` imports, `0` `FullMem`, `0` `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.PropSearch

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Src.PropSearch
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.PropSearch

/-- Small-footprint upstream specification table covering all `7` external callees of
`Src.PropSearch.fns` (`kissat_push_watch`, `kissat_get_watermark4`, `kissat_ext_get64`,
`kissat_ext_set64`, `kissat_add_ticks`, `kissat_deactivate_variable`, `kissat_backtrack`). -/
@[expose] public def deps : List SpecEntry :=
  [ ⟨"kissat_push_watch", [i64, i32, i32, i32, i32], [.bool], pushWatchSpec, true⟩
  , ⟨"kissat_get_watermark4", [i64], [i64], getWatermark4Spec, true⟩
  , ⟨"kissat_ext_get64", [i64, i64], [i64], extGet64Spec, true⟩
  , ⟨"kissat_ext_set64", [i64, i64, i64], [], extSet64Spec, true⟩
  , ⟨"kissat_add_ticks", [i64, i64], [], addTicksSpec, true⟩
  , ⟨"kissat_deactivate_variable", [i64, i32, i32], [], kissatDeactivateVariableSpec, true⟩
  , ⟨"kissat_backtrack", [i64, i64], [], backtrackSpec, true⟩ ]

public theorem specs_length : Spec.PropSearch.specs.length = 8 := rfl

public theorem specs_sigs :
    Spec.PropSearch.specs.map SpecEntry.sig = Src.PropSearch.fns.map Fn.sig := by
  decide

public theorem specs_nodup :
    (Spec.PropSearch.specs.map SpecEntry.name).Nodup := by
  decide

public theorem specs_noExit :
    Spec.PropSearch.specs.all SpecEntry.noExit = true := rfl

public theorem deps_nodup :
    (deps.map SpecEntry.name).Nodup := by
  decide

/-- Top-level segmented soundness certificate for `Src.PropSearch` (`8` functions, `7` deps). -/
public theorem cert : SegCert deps Src.PropSearch.fns Spec.PropSearch.specs := by
  intro Γ hDeps hOwn
  have hPush : Γ.Has "kissat_push_watch" pushWatchSpec :=
    SpecTable.has_at hDeps 0 rfl (by unfold pushWatchSpec; xfree)
  have hWm : Γ.Has "kissat_get_watermark4" getWatermark4Spec :=
    SpecTable.has_at hDeps 1 rfl (by unfold getWatermark4Spec; xfree)
  have hExtGet : Γ.Has "kissat_ext_get64" extGet64Spec :=
    SpecTable.has_at hDeps 2 rfl (by unfold extGet64Spec; xfree)
  have hExtSet : Γ.Has "kissat_ext_set64" extSet64Spec :=
    SpecTable.has_at hDeps 3 rfl (by unfold extSet64Spec; xfree)
  have hAddTicks : Γ.Has "kissat_add_ticks" addTicksSpec :=
    SpecTable.has_at hDeps 4 rfl (by unfold addTicksSpec; xfree)
  have hDeact : Γ.Has "kissat_deactivate_variable" kissatDeactivateVariableSpec :=
    SpecTable.has_at hDeps 5 rfl (by unfold kissatDeactivateVariableSpec; xfree)
  have hBt : Γ.Has "kissat_backtrack" backtrackSpec :=
    SpecTable.has_at hDeps 6 rfl (by unfold backtrackSpec; xfree)
  have hPushOvf : Γ.Has "kissat_propagate_watch_overflow" propagateWatchOverflowSpec :=
    SpecTable.has_at hOwn 0 rfl (by xfree)
  have hFlushSlow : Γ.Has "kissat_flush_delayed_slow" flushDelayedSlowSpec :=
    SpecTable.has_at hOwn 1 rfl (by xfree)
  have hFlushWatches : Γ.Has "kissat_flush_delayed_watches" flushDelayedWatchesSpec :=
    SpecTable.has_at hOwn 2 rfl (by xfree)
  have hIgnoreHot : Γ.Has "kissat_propagate_ignore_hot" propagateIgnoreHotSpec :=
    SpecTable.has_at hOwn 3 rfl (by xfree)
  have hProp : Γ.Has "kissat_search_propagate" searchPropagateSpec :=
    SpecTable.has_at hOwn 5 rfl (by xfree)
  simp only [Src.PropSearch.fns, Spec.PropSearch.specs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_propagate_watch_overflow_wp Γ hPush⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_flush_delayed_slow_wp Γ hPush⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_flush_delayed_watches_wp Γ hPush hFlushSlow⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_propagate_ignore_hot_wp Γ hWm hAddTicks hFlushSlow hFlushWatches hPushOvf hDeact⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_propagate_ignore_wp Γ hIgnoreHot⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_search_propagate_wp Γ hIgnoreHot hWm hFlushSlow hFlushWatches hPushOvf hDeact
        hExtGet hExtSet⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_flush_trail_wp Γ hBt hProp⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_propagate_beyond_conflicts_wp Γ hWm hAddTicks hFlushSlow hFlushWatches hPushOvf
        hDeact⟩

@[expose] public def subsysCert : SubsystemCert :=
  ⟨Src.PropSearch.fns, Spec.PropSearch.specs, deps, specs_sigs, specs_noExit, cert⟩

end LeanQbe.T.Examples.Kissat.Proofs.PropSearch
