/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.PropSearch
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_push_watch
public import LeanQbe.T.Examples.Kissat.Spec.Float64.kissat_get_watermark4
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_ext_get64
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_ext_set64
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_add_ticks
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_deactivate_variable
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_backtrack
public import LeanQbe.T.Logic.CanonicalEnv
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
    (Spec.PropSearch.specs.map SpecEntry.name).Nodup :=
  Spec.PropSearch.specs_nodup

public theorem specs_noExit :
    Spec.PropSearch.specs.all SpecEntry.noExit = true :=
  Spec.PropSearch.specs_noExit

public theorem deps_nodup :
    (deps.map SpecEntry.name).Nodup := by
  decide

/-- Top-level segmented soundness certificate for `Src.PropSearch` (`8` functions, `4` deps). -/
public theorem cert : SegCert deps Src.PropSearch.fns Spec.PropSearch.specs := by
  intro Γ hDeps hOwn
  have hPush : Γ.Has "kissat_push_watch" pushWatchSpec :=
    Env.Sat.has hDeps
      (e := ⟨"kissat_push_watch", [i64, i32, i32, i32, i32], [.bool], pushWatchSpec, true⟩)
      (List.mem_of_getElem? (i := 0) rfl) (by unfold pushWatchSpec; xfree)
  have hWm : Γ.Has "kissat_get_watermark4" getWatermark4Spec :=
    Env.Sat.has hDeps
      (e := ⟨"kissat_get_watermark4", [i64], [i64], getWatermark4Spec, true⟩)
      (List.mem_of_getElem? (i := 1) rfl) (by unfold getWatermark4Spec; xfree)
  have hExtGet : Γ.Has "kissat_ext_get64" extGet64Spec :=
    Env.Sat.has hDeps
      (e := ⟨"kissat_ext_get64", [i64, i64], [i64], extGet64Spec, true⟩)
      (List.mem_of_getElem? (i := 2) rfl) (by unfold extGet64Spec; xfree)
  have hExtSet : Γ.Has "kissat_ext_set64" extSet64Spec :=
    Env.Sat.has hDeps
      (e := ⟨"kissat_ext_set64", [i64, i64, i64], [], extSet64Spec, true⟩)
      (List.mem_of_getElem? (i := 3) rfl) (by unfold extSet64Spec; xfree)
  have hAddTicks : Γ.Has "kissat_add_ticks" addTicksSpec :=
    Env.Sat.has hDeps
      (e := ⟨"kissat_add_ticks", [i64, i64], [], addTicksSpec, true⟩)
      (List.mem_of_getElem? (i := 4) rfl) (by unfold addTicksSpec; xfree)
  have hDeact : Γ.Has "kissat_deactivate_variable" kissatDeactivateVariableSpec :=
    Env.Sat.has hDeps
      (e := ⟨"kissat_deactivate_variable", [i64, i32, i32], [],
        kissatDeactivateVariableSpec, true⟩)
      (List.mem_of_getElem? (i := 5) rfl) (by unfold kissatDeactivateVariableSpec; xfree)
  have hBt : Γ.Has "kissat_backtrack" backtrackSpec :=
    Env.Sat.has hDeps
      (e := ⟨"kissat_backtrack", [i64, i64], [], backtrackSpec, true⟩)
      (List.mem_of_getElem? (i := 6) rfl) (by unfold backtrackSpec; xfree)
  have hPushOvf := has_kissat_propagate_watch_overflow hOwn
  have hFlushSlow := has_kissat_flush_delayed_slow hOwn
  have hFlushWatches := has_kissat_flush_delayed_watches hOwn
  have hIgnoreHot := has_kissat_propagate_ignore_hot hOwn
  have hProp := has_kissat_search_propagate hOwn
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

end LeanQbe.T.Examples.Kissat.Proofs.PropSearch
