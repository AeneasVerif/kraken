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
import LeanQbe.T.Examples.Kissat.Proofs.Backbone.kissat_schedule_backbone_candidates
import LeanQbe.T.Examples.Kissat.Proofs.Backbone.kissat_keep_backbone_candidates
import LeanQbe.T.Examples.Kissat.Proofs.Backbone.kissat_backbone_backtrack
import LeanQbe.T.Examples.Kissat.Proofs.Backbone.kissat_backbone_propagate
import LeanQbe.T.Examples.Kissat.Proofs.Backbone.kissat_backbone_analyze
import LeanQbe.T.Examples.Kissat.Proofs.Backbone.kissat_backbone_round
import LeanQbe.T.Examples.Kissat.Proofs.Backbone.kissat_binary_clauses_backbone
import LeanQbe.T.Examples.Kissat.Proofs.Backbone.kissat_count_watches

/-!
# Canonical FrameCalc Certificate Hub for `Backbone` (`Proofs.Backbone`)

Assembles `SegCert deps Src.Backbone.fns Spec.Backbone.specs` from all `8` per-function
FrameCalc WP proofs under `Proofs.Backbone.*` (`set_option framecalc.check true`,
`0` `Proof.*` imports, `0` `FullMem`, `0` `public section`).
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
