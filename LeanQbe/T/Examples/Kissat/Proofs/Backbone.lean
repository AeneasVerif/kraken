/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Backbone
public import LeanQbe.T.Examples.Kissat.Spec.Float64
public import LeanQbe.T.Examples.Kissat.Spec.Backbone
public import LeanQbe.T.Examples.Kissat.Proofs.Backbone.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Backbone.kissat_schedule_backbone_candidates
public import LeanQbe.T.Examples.Kissat.Proofs.Backbone.kissat_keep_backbone_candidates
public import LeanQbe.T.Examples.Kissat.Proofs.Backbone.kissat_backbone_backtrack
public import LeanQbe.T.Examples.Kissat.Proofs.Backbone.kissat_backbone_propagate
public import LeanQbe.T.Examples.Kissat.Proofs.Backbone.kissat_backbone_analyze
public import LeanQbe.T.Examples.Kissat.Proofs.Backbone.kissat_backbone_round
public import LeanQbe.T.Examples.Kissat.Proofs.Backbone.kissat_binary_clauses_backbone
public import LeanQbe.T.Examples.Kissat.Proofs.Backbone.kissat_count_watches
public import LeanQbe.T.Logic.CanonicalEnv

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

public theorem scheduleBackboneCandidatesSpec_xfree :
    scheduleBackboneCandidatesSpec.XFree := by xfree

public theorem keepBackboneCandidatesSpec_xfree :
    keepBackboneCandidatesSpec.XFree := by xfree

public theorem backboneBacktrackSpec_xfree :
    backboneBacktrackSpec.XFree := by xfree

public theorem backbonePropagateSpec_xfree :
    backbonePropagateSpec.XFree := by xfree

public theorem backboneAnalyzeSpec_xfree :
    backboneAnalyzeSpec.XFree := by xfree

public theorem backboneRoundSpec_xfree :
    backboneRoundSpec.XFree := by xfree

public theorem binaryClausesBackboneSpec_xfree :
    binaryClausesBackboneSpec.XFree := by xfree

public theorem specs_xfree : ∀ e ∈ Spec.Backbone.specs, e.spec.XFree := by
  intro e he
  simp only [Spec.Backbone.specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact scheduleBackboneCandidatesSpec_xfree
  · exact keepBackboneCandidatesSpec_xfree
  · exact backboneBacktrackSpec_xfree
  · exact backbonePropagateSpec_xfree
  · exact backboneAnalyzeSpec_xfree
  · exact backboneRoundSpec_xfree
  · exact binaryClausesBackboneSpec_xfree
  · exact countWatchesSpec_xfree

public theorem has_kissat_schedule_backbone_candidates {Γ : Env} (h : Γ.Sat Spec.Backbone.specs) :
    Γ.Has "kissat_schedule_backbone_candidates" scheduleBackboneCandidatesSpec :=
  Env.Sat.has h (.head _) scheduleBackboneCandidatesSpec_xfree

public theorem has_kissat_keep_backbone_candidates {Γ : Env} (h : Γ.Sat Spec.Backbone.specs) :
    Γ.Has "kissat_keep_backbone_candidates" keepBackboneCandidatesSpec :=
  Env.Sat.has h (.tail _ (.head _)) keepBackboneCandidatesSpec_xfree

public theorem has_kissat_backbone_backtrack {Γ : Env} (h : Γ.Sat Spec.Backbone.specs) :
    Γ.Has "kissat_backbone_backtrack" backboneBacktrackSpec :=
  Env.Sat.has h (.tail _ (.tail _ (.head _))) backboneBacktrackSpec_xfree

public theorem has_kissat_backbone_propagate {Γ : Env} (h : Γ.Sat Spec.Backbone.specs) :
    Γ.Has "kissat_backbone_propagate" backbonePropagateSpec :=
  Env.Sat.has h (.tail _ (.tail _ (.tail _ (.head _)))) backbonePropagateSpec_xfree

public theorem has_kissat_backbone_analyze {Γ : Env} (h : Γ.Sat Spec.Backbone.specs) :
    Γ.Has "kissat_backbone_analyze" backboneAnalyzeSpec :=
  Env.Sat.has h (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) backboneAnalyzeSpec_xfree

public theorem has_kissat_backbone_round {Γ : Env} (h : Γ.Sat Spec.Backbone.specs) :
    Γ.Has "kissat_backbone_round" backboneRoundSpec :=
  Env.Sat.has h (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    backboneRoundSpec_xfree

/-- Canonical `FrameCalc` segment certificate for `Kissat.Src.Backbone.fns`. -/
public theorem cert : SegCert deps Src.Backbone.fns Spec.Backbone.specs := by
  intro Γ hDeps hRows
  have hF64 := hDeps.left
  have hBb := hDeps.right
  have hWm4Get := Spec.Float64.has_kissat_get_watermark4 hF64
  have hWm4Set := Spec.Float64.has_kissat_set_watermark4 hF64
  have hAddTicks : Γ.Has "kissat_add_ticks" bbAddTicksSpec :=
    Env.Sat.has hBb (.tail _ (.tail _ (.head _))) bbAddTicksSpec_xfree
  have hBacktrack : Γ.Has "kissat_backtrack" bbBacktrackSpec :=
    Env.Sat.has hBb (.head _) bbBacktrackSpec_xfree
  have hSearchProp : Γ.Has "kissat_search_propagate" bbSearchPropSpec :=
    Env.Sat.has hBb (.tail _ (.tail _ (.tail _ (.head _)))) bbSearchPropSpec_xfree
  have hFlushTrail : Γ.Has "kissat_flush_trail" bbFlushTrailSpec :=
    Env.Sat.has hBb (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) bbFlushTrailSpec_xfree
  have hAssign : Γ.Has "kissat_assign_unit" bbAssignUnitSpec :=
    Env.Sat.has hBb (.tail _ (.head _)) bbAssignUnitSpec_xfree
  have hSched := has_kissat_schedule_backbone_candidates hRows
  have hKeep := has_kissat_keep_backbone_candidates hRows
  have hUnwind := has_kissat_backbone_backtrack hRows
  have hProp := has_kissat_backbone_propagate hRows
  have hAnalyze := has_kissat_backbone_analyze hRows
  have hRound := has_kissat_backbone_round hRows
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

end LeanQbe.T.Examples.Kissat.Proofs.Backbone
