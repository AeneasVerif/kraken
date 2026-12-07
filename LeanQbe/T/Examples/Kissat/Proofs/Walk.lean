/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Arena
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack
public import LeanQbe.T.Examples.Kissat.Spec.Collect
public import LeanQbe.T.Examples.Kissat.Spec.Decide
public import LeanQbe.T.Examples.Kissat.Spec.Float64
public import LeanQbe.T.Examples.Kissat.Spec.Forward
public import LeanQbe.T.Examples.Kissat.Spec.PropSearch
public import LeanQbe.T.Examples.Kissat.Spec.Tiers
public import LeanQbe.T.Examples.Kissat.Spec.Watch
public import LeanQbe.T.Examples.Kissat.Spec.Walk
public import LeanQbe.T.Examples.Kissat.Src.Walk
public import LeanQbe.T.Examples.Kissat.Proofs.Walk.Deps
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Walk.kissat_walk_enter_dense
import LeanQbe.T.Examples.Kissat.Proofs.Walk.kissat_walk_fit_cbval
import LeanQbe.T.Examples.Kissat.Proofs.Walk.kissat_walk_effort
import LeanQbe.T.Examples.Kissat.Proofs.Walk.kissat_walk_init_values
import LeanQbe.T.Examples.Kissat.Proofs.Walk.kissat_walk_collect_clauses
import LeanQbe.T.Examples.Kissat.Proofs.Walk.kissat_walk_connect_occurrences
import LeanQbe.T.Examples.Kissat.Proofs.Walk.kissat_walk_break_value
import LeanQbe.T.Examples.Kissat.Proofs.Walk.kissat_walk_pick_literal
import LeanQbe.T.Examples.Kissat.Proofs.Walk.kissat_walk_flip_literal
import LeanQbe.T.Examples.Kissat.Proofs.Walk.kissat_walk_save_minimum
import LeanQbe.T.Examples.Kissat.Proofs.Walk.kissat_walk_run
import LeanQbe.T.Examples.Kissat.Proofs.Walk.kissat_warmup
import LeanQbe.T.Examples.Kissat.Proofs.Walk.kissat_walk
import LeanQbe.T.Examples.Kissat.Proofs.Walk.kissat_rephase

/-!
# Canonical Upward-Only Certificate Hub for `Walk` (`Proofs.Walk`)

Assembles `SegCert deps Src.Walk.fns Spec.Walk.specs` from all `14` per-function FrameCalc WP
proofs under `LeanQbe.T.Examples.Kissat.Proofs.Walk.*` (`0` `Proof.*` imports, `0` `FullMem`,
`0` `public section`, `set_option framecalc.check true`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Walk

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Backtrack
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Spec.Decide
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Spec.PropSearch
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Walk
open LeanQbe.T.Examples.Kissat.Src.Walk

/-! ## 1. External Dependencies, Table Metadata & `Spec.XFree` Coverage -/

/-- Canonical upstream specification table covering all external callees of `Src.Walk.fns`. -/
@[expose] public def deps : List SpecEntry :=
  Spec.Arena.specs ++ Spec.Backtrack.specs ++ Spec.Collect.specs ++
    Spec.Decide.specs ++ Spec.Float64.specs ++ Spec.Forward.specs ++
    Spec.PropSearch.specs ++ Spec.Tiers.specs ++ Spec.Watch.specs ++
    [⟨"kissat_propagate_beyond_conflicts", [i64], [i64], walkPropBeyondSpec, true⟩]

public theorem specs_length : Spec.Walk.specs.length = 14 := rfl

public theorem specs_sigs :
    Spec.Walk.specs.map SpecEntry.sig = Src.Walk.fns.map Fn.sig := rfl

public theorem specs_nodup : (Spec.Walk.specs.map SpecEntry.name).Nodup := by decide

public theorem specs_noExit : Spec.Walk.specs.all SpecEntry.noExit = true := rfl

public theorem specs_xfree : ∀ e ∈ Spec.Walk.specs, Spec.XFree e.spec := by
  intro e he
  simp only [Spec.Walk.specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  · exact walkEnterDenseSpec_xfree
  · exact walkFitCbvalSpec_xfree
  · exact walkEffortSpec_xfree
  · exact walkInitValuesSpec_xfree
  · exact walkCollectClausesSpec_xfree
  · exact walkConnectOccsSpec_xfree
  · exact walkBreakValueSpec_xfree
  · exact walkPickLiteralSpec_xfree
  · exact walkFlipLiteralSpec_xfree
  · exact walkSaveMinSpec_xfree
  · exact walkRunSpec_xfree
  · exact warmupSpec_xfree
  · exact walkSpec_xfree
  · exact rephaseSpec_xfree

/-! ## 2. Canonical Table `Γ.Has` Projections -/

public theorem has_walk_enter_dense {Γ : Env} (h : Γ.Sat Spec.Walk.specs) :
    Γ.Has "kissat_walk_enter_dense" walkEnterDenseSpec :=
  Env.Sat.has h
    (e := ⟨"kissat_walk_enter_dense", [i64], [], walkEnterDenseSpec, true⟩)
    (by simp [Spec.Walk.specs]) walkEnterDenseSpec_xfree

public theorem has_walk_fit_cbval {Γ : Env} (h : Γ.Sat Spec.Walk.specs) :
    Γ.Has "kissat_walk_fit_cbval" walkFitCbvalSpec :=
  Env.Sat.has h
    (e := ⟨"kissat_walk_fit_cbval", [i64, i64, i64], [i64], walkFitCbvalSpec, true⟩)
    (by simp [Spec.Walk.specs]) walkFitCbvalSpec_xfree

public theorem has_walk_effort {Γ : Env} (h : Γ.Sat Spec.Walk.specs) :
    Γ.Has "kissat_walk_effort" walkEffortSpec :=
  Env.Sat.has h
    (e := ⟨"kissat_walk_effort", [i64, i64], [i64], walkEffortSpec, true⟩)
    (by simp [Spec.Walk.specs]) walkEffortSpec_xfree

public theorem has_walk_init_values {Γ : Env} (h : Γ.Sat Spec.Walk.specs) :
    Γ.Has "kissat_walk_init_values" walkInitValuesSpec :=
  Env.Sat.has h
    (e := ⟨"kissat_walk_init_values", [i64], [], walkInitValuesSpec, true⟩)
    (by simp [Spec.Walk.specs]) walkInitValuesSpec_xfree

public theorem has_walk_collect_clauses {Γ : Env} (h : Γ.Sat Spec.Walk.specs) :
    Γ.Has "kissat_walk_collect_clauses" walkCollectClausesSpec :=
  Env.Sat.has h
    (e := ⟨"kissat_walk_collect_clauses", [i64], [i64], walkCollectClausesSpec, true⟩)
    (by simp [Spec.Walk.specs]) walkCollectClausesSpec_xfree

public theorem has_walk_connect_occurrences {Γ : Env} (h : Γ.Sat Spec.Walk.specs) :
    Γ.Has "kissat_walk_connect_occurrences" walkConnectOccsSpec :=
  Env.Sat.has h
    (e := ⟨"kissat_walk_connect_occurrences", [i64, i64], [i64], walkConnectOccsSpec, true⟩)
    (by simp [Spec.Walk.specs]) walkConnectOccsSpec_xfree

public theorem has_walk_break_value {Γ : Env} (h : Γ.Sat Spec.Walk.specs) :
    Γ.Has "kissat_walk_break_value" walkBreakValueSpec :=
  Env.Sat.has h
    (e := ⟨"kissat_walk_break_value", [i64, i32, i64], [i32], walkBreakValueSpec, true⟩)
    (by simp [Spec.Walk.specs]) walkBreakValueSpec_xfree

public theorem has_walk_pick_literal {Γ : Env} (h : Γ.Sat Spec.Walk.specs) :
    Γ.Has "kissat_walk_pick_literal" walkPickLiteralSpec :=
  Env.Sat.has h
    (e := ⟨"kissat_walk_pick_literal", [i64, i32, i64], [i64], walkPickLiteralSpec, true⟩)
    (by simp [Spec.Walk.specs]) walkPickLiteralSpec_xfree

public theorem has_walk_flip_literal {Γ : Env} (h : Γ.Sat Spec.Walk.specs) :
    Γ.Has "kissat_walk_flip_literal" walkFlipLiteralSpec :=
  Env.Sat.has h
    (e := ⟨"kissat_walk_flip_literal", [i64, i32, i64, i64], [i64], walkFlipLiteralSpec, true⟩)
    (by simp [Spec.Walk.specs]) walkFlipLiteralSpec_xfree

public theorem has_walk_save_minimum {Γ : Env} (h : Γ.Sat Spec.Walk.specs) :
    Γ.Has "kissat_walk_save_minimum" walkSaveMinSpec :=
  Env.Sat.has h
    (e := ⟨"kissat_walk_save_minimum", [i64, i64, .bool], [], walkSaveMinSpec, true⟩)
    (by simp [Spec.Walk.specs]) walkSaveMinSpec_xfree

public theorem has_walk_run {Γ : Env} (h : Γ.Sat Spec.Walk.specs) :
    Γ.Has "kissat_walk_run" walkRunSpec :=
  Env.Sat.has h
    (e := ⟨"kissat_walk_run", [i64], [], walkRunSpec, true⟩)
    (by simp [Spec.Walk.specs]) walkRunSpec_xfree

public theorem has_warmup {Γ : Env} (h : Γ.Sat Spec.Walk.specs) :
    Γ.Has "kissat_warmup" warmupSpec :=
  Env.Sat.has h
    (e := ⟨"kissat_warmup", [i64], [], warmupSpec, true⟩)
    (by simp [Spec.Walk.specs]) warmupSpec_xfree

public theorem has_walk {Γ : Env} (h : Γ.Sat Spec.Walk.specs) :
    Γ.Has "kissat_walk" walkSpec :=
  Env.Sat.has h
    (e := ⟨"kissat_walk", [i64], [], walkSpec, true⟩)
    (by simp [Spec.Walk.specs]) walkSpec_xfree

public theorem has_rephase {Γ : Env} (h : Γ.Sat Spec.Walk.specs) :
    Γ.Has "kissat_rephase" rephaseSpec :=
  Env.Sat.has h
    (e := ⟨"kissat_rephase", [i64], [], rephaseSpec, true⟩)
    (by simp [Spec.Walk.specs]) rephaseSpec_xfree

/-! ## 3. Canonical `14`-Function `SegCert` Assembly -/

/-- Upward-only `SegCert` covering all `14` functions in `Src.Walk.fns`. -/
public theorem cert : SegCert deps Src.Walk.fns Spec.Walk.specs := by
  intro Γ hDeps hOwn
  have hAr : Γ.Sat Spec.Arena.specs := fun e he => hDeps e (by simp [deps, he])
  have hBk : Γ.Sat Spec.Backtrack.specs := fun e he => hDeps e (by simp [deps, he])
  have hColMod : Γ.Sat Spec.Collect.specs := fun e he => hDeps e (by simp [deps, he])
  have hDec : Γ.Sat Spec.Decide.specs := fun e he => hDeps e (by simp [deps, he])
  have hFl : Γ.Sat Spec.Float64.specs := fun e he => hDeps e (by simp [deps, he])
  have hFwd : Γ.Sat Spec.Forward.specs := fun e he => hDeps e (by simp [deps, he])
  have hPS : Γ.Sat Spec.PropSearch.specs := fun e he => hDeps e (by simp [deps, he])
  have hTi : Γ.Sat Spec.Tiers.specs := fun e he => hDeps e (by simp [deps, he])
  have hWa : Γ.Sat Spec.Watch.specs := fun e he => hDeps e (by simp [deps, he])
  have hProp : Γ.Has "kissat_propagate_beyond_conflicts" walkPropBeyondSpec :=
    Env.Sat.has hDeps
      (e := ⟨"kissat_propagate_beyond_conflicts", [i64], [i64], walkPropBeyondSpec, true⟩)
      (by simp [deps]) walkPropBeyondSpec_xfree
  have hNext := Spec.Arena.has_kissat_arena_next hAr
  have hAssignRaw : Γ.Has "kissat_assign" Spec.Backtrack.assignSpec :=
    Env.Sat.has hBk
      (e := ⟨"kissat_assign", [i64, i32, i32], [], Spec.Backtrack.assignSpec, true⟩)
      (by simp [Spec.Backtrack.specs]) assignSpec_xfree
  have hBtRaw : Γ.Has "kissat_backtrack" Spec.Backtrack.backtrackSpec :=
    Env.Sat.has hBk
      (e := ⟨"kissat_backtrack", [i64, i64], [], Spec.Backtrack.backtrackSpec, true⟩)
      (by simp [Spec.Backtrack.specs]) backtrackSpec_xfree
  have hAssignWarm := assignArrSetSpec_of_spec walkWarmupArrs_nodup walkAssignArrs_sub_warmup
    hAssignRaw
  have hBtWarm := backtrackArrSetSpec_of_spec walkWarmupArrs_nodup walkBacktrackArrs_sub_warmup
    hBtRaw
  have hBtReph := backtrackArrSetSpec_of_spec walkArrs_nodup walkBacktrackArrs_sub_walk hBtRaw
  have hFlushBin : Γ.Has "kissat_flush_binary_watches" Spec.Collect.flushBinaryWatchesSpec :=
    Env.Sat.has hColMod
      (e := ⟨"kissat_flush_binary_watches", [i64], [],
        Spec.Collect.flushBinaryWatchesSpec, true⟩)
      (by simp [Spec.Collect.specs]) flushBinaryWatchesSpec_xfree
  have hWlRaw : Γ.Has "kissat_watch_large_clauses" watchLargeClausesSpec :=
    Env.Sat.has hColMod
      (e := ⟨"kissat_watch_large_clauses", [i64], [], watchLargeClausesSpec, true⟩)
      (by simp [Spec.Collect.specs]) watchLargeClausesSpec_xfree
  have hWl := watchLargeWalkRunSpec_of_spec hWlRaw
  have hNdv : Γ.Has "kissat_next_decision_variable" nextDecVarSpec :=
    Env.Sat.has hDec
      (e := ⟨"kissat_next_decision_variable", [i64], [i64], nextDecVarSpec, true⟩)
      (by simp [Spec.Decide.specs]) nextDecVarSpec_xfree
  have hAdd : Γ.Has "f64u_add" f64uAddSpec :=
    Env.Sat.has hFl (e := ⟨"f64u_add", [i64, i64], [i64], f64uAddSpec, true⟩)
      (by simp [Spec.Float64.specs]) f64uAddSpec_xfree
  have hSub : Γ.Has "f64u_sub" f64uSubSpec :=
    Env.Sat.has hFl (e := ⟨"f64u_sub", [i64, i64], [i64], f64uSubSpec, true⟩)
      (by simp [Spec.Float64.specs]) f64uSubSpec_xfree
  have hMul : Γ.Has "f64u_mul" f64uMulSpec :=
    Env.Sat.has hFl (e := ⟨"f64u_mul", [i64, i64], [i64], f64uMulSpec, true⟩)
      (by simp [Spec.Float64.specs]) f64uMulSpec_xfree
  have hDiv : Γ.Has "f64u_div" f64uDivSpec :=
    Env.Sat.has hFl (e := ⟨"f64u_div", [i64, i64], [i64], f64uDivSpec, true⟩)
      (by simp [Spec.Float64.specs]) f64uDivSpec_xfree
  have hFrom : Γ.Has "f64u_from_u64" f64uFromU64Spec :=
    Env.Sat.has hFl (e := ⟨"f64u_from_u64", [i64], [i64], f64uFromU64Spec, true⟩)
      (by simp [Spec.Float64.specs]) f64uFromU64Spec_xfree
  have hTo : Γ.Has "f64u_to_u64" f64uToU64Spec :=
    Env.Sat.has hFl (e := ⟨"f64u_to_u64", [i64], [i64], f64uToU64Spec, true⟩)
      (by simp [Spec.Float64.specs]) f64uToU64Spec_xfree
  have hNlog : Γ.Has "kissat_nlogpown" kissatNlogpownSpec :=
    Env.Sat.has hFl (e := ⟨"kissat_nlogpown", [i64, i64], [i64], kissatNlogpownSpec, true⟩)
      (by simp [Spec.Float64.specs]) kissatNlogpownSpec_xfree
  have hFwdFlush : Γ.Has "kissat_forward_flush_large" forwardFlushLargeSpec :=
    Env.Sat.has hFwd
      (e := ⟨"kissat_forward_flush_large", [i64], [], forwardFlushLargeSpec, true⟩)
      (by simp [Spec.Forward.specs]) forwardFlushLargeSpec_xfree
  have hSpRaw := Spec.PropSearch.has_kissat_search_propagate hPS
  have hFlush : Γ.Has "kissat_flush_trail" Spec.PropSearch.flushTrailSpec :=
    Env.Sat.has hPS Spec.PropSearch.mem_kissat_flush_trail Spec.PropSearch.flushTrailSpec_xfree
  have hSp := searchPropagateWalkRunSpec_of_spec hSpRaw
  have hWm := Spec.Tiers.has_kissat_get_watermark hTi
  have hPush : Γ.Has "kissat_push_watch" Spec.Watch.pushWatchSpec :=
    Env.Sat.has hWa
      (e := ⟨"kissat_push_watch", [i64, i32, i32, i32, i32], [.bool],
        Spec.Watch.pushWatchSpec, true⟩)
      (by simp [Spec.Watch.specs]) pushWatchSpec_xfree
  have hEd := has_walk_enter_dense hOwn
  have hEffort := has_walk_effort hOwn
  have hInit := has_walk_init_values hOwn
  have hCol := has_walk_collect_clauses hOwn
  have hCb := has_walk_fit_cbval hOwn
  have hConn := has_walk_connect_occurrences hOwn
  have hBrk := has_walk_break_value hOwn
  have hPick := has_walk_pick_literal hOwn
  have hFlip := has_walk_flip_literal hOwn
  have hSave := has_walk_save_minimum hOwn
  have hRun := has_walk_run hOwn
  have hWarm := has_warmup hOwn
  have hWalk := has_walk hOwn
  simp only [Src.Walk.fns, Spec.Walk.specs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_walk_enter_dense_wp Γ hFwdFlush hFlushBin hPush⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_walk_fit_cbval_wp Γ hAdd hSub hMul hDiv hFrom⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_walk_effort_wp Γ hWm⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_walk_init_values_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_walk_collect_clauses_wp Γ hNext⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_walk_connect_occurrences_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_walk_break_value_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_walk_pick_literal_wp Γ hAdd hMul hFrom hBrk⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_walk_flip_literal_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_walk_save_minimum_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_walk_run_wp Γ hEd hWl hSp hInit hCol hCb hConn hEffort hPick hFlip hSave⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_warmup_wp hNdv hAssignWarm hProp hBtWarm⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_walk_wp hWarm hRun⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_rephase_wp hBtReph hFlush hWalk hNlog hMul hTo⟩

end LeanQbe.T.Examples.Kissat.Proofs.Walk