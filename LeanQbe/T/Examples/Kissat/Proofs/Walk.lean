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
import LeanQbe.T.Examples.Kissat.Proofs.Lib.SubsystemCert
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
open LeanQbe.T.Examples.Kissat.Proofs.Lib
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
  SpecTable.has_at h 0 rfl walkEnterDenseSpec_xfree

public theorem has_walk_fit_cbval {Γ : Env} (h : Γ.Sat Spec.Walk.specs) :
    Γ.Has "kissat_walk_fit_cbval" walkFitCbvalSpec :=
  SpecTable.has_at h 1 rfl walkFitCbvalSpec_xfree

public theorem has_walk_effort {Γ : Env} (h : Γ.Sat Spec.Walk.specs) :
    Γ.Has "kissat_walk_effort" walkEffortSpec :=
  SpecTable.has_at h 2 rfl walkEffortSpec_xfree

public theorem has_walk_init_values {Γ : Env} (h : Γ.Sat Spec.Walk.specs) :
    Γ.Has "kissat_walk_init_values" walkInitValuesSpec :=
  SpecTable.has_at h 3 rfl walkInitValuesSpec_xfree

public theorem has_walk_collect_clauses {Γ : Env} (h : Γ.Sat Spec.Walk.specs) :
    Γ.Has "kissat_walk_collect_clauses" walkCollectClausesSpec :=
  SpecTable.has_at h 4 rfl walkCollectClausesSpec_xfree

public theorem has_walk_connect_occurrences {Γ : Env} (h : Γ.Sat Spec.Walk.specs) :
    Γ.Has "kissat_walk_connect_occurrences" walkConnectOccsSpec :=
  SpecTable.has_at h 5 rfl walkConnectOccsSpec_xfree

public theorem has_walk_break_value {Γ : Env} (h : Γ.Sat Spec.Walk.specs) :
    Γ.Has "kissat_walk_break_value" walkBreakValueSpec :=
  SpecTable.has_at h 6 rfl walkBreakValueSpec_xfree

public theorem has_walk_pick_literal {Γ : Env} (h : Γ.Sat Spec.Walk.specs) :
    Γ.Has "kissat_walk_pick_literal" walkPickLiteralSpec :=
  SpecTable.has_at h 7 rfl walkPickLiteralSpec_xfree

public theorem has_walk_flip_literal {Γ : Env} (h : Γ.Sat Spec.Walk.specs) :
    Γ.Has "kissat_walk_flip_literal" walkFlipLiteralSpec :=
  SpecTable.has_at h 8 rfl walkFlipLiteralSpec_xfree

public theorem has_walk_save_minimum {Γ : Env} (h : Γ.Sat Spec.Walk.specs) :
    Γ.Has "kissat_walk_save_minimum" walkSaveMinSpec :=
  SpecTable.has_at h 9 rfl walkSaveMinSpec_xfree

public theorem has_walk_run {Γ : Env} (h : Γ.Sat Spec.Walk.specs) :
    Γ.Has "kissat_walk_run" walkRunSpec :=
  SpecTable.has_at h 10 rfl walkRunSpec_xfree

public theorem has_warmup {Γ : Env} (h : Γ.Sat Spec.Walk.specs) :
    Γ.Has "kissat_warmup" warmupSpec :=
  SpecTable.has_at h 11 rfl warmupSpec_xfree

public theorem has_walk {Γ : Env} (h : Γ.Sat Spec.Walk.specs) :
    Γ.Has "kissat_walk" walkSpec :=
  SpecTable.has_at h 12 rfl walkSpec_xfree

public theorem has_rephase {Γ : Env} (h : Γ.Sat Spec.Walk.specs) :
    Γ.Has "kissat_rephase" rephaseSpec :=
  SpecTable.has_at h 13 rfl rephaseSpec_xfree

/-! ## 3. Canonical `14`-Function `SegCert` Assembly -/

/-- Upward-only `SegCert` covering all `14` functions in `Src.Walk.fns`. -/
public theorem cert : SegCert deps Src.Walk.fns Spec.Walk.specs := by
  intro Γ hDeps hOwn
  have hAr : Γ.Sat Spec.Arena.specs := hDeps.left.left.left.left.left.left.left.left.left
  have hBk : Γ.Sat Spec.Backtrack.specs := hDeps.left.left.left.left.left.left.left.left.right
  have hColMod : Γ.Sat Spec.Collect.specs := hDeps.left.left.left.left.left.left.left.right
  have hDec : Γ.Sat Spec.Decide.specs := hDeps.left.left.left.left.left.left.right
  have hFl : Γ.Sat Spec.Float64.specs := hDeps.left.left.left.left.left.right
  have hFwd : Γ.Sat Spec.Forward.specs := hDeps.left.left.left.left.right
  have hPS : Γ.Sat Spec.PropSearch.specs := hDeps.left.left.left.right
  have hTi : Γ.Sat Spec.Tiers.specs := hDeps.left.left.right
  have hWa : Γ.Sat Spec.Watch.specs := hDeps.left.right
  have hProp : Γ.Has "kissat_propagate_beyond_conflicts" walkPropBeyondSpec :=
    SpecTable.has_at hDeps.right 0 rfl walkPropBeyondSpec_xfree
  have hNext := Spec.Arena.has_kissat_arena_next hAr
  have hAssignRaw : Γ.Has "kissat_assign" Spec.Backtrack.assignSpec :=
    SpecTable.has_at hBk 2 rfl assignSpec_xfree
  have hBtRaw : Γ.Has "kissat_backtrack" Spec.Backtrack.backtrackSpec :=
    SpecTable.has_at hBk 5 rfl backtrackSpec_xfree
  have hAssignWarm := assignArrSetSpec_of_spec walkWarmupArrs_nodup walkAssignArrs_sub_warmup
    hAssignRaw
  have hBtWarm := backtrackArrSetSpec_of_spec walkWarmupArrs_nodup walkBacktrackArrs_sub_warmup
    hBtRaw
  have hBtReph := backtrackArrSetSpec_of_spec walkArrs_nodup walkBacktrackArrs_sub_walk hBtRaw
  have hFlushBin : Γ.Has "kissat_flush_binary_watches" Spec.Collect.flushBinaryWatchesSpec :=
    SpecTable.has_at hColMod 9 rfl flushBinaryWatchesSpec_xfree
  have hWlRaw : Γ.Has "kissat_watch_large_clauses" watchLargeClausesSpec :=
    SpecTable.has_at hColMod 4 rfl watchLargeClausesSpec_xfree
  have hWl := watchLargeWalkRunSpec_of_spec hWlRaw
  have hNdv : Γ.Has "kissat_next_decision_variable" nextDecVarSpec :=
    SpecTable.has_at hDec 0 rfl nextDecVarSpec_xfree
  have hAdd : Γ.Has "f64u_add" f64uAddSpec :=
    SpecTable.has_at hFl 3 rfl f64uAddSpec_xfree
  have hSub : Γ.Has "f64u_sub" f64uSubSpec :=
    SpecTable.has_at hFl 4 rfl f64uSubSpec_xfree
  have hMul : Γ.Has "f64u_mul" f64uMulSpec :=
    SpecTable.has_at hFl 5 rfl f64uMulSpec_xfree
  have hDiv : Γ.Has "f64u_div" f64uDivSpec :=
    SpecTable.has_at hFl 6 rfl f64uDivSpec_xfree
  have hFrom : Γ.Has "f64u_from_u64" f64uFromU64Spec :=
    SpecTable.has_at hFl 8 rfl f64uFromU64Spec_xfree
  have hTo : Γ.Has "f64u_to_u64" f64uToU64Spec :=
    SpecTable.has_at hFl 9 rfl f64uToU64Spec_xfree
  have hNlog : Γ.Has "kissat_nlogpown" kissatNlogpownSpec :=
    SpecTable.has_at hFl 13 rfl kissatNlogpownSpec_xfree
  have hFwdFlush : Γ.Has "kissat_forward_flush_large" forwardFlushLargeSpec :=
    SpecTable.has_at hFwd 1 rfl forwardFlushLargeSpec_xfree
  have hSpRaw := Spec.PropSearch.has_kissat_search_propagate hPS
  have hFlush : Γ.Has "kissat_flush_trail" Spec.PropSearch.flushTrailSpec :=
    Env.Sat.has hPS Spec.PropSearch.mem_kissat_flush_trail Spec.PropSearch.flushTrailSpec_xfree
  have hSp := searchPropagateWalkRunSpec_of_spec hSpRaw
  have hWm := Spec.Tiers.has_kissat_get_watermark hTi
  have hPush : Γ.Has "kissat_push_watch" Spec.Watch.pushWatchSpec :=
    SpecTable.has_at hWa 6 rfl pushWatchSpec_xfree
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