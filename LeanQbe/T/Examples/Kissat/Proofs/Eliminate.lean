/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Arena
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack
public import LeanQbe.T.Examples.Kissat.Spec.Clause
public import LeanQbe.T.Examples.Kissat.Spec.Collect
public import LeanQbe.T.Examples.Kissat.Spec.Definition
public import LeanQbe.T.Examples.Kissat.Spec.Dense
public import LeanQbe.T.Examples.Kissat.Spec.Extend
public import LeanQbe.T.Examples.Kissat.Spec.Float64
public import LeanQbe.T.Examples.Kissat.Spec.Forward
public import LeanQbe.T.Examples.Kissat.Spec.Gates
public import LeanQbe.T.Examples.Kissat.Spec.Internal
public import LeanQbe.T.Examples.Kissat.Spec.Limits
public import LeanQbe.T.Examples.Kissat.Spec.Tiers
public import LeanQbe.T.Examples.Kissat.Spec.Watch
public import LeanQbe.T.Examples.Kissat.Spec.Eliminate
public import LeanQbe.T.Examples.Kissat.Src.Eliminate
public import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.Deps
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.kissat_elim_heap_update
import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.kissat_generate_resolvent_pair_lit
import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.kissat_generate_resolvent_pair
import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.kissat_bve_flush_units_while_connected
import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.kissat_bve_collect_occurrences
import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.kissat_bve_weaken_clauses
import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.kissat_bve_commit_resolvents
import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.kissat_bve_extend_need
import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.kissat_bve_weaken_unit
import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.kissat_eliminate_variable
import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.kissat_elim_heap_pop
import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.kissat_elim_collect_neighbors
import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.kissat_eliminate_variables
import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.kissat_has_elim_candidates
import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.kissat_eliminate

/-!
# Canonical Upward-Only Certificate Hub for `Eliminate` (`Proofs.Eliminate`)

Assembles `SegCert deps Src.Eliminate.fns Spec.Eliminate.specs` from all `15` per-function
FrameCalc WP proofs under `LeanQbe.T.Examples.Kissat.Proofs.Eliminate.*` (`0` legacy imports,
`0` `FullMem`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Eliminate

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src.Eliminate

/-- Small-footprint upstream specification table covering all `extern` callees of
`Src.Eliminate`. -/
@[expose] public def deps : List SpecEntry :=
  Spec.Arena.specs ++ Spec.Backtrack.specs ++ Spec.Clause.specs ++ Spec.Collect.specs ++
    Spec.Definition.specs ++ Spec.Dense.specs ++ Spec.Extend.specs ++ Spec.Float64.specs ++
    Spec.Forward.specs ++ Spec.Gates.specs ++ Spec.Internal.specs ++ Spec.Limits.specs ++
    Spec.Tiers.specs ++ Spec.Watch.specs ++
    [ ⟨"kissat_defrag_vectors", [i64], [], defragVectorsSpec, true⟩
    , ⟨"kissat_push_watch", [i64, i32, i32, i32, i32], [.bool], pushWatchSpec, true⟩
    , ⟨"kissat_delete_binary", [i64, i32, i32], [], deleteBinarySpec, true⟩
    , ⟨"kissat_remove_binary_watch", [i64, i32, i32], [], removeBinaryWatchSpec, true⟩ ]

public theorem specs_sigs :
    Spec.Eliminate.specs.map SpecEntry.sig = Src.Eliminate.fns.map Fn.sig := rfl

public theorem cert : SegCert deps Src.Eliminate.fns Spec.Eliminate.specs := by
  intro Γ hDeps hOwn
  have hAr : Γ.Sat Spec.Arena.specs := fun e he => hDeps e (by simp [deps, he])
  have hBt : Γ.Sat Spec.Backtrack.specs := fun e he => hDeps e (by simp [deps, he])
  have hCl : Γ.Sat Spec.Clause.specs := fun e he => hDeps e (by simp [deps, he])
  have hColMod : Γ.Sat Spec.Collect.specs := fun e he => hDeps e (by simp [deps, he])
  have hDef : Γ.Sat Spec.Definition.specs := fun e he => hDeps e (by simp [deps, he])
  have hDn : Γ.Sat Spec.Dense.specs := fun e he => hDeps e (by simp [deps, he])
  have hEx : Γ.Sat Spec.Extend.specs := fun e he => hDeps e (by simp [deps, he])
  have hFl64 : Γ.Sat Spec.Float64.specs := fun e he => hDeps e (by simp [deps, he])
  have hFwd : Γ.Sat Spec.Forward.specs := fun e he => hDeps e (by simp [deps, he])
  have hGt : Γ.Sat Spec.Gates.specs := fun e he => hDeps e (by simp [deps, he])
  have hInt : Γ.Sat Spec.Internal.specs := fun e he => hDeps e (by simp [deps, he])
  have hLim : Γ.Sat Spec.Limits.specs := fun e he => hDeps e (by simp [deps, he])
  have hTi : Γ.Sat Spec.Tiers.specs := fun e he => hDeps e (by simp [deps, he])
  have hWa : Γ.Sat Spec.Watch.specs := fun e he => hDeps e (by simp [deps, he])
  have hAlloc := Spec.Arena.has_kissat_allocate_clause hAr
  have hDeact : Γ.Has "kissat_deactivate_variable" Spec.Backtrack.kissatDeactivateVariableSpec :=
    Env.Sat.has hBt
      (e := ⟨"kissat_deactivate_variable", [i64, i32, i32], [],
        Spec.Backtrack.kissatDeactivateVariableSpec, true⟩)
      (by simp [Spec.Backtrack.specs]) (by xfree)
  have hAsn : Γ.Has "kissat_assign_at_level" Spec.Backtrack.assignAtLevelSpec :=
    Env.Sat.has hBt
      (e := ⟨"kissat_assign_at_level", [i64, i32, i32, i32], [],
        Spec.Backtrack.assignAtLevelSpec, true⟩)
      (by simp [Spec.Backtrack.specs]) (by xfree)
  have hUnit : Γ.Has "kissat_assign_unit" Spec.Clause.assignUnitSpec :=
    Env.Sat.has hCl
      (e := ⟨"kissat_assign_unit", [i64, i32], [.bool], Spec.Clause.assignUnitSpec, true⟩)
      (by simp [Spec.Clause.specs]) (by xfree)
  have hBin : Γ.Has "kissat_new_binary_clause" Spec.Clause.addBinTopSpec :=
    Env.Sat.has hCl
      (e := ⟨"kissat_new_binary_clause", [i64, i32, i32], [i64],
        Spec.Clause.addBinTopSpec, true⟩)
      (by simp [Spec.Clause.specs]) (by xfree)
  have hFlL : Γ.Has "kissat_flush_large_connected" Spec.Collect.flushLargeConnectedSpec :=
    Env.Sat.has hColMod
      (e := ⟨"kissat_flush_large_connected", [i64], [],
        Spec.Collect.flushLargeConnectedSpec, true⟩)
      (by simp [Spec.Collect.specs]) (by xfree)
  have hDCol : Γ.Has "kissat_dense_collect" Spec.Collect.denseCollectSpec :=
    Env.Sat.has hColMod
      (e := ⟨"kissat_dense_collect", [i64], [], Spec.Collect.denseCollectSpec, true⟩)
      (by simp [Spec.Collect.specs]) (by xfree)
  have hFGD : Γ.Has "kissat_find_gates_dir" Spec.Definition.findGatesDirSpec :=
    Env.Sat.has hDef
      (e := ⟨"kissat_find_gates_dir", [i64, i32, i32, i32, .bool], [],
        Spec.Definition.findGatesDirSpec, true⟩)
      (by simp [Spec.Definition.specs]) (by xfree)
  have hFGF : Γ.Has "kissat_find_gates_fallback" Spec.Definition.findGatesFallbackSpec :=
    Env.Sat.has hDef
      (e := ⟨"kissat_find_gates_fallback", [i64, i32, i32, i32], [],
        Spec.Definition.findGatesFallbackSpec, true⟩)
      (by simp [Spec.Definition.specs]) (by xfree)
  have hDProp := Spec.Dense.has_kissat_dense_propagate hDn
  have hEnter := Spec.Dense.has_kissat_enter_dense_mode_extended hDn
  have hResume := Spec.Dense.has_kissat_resume_sparse_mode hDn
  have hWb := Spec.Extend.has_kissat_weaken_binary hEx
  have hWc := Spec.Extend.has_kissat_weaken_clause hEx
  have hMul := Spec.Float64.has_f64u_mul hFl64
  have hToU64 := Spec.Float64.has_f64u_to_u64 hFl64
  have hNlog := Spec.Float64.has_kissat_nlogpown hFl64
  have hFwdSub := Spec.Forward.has_kissat_forward_subsume_during_elimination hFwd
  have hScore : Γ.Has "kissat_eliminate_variable_score" Spec.Gates.eliminateVariableScoreSpec :=
    Env.Sat.has hGt
      (e := ⟨"kissat_eliminate_variable_score", [i64, i32], [i64],
        Spec.Gates.eliminateVariableScoreSpec, true⟩)
      (by simp [Spec.Gates.specs]) (by xfree)
  have hUp : Γ.Has "kissat_elim_heap_up" Spec.Gates.elimHeapUpSpec :=
    Env.Sat.has hGt
      (e := ⟨"kissat_elim_heap_up", [i64, i64, i32], [], Spec.Gates.elimHeapUpSpec, true⟩)
      (by simp [Spec.Gates.specs]) (by xfree)
  have hDown : Γ.Has "kissat_elim_heap_down" Spec.Gates.elimHeapDownSpec :=
    Env.Sat.has hGt
      (e := ⟨"kissat_elim_heap_down", [i64, i64, i32], [], Spec.Gates.elimHeapDownSpec, true⟩)
      (by simp [Spec.Gates.specs]) (by xfree)
  have hHPush : Γ.Has "kissat_elim_heap_push" Spec.Gates.elimHeapPushSpec :=
    Env.Sat.has hGt
      (e := ⟨"kissat_elim_heap_push", [i64, i64, i32], [i64], Spec.Gates.elimHeapPushSpec, true⟩)
      (by simp [Spec.Gates.specs]) (by xfree)
  have hCls : Γ.Has "kissat_classify" Spec.Internal.kissatClassifySpec :=
    Env.Sat.has hInt
      (e := ⟨"kissat_classify", [i64], [], Spec.Internal.kissatClassifySpec, true⟩)
      (by simp [Spec.Internal.specs]) (by xfree)
  have hDticks : Γ.Has "kissat_elim_delta_ticks" Spec.Limits.elimDeltaTicksSpec :=
    Env.Sat.has hLim
      (e := ⟨"kissat_elim_delta_ticks", [i64, .bool], [i64],
        Spec.Limits.elimDeltaTicksSpec, true⟩)
      (by simp [Spec.Limits.specs]) (by xfree)
  have hScale : Γ.Has "kissat_scale_delta" Spec.Limits.scaleDeltaSpec :=
    Env.Sat.has hLim
      (e := ⟨"kissat_scale_delta", [i64, i64], [i64], Spec.Limits.scaleDeltaSpec, true⟩)
      (by simp [Spec.Limits.specs]) (by xfree)
  have hDec : Γ.Has "kissat_dec_clause_count" Spec.Limits.decClauseCountSpec :=
    Env.Sat.has hLim
      (e := ⟨"kissat_dec_clause_count", [i64, i32], [], Spec.Limits.decClauseCountSpec, true⟩)
      (by simp [Spec.Limits.specs]) (by xfree)
  have hMark : Γ.Has "kissat_mark_added_literal" Spec.Limits.markAddedLiteralSpec :=
    Env.Sat.has hLim
      (e := ⟨"kissat_mark_added_literal", [i64, i32], [],
        Spec.Limits.markAddedLiteralSpec, true⟩)
      (by simp [Spec.Limits.specs]) (by xfree)
  have hSetWm := Spec.Tiers.has_kissat_set_watermark hTi
  have hRemBinW : Γ.Has "kissat_remove_binary_watch" Spec.Watch.removeBinaryWatchSpec :=
    Env.Sat.has hWa
      (e := ⟨"kissat_remove_binary_watch", [i64, i32, i32], [],
        Spec.Watch.removeBinaryWatchSpec, true⟩)
      (by simp [Spec.Watch.specs]) (by xfree)
  have hDefrag : Γ.Has "kissat_defrag_vectors" defragVectorsSpec :=
    Env.Sat.has hDeps
      (e := ⟨"kissat_defrag_vectors", [i64], [], defragVectorsSpec, true⟩)
      (by simp [deps]) defragVectorsSpec_xfree
  have hPushW : Γ.Has "kissat_push_watch" pushWatchSpec :=
    Env.Sat.has hDeps
      (e := ⟨"kissat_push_watch", [i64, i32, i32, i32, i32], [.bool], pushWatchSpec, true⟩)
      (by simp [deps]) pushWatchSpec_xfree
  have hDelBin : Γ.Has "kissat_delete_binary" deleteBinarySpec :=
    Env.Sat.has hDeps
      (e := ⟨"kissat_delete_binary", [i64, i32, i32], [], deleteBinarySpec, true⟩)
      (by simp [deps]) deleteBinarySpec_xfree
  have hRemBin : Γ.Has "kissat_remove_binary_watch" removeBinaryWatchSpec :=
    Env.Sat.has hDeps
      (e := ⟨"kissat_remove_binary_watch", [i64, i32, i32], [], removeBinaryWatchSpec, true⟩)
      (by simp [deps]) removeBinaryWatchSpec_xfree
  have hHUpd := Spec.Eliminate.has_kissat_elim_heap_update hOwn
  have hGPLit := Spec.Eliminate.has_kissat_generate_resolvent_pair_lit hOwn
  have hBveFl := Spec.Eliminate.has_kissat_bve_flush_units_while_connected hOwn
  have hCol := Spec.Eliminate.has_kissat_bve_collect_occurrences hOwn
  have hBveWc := Spec.Eliminate.has_kissat_bve_weaken_clauses hOwn
  have hCom := Spec.Eliminate.has_kissat_bve_commit_resolvents hOwn
  have hNeed := Spec.Eliminate.has_kissat_bve_extend_need hOwn
  have hWU := Spec.Eliminate.has_kissat_bve_weaken_unit hOwn
  have hVar := Spec.Eliminate.has_kissat_eliminate_variable hOwn
  have hHPop := Spec.Eliminate.has_kissat_elim_heap_pop hOwn
  have hVars := Spec.Eliminate.has_kissat_eliminate_variables hOwn
  have hCands := Spec.Eliminate.has_kissat_has_elim_candidates hOwn
  simp only [Src.Eliminate.fns, Spec.Eliminate.specs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_elim_heap_update_wp Γ hScore hUp hDown⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_generate_resolvent_pair_lit_wp Γ hDec hHPush⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_generate_resolvent_pair_wp Γ hGPLit⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_bve_flush_units_while_connected_wp Γ hDProp hDec hHPush⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_bve_collect_occurrences_wp Γ hRemBinW hHPush⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_bve_weaken_clauses_wp Γ hWb hWc hDelBin hDec hHPush⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_bve_commit_resolvents_wp Γ hUnit hBin hAlloc hPushW hMark hHUpd⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_bve_extend_need_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_bve_weaken_unit_wp Γ hDelBin hDec hHPush⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_eliminate_variable_wp hCol hRemBin hDec hHPush hDeact hNeed hWU hBveWc hFGD hFGF
        hGPLit hAsn hDefrag hCom⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_elim_heap_pop_wp Γ hDown⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_elim_collect_neighbors_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_eliminate_variables_wp Γ hFwdSub hBveFl hHPush hHPop hVar hFlL hDCol⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_has_elim_candidates_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_eliminate_wp Γ hDticks hNlog hMul hToU64 hScale hCands hEnter hFwdSub hResume hVars
        hCls hSetWm⟩

end LeanQbe.T.Examples.Kissat.Proofs.Eliminate
