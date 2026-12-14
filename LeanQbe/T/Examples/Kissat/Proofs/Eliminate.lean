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
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.SubsystemCert
import LeanQbe.T.Examples.Kissat.Proofs.Lib.CertTactics
import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.kissat_elim_heap_update
import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.kissat_generate_resolvent_pair_lit
import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.kissat_bve_flush_units_while_connected
import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.kissat_bve_collect_occurrences
import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.kissat_bve_weaken_clauses
import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.kissat_bve_commit_resolvents
import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.kissat_bve_extend_need
import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.kissat_bve_weaken_unit
import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.kissat_eliminate_variable
import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.kissat_elim_heap_pop
import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.kissat_eliminate_variables
import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.kissat_has_elim_candidates
import LeanQbe.T.Examples.Kissat.Proofs.Eliminate.kissat_eliminate

/-!
# Canonical Upward-Only Certificate Hub for `Eliminate` (`Proofs.Eliminate`)

Assembles `SegCert deps Src.Eliminate.fns Spec.Eliminate.specs` from all `13` per-function
FrameCalc WP proofs under `LeanQbe.T.Examples.Kissat.Proofs.Eliminate.*` (`0` legacy imports,
`0` `FullMem`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Eliminate

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Proofs.Lib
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
  have hAr : Γ.Sat Spec.Arena.specs := by sat_proj hDeps
  have hBt : Γ.Sat Spec.Backtrack.specs := by sat_proj hDeps
  have hCl : Γ.Sat Spec.Clause.specs := by sat_proj hDeps
  have hColMod : Γ.Sat Spec.Collect.specs := by sat_proj hDeps
  have hDef : Γ.Sat Spec.Definition.specs := by sat_proj hDeps
  have hDn : Γ.Sat Spec.Dense.specs := by sat_proj hDeps
  have hEx : Γ.Sat Spec.Extend.specs := by sat_proj hDeps
  have hFl64 : Γ.Sat Spec.Float64.specs := by sat_proj hDeps
  have hFwd : Γ.Sat Spec.Forward.specs := by sat_proj hDeps
  have hGt : Γ.Sat Spec.Gates.specs := by sat_proj hDeps
  have hInt : Γ.Sat Spec.Internal.specs := by sat_proj hDeps
  have hLim : Γ.Sat Spec.Limits.specs := by sat_proj hDeps
  have hTi : Γ.Sat Spec.Tiers.specs := by sat_proj hDeps
  have hWa : Γ.Sat Spec.Watch.specs := by sat_proj hDeps
  have hExt := hDeps.right
  have hAlloc : Γ.Has "kissat_allocate_clause" Spec.Arena.allocClauseSpec :=
    SpecTable.has_at hAr 1 rfl (by xfree)
  have hDeact : Γ.Has "kissat_deactivate_variable" Spec.Backtrack.kissatDeactivateVariableSpec :=
    SpecTable.has_at hBt 0 rfl (by xfree)
  have hAsn : Γ.Has "kissat_assign_at_level" Spec.Backtrack.assignAtLevelSpec :=
    SpecTable.has_at hBt 1 rfl (by xfree)
  have hUnit : Γ.Has "kissat_assign_unit" Spec.Clause.assignUnitSpec :=
    SpecTable.has_at hCl 4 rfl (by xfree)
  have hBin : Γ.Has "kissat_new_binary_clause" Spec.Clause.addBinTopSpec :=
    SpecTable.has_at hCl 3 rfl (by xfree)
  have hFlL : Γ.Has "kissat_flush_large_connected" Spec.Collect.flushLargeConnectedSpec :=
    SpecTable.has_at hColMod 5 rfl (by xfree)
  have hDCol : Γ.Has "kissat_dense_collect" Spec.Collect.denseCollectSpec :=
    SpecTable.has_at hColMod 19 rfl (by xfree)
  have hFGD : Γ.Has "kissat_find_gates_dir" Spec.Definition.findGatesDirSpec :=
    SpecTable.has_at hDef 16 rfl (by xfree)
  have hDProp : Γ.Has "kissat_dense_propagate" Spec.Dense.densePropagateSpec :=
    SpecTable.has_at hDn 8 rfl Spec.Dense.densePropagateSpec_xfree
  have hEnter : Γ.Has "kissat_enter_dense_mode_extended" Spec.Dense.enterDenseModeExtendedSpec :=
    SpecTable.has_at hDn 2 rfl Spec.Dense.enterDenseModeExtendedSpec_xfree
  have hResume : Γ.Has "kissat_resume_sparse_mode" Spec.Dense.resumeSparseModeSpec :=
    SpecTable.has_at hDn 6 rfl (by xfree)
  have hWb : Γ.Has "kissat_weaken_binary" Spec.Extend.weakenBinarySpec :=
    SpecTable.has_at hEx 0 rfl (by xfree)
  have hWc : Γ.Has "kissat_weaken_clause" Spec.Extend.weakenClauseSpec :=
    SpecTable.has_at hEx 1 rfl (by xfree)
  have hMul : Γ.Has "f64u_mul" Spec.Float64.f64uMulSpec := SpecTable.has_at hFl64 5 rfl (by xfree)
  have hToU64 : Γ.Has "f64u_to_u64" Spec.Float64.f64uToU64Spec :=
    SpecTable.has_at hFl64 9 rfl (by xfree)
  have hNlog : Γ.Has "kissat_nlogpown" Spec.Float64.kissatNlogpownSpec :=
    SpecTable.has_at hFl64 13 rfl (by xfree)
  have hFwdSub : Γ.Has "kissat_forward_subsume_during_elimination"
      Spec.Forward.forwardSubsumeDuringEliminationSpec :=
    SpecTable.has_at hFwd 7 rfl (by xfree)
  have hScore : Γ.Has "kissat_eliminate_variable_score" Spec.Gates.eliminateVariableScoreSpec :=
    SpecTable.has_at hGt 1 rfl (by xfree)
  have hUp : Γ.Has "kissat_elim_heap_up" Spec.Gates.elimHeapUpSpec :=
    SpecTable.has_at hGt 2 rfl (by xfree)
  have hDown : Γ.Has "kissat_elim_heap_down" Spec.Gates.elimHeapDownSpec :=
    SpecTable.has_at hGt 3 rfl (by xfree)
  have hHPush : Γ.Has "kissat_elim_heap_push" Spec.Gates.elimHeapPushSpec :=
    SpecTable.has_at hGt 4 rfl (by xfree)
  have hCls : Γ.Has "kissat_classify" Spec.Internal.kissatClassifySpec :=
    SpecTable.has_at hInt 13 rfl (by xfree)
  have hDticks : Γ.Has "kissat_elim_delta_ticks" Spec.Limits.elimDeltaTicksSpec :=
    SpecTable.has_at hLim 9 rfl (by xfree)
  have hScale : Γ.Has "kissat_scale_delta" Spec.Limits.scaleDeltaSpec :=
    SpecTable.has_at hLim 5 rfl (by xfree)
  have hDec : Γ.Has "kissat_dec_clause_count" Spec.Limits.decClauseCountSpec :=
    SpecTable.has_at hLim 13 rfl (by xfree)
  have hMark : Γ.Has "kissat_mark_added_literal" Spec.Limits.markAddedLiteralSpec :=
    SpecTable.has_at hLim 14 rfl (by xfree)
  have hSetWm : Γ.Has "kissat_set_watermark" Spec.Tiers.setWatermarkSpec :=
    SpecTable.has_at hTi 14 rfl (by
      rintro ⟨_, k, _, ⟨⟩⟩ _ _ _ _ hwm
      by_cases hk : k.toNat < 8 <;>
        simpa [Spec.Tiers.setWatermarkSpec, Spec.Tiers.wmSetSpec, hk] using hwm)
  have hRemBinW : Γ.Has "kissat_remove_binary_watch" Spec.Watch.removeBinaryWatchSpec :=
    SpecTable.has_at hWa 10 rfl (by xfree)
  have hDefrag : Γ.Has "kissat_defrag_vectors" defragVectorsSpec :=
    SpecTable.has_at hExt 0 rfl defragVectorsSpec_xfree
  have hPushW : Γ.Has "kissat_push_watch" pushWatchSpec :=
    SpecTable.has_at hExt 1 rfl pushWatchSpec_xfree
  have hDelBin : Γ.Has "kissat_delete_binary" deleteBinarySpec :=
    SpecTable.has_at hExt 2 rfl deleteBinarySpec_xfree
  have hRemBin : Γ.Has "kissat_remove_binary_watch" removeBinaryWatchSpec :=
    SpecTable.has_at hExt 3 rfl removeBinaryWatchSpec_xfree
  have hHUpd : Γ.Has "kissat_elim_heap_update" Spec.Eliminate.elimHeapUpdateSpec :=
    SpecTable.has_at hOwn 0 rfl (by xfree)
  have hGPLit :
      Γ.Has "kissat_generate_resolvent_pair_lit" Spec.Eliminate.generateResolventPairLitSpec :=
    SpecTable.has_at hOwn 1 rfl (by xfree)
  have hBveFl :
      Γ.Has "kissat_bve_flush_units_while_connected"
        Spec.Eliminate.bveFlushUnitsWhileConnectedSpec :=
    SpecTable.has_at hOwn 2 rfl (by xfree)
  have hCol : Γ.Has "kissat_bve_collect_occurrences" Spec.Eliminate.bveCollectOccurrencesSpec :=
    SpecTable.has_at hOwn 3 rfl (by xfree)
  have hBveWc : Γ.Has "kissat_bve_weaken_clauses" Spec.Eliminate.bveWeakenClausesSpec :=
    SpecTable.has_at hOwn 4 rfl (by xfree)
  have hCom : Γ.Has "kissat_bve_commit_resolvents" Spec.Eliminate.bveCommitResolventsSpec :=
    SpecTable.has_at hOwn 5 rfl (by xfree)
  have hNeed : Γ.Has "kissat_bve_extend_need" Spec.Eliminate.bveExtendNeedSpec :=
    SpecTable.has_at hOwn 6 rfl (by xfree)
  have hWU : Γ.Has "kissat_bve_weaken_unit" Spec.Eliminate.bveWeakenUnitSpec :=
    SpecTable.has_at hOwn 7 rfl (by xfree)
  have hVar : Γ.Has "kissat_eliminate_variable" Spec.Eliminate.eliminateVariableSpec :=
    SpecTable.has_at hOwn 8 rfl (by xfree)
  have hHPop : Γ.Has "kissat_elim_heap_pop" Spec.Eliminate.elimHeapPopSpec :=
    SpecTable.has_at hOwn 9 rfl (by xfree)
  have hVars : Γ.Has "kissat_eliminate_variables" Spec.Eliminate.eliminateVariablesSpec :=
    SpecTable.has_at hOwn 10 rfl (by xfree)
  have hCands : Γ.Has "kissat_has_elim_candidates" Spec.Eliminate.hasElimCandidatesSpec :=
    SpecTable.has_at hOwn 11 rfl Spec.Eliminate.hasElimCandidatesSpec_xfree
  simp only [Src.Eliminate.fns, Spec.Eliminate.specs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_elim_heap_update_wp Γ hScore hUp hDown⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_generate_resolvent_pair_lit_wp Γ hDec hHPush⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_bve_flush_units_while_connected_wp Γ hDProp hDec hHPush⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_bve_collect_occurrences_wp Γ hRemBinW hHPush⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_bve_weaken_clauses_wp Γ hWb hWc hDelBin hDec hHPush⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_bve_commit_resolvents_wp Γ hUnit hBin hAlloc hPushW hMark hHUpd⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_bve_extend_need_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_bve_weaken_unit_wp Γ hDelBin hDec hHPush⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_eliminate_variable_wp hCol hRemBin hDec hHPush hDeact hNeed hWU hBveWc hFGD
        hGPLit hAsn hDefrag hCom⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_elim_heap_pop_wp Γ hDown⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_eliminate_variables_wp Γ hFwdSub hBveFl hHPush hHPop hVar hFlL hDCol⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_has_elim_candidates_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_eliminate_wp Γ hDticks hNlog hMul hToU64 hScale hCands hEnter hFwdSub hResume hVars
        hCls hSetWm⟩

public theorem specs_nodup : (Spec.Eliminate.specs.map SpecEntry.name).Nodup := by decide

public theorem specs_noExit : Spec.Eliminate.specs.all SpecEntry.noExit = true := rfl

@[expose] public def subsysCert : SubsystemCert :=
  ⟨Src.Eliminate.fns, Spec.Eliminate.specs, deps, specs_sigs, specs_noExit, cert⟩

end LeanQbe.T.Examples.Kissat.Proofs.Eliminate
