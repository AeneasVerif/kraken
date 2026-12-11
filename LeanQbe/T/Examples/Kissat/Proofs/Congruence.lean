/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Arena
public import LeanQbe.T.Examples.Kissat.Spec.Clause
public import LeanQbe.T.Examples.Kissat.Spec.Collect
public import LeanQbe.T.Examples.Kissat.Spec.Limits
public import LeanQbe.T.Examples.Kissat.Spec.Watch
public import LeanQbe.T.Examples.Kissat.Spec.Dense
public import LeanQbe.T.Examples.Kissat.Spec.Congruence
public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.SubsystemCert
import LeanQbe.T.Examples.Kissat.Proofs.Lib.CertTactics
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_find
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_merge
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_mark_trail
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_unit_fold
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_enqueue_var
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_equiv_fold
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_eval_equiv
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_emit_xor
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_has_clause_k
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_emit_xor4
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_extract_xor_k
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_try_xor_ite
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_count_binaries
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_match_binary
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_sift_lex_pairs
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_sort_lex_pairs
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_extract_binaries
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_find_units_equivs
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_extract_and_clause
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_extract_gates
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_match_and
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_match_xor
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_ht_remove
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_eval_gate
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_worklist_extract
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_worklist_merge
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_sift_pairs
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_sort_pairs
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_forward_subsume
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_u64_sift
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_u64_sort
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_bsearch_u64
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_copy_condbin
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_extract_condeq
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_merge_condeq
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence_extract_ites
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_cong_save_clear_bins
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_cong_restore_bins
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.kissat_congruence

/-!
# Canonical Upward-Only Certificate Hub for `Congruence` (`Proofs.Congruence`)

Assembles `SegCert deps Src.Congruence.fns Spec.Congruence.specs` from the `39` per-function
FrameCalc V2 WP proofs under `LeanQbe.T.Examples.Kissat.Proofs.Congruence.*` (`0` `Proof.*`
imports, `0` `FullMem`, `0` `public section`, `<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Proofs.Lib
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Src.Congruence

/-- Upstream specification table covering all external callees of `Src.Congruence`. -/
@[expose] public def deps : List SpecEntry :=
  Spec.Arena.specs ++ Spec.Clause.specs ++ Spec.Collect.specs ++ Spec.Limits.specs ++
    Spec.Watch.specs ++ Spec.Dense.specs

public theorem specs_sigs :
    Spec.Congruence.specs.map SpecEntry.sig = Src.Congruence.fns.map Fn.sig := by
  decide

public theorem specs_nodup :
    (Spec.Congruence.specs.map SpecEntry.name).Nodup := by
  decide

public theorem specs_noExit :
    Spec.Congruence.specs.all SpecEntry.noExit = true := rfl

/-- Canonical upward-only `39`-function segment certificate for `Kissat.Src.Congruence`. -/
public theorem cert : SegCert deps Src.Congruence.fns Spec.Congruence.specs := by
  intro Γ hDeps hOwn
  have hArena : Γ.Sat Spec.Arena.specs := by sat_proj hDeps
  have hClause : Γ.Sat Spec.Clause.specs := by sat_proj hDeps
  have hCollect : Γ.Sat Spec.Collect.specs := by sat_proj hDeps
  have hLimits : Γ.Sat Spec.Limits.specs := by sat_proj hDeps
  have hWatch : Γ.Sat Spec.Watch.specs := by sat_proj hDeps
  have hDense : Γ.Sat Spec.Dense.specs := by sat_proj hDeps
  have hNext : Γ.Has "kissat_arena_next" Spec.Arena.arenaNextSpec :=
    SpecTable.has_at hArena 0 rfl (by xfree)
  have hAddUnit : Γ.Has "kissat_assign_unit" Spec.Clause.assignUnitSpec :=
    SpecTable.has_at hClause 4 rfl (by xfree)
  have hAddBin : Γ.Has "kissat_new_binary_clause" Spec.Clause.addBinTopSpec :=
    SpecTable.has_at hClause 3 rfl (by xfree)
  have hFlush : Γ.Has "kissat_flush_binary_watches" Spec.Collect.flushBinaryWatchesSpec :=
    SpecTable.has_at hCollect 9 rfl (by xfree)
  have hSort : Γ.Has "kissat_sort_u32" Spec.Limits.sortU32Spec :=
    SpecTable.has_at hLimits 7 rfl (by xfree)
  have hHasBin : Γ.Has "kissat_has_binary" Spec.Watch.hasBinarySpec :=
    SpecTable.has_at hWatch 9 rfl (by xfree)
  have hWatchPush : Γ.Has "kissat_push_watch" Spec.Watch.pushWatchSpec :=
    SpecTable.has_at hWatch 6 rfl (by xfree)
  have hDefrag : Γ.Has "kissat_defrag_vectors" Spec.Watch.defragVectorsSpec :=
    SpecTable.has_at hWatch 5 rfl (by xfree)
  have hSortBin : Γ.Has "kissat_sort_binary_watches" Spec.Watch.sortBinaryWatchesSpec :=
    SpecTable.has_at hWatch 13 rfl (by xfree)
  have hDenseProp : Γ.Has "kissat_dense_propagate" Spec.Dense.densePropagateSpec :=
    SpecTable.has_at hDense 8 rfl (by xfree)
  have hFind : Γ.Has "kissat_congruence_find" congFindSpec :=
    SpecTable.has_at hOwn 0 rfl congFindSpec_xfree
  have hMerge : Γ.Has "kissat_congruence_merge" congMergeSpec :=
    SpecTable.has_at hOwn 1 rfl congMergeSpec_xfree
  have hMark : Γ.Has "kissat_congruence_mark_trail" congMarkTrailSpec :=
    SpecTable.has_at hOwn 2 rfl congMarkTrailSpec_xfree
  have hUnit : Γ.Has "kissat_congruence_unit_fold" congUnitFoldSpec :=
    SpecTable.has_at hOwn 3 rfl congUnitFoldSpec_xfree
  have hEnq : Γ.Has "kissat_congruence_enqueue_var" congEnqVarSpec :=
    SpecTable.has_at hOwn 4 rfl congEnqVarSpec_xfree
  have hEquiv : Γ.Has "kissat_congruence_equiv_fold" congEquivFoldSpec :=
    SpecTable.has_at hOwn 5 rfl congEquivFoldSpec_xfree
  have hEvalEquiv : Γ.Has "kissat_congruence_eval_equiv" congEvalEquivSpec :=
    SpecTable.has_at hOwn 6 rfl congEvalEquivSpec_xfree
  have hEmitXor : Γ.Has "kissat_congruence_emit_xor" congEmitXorSpec :=
    SpecTable.has_at hOwn 7 rfl congEmitXorSpec_xfree
  have hHasClK : Γ.Has "kissat_congruence_has_clause_k" congHasClauseKSpec :=
    SpecTable.has_at hOwn 8 rfl congHasClauseKSpec_xfree
  have hEmitXor4 : Γ.Has "kissat_congruence_emit_xor4" congEmitXor4Spec :=
    SpecTable.has_at hOwn 9 rfl congEmitXor4Spec_xfree
  have hExtractXorK : Γ.Has "kissat_congruence_extract_xor_k" congExtractXorKSpec :=
    SpecTable.has_at hOwn 10 rfl congExtractXorKSpec_xfree
  have hTryXorIte : Γ.Has "kissat_congruence_try_xor_ite" congTryXorIteSpec :=
    SpecTable.has_at hOwn 11 rfl congTryXorIteSpec_xfree
  have hCountBins : Γ.Has "kissat_congruence_count_binaries" congCountBinsSpec :=
    SpecTable.has_at hOwn 12 rfl congCountBinsSpec_xfree
  have hMatchBin : Γ.Has "kissat_congruence_match_binary" congMatchBinarySpec :=
    SpecTable.has_at hOwn 13 rfl congMatchBinarySpec_xfree
  have hSiftLex : Γ.Has "kissat_congruence_sift_lex_pairs" congSiftLexPairsSpec :=
    SpecTable.has_at hOwn 14 rfl congSiftLexPairsSpec_xfree
  have hSortLex : Γ.Has "kissat_congruence_sort_lex_pairs" congSortLexPairsSpec :=
    SpecTable.has_at hOwn 15 rfl congSortLexPairsSpec_xfree
  have hBin : Γ.Has "kissat_congruence_extract_binaries" congExtractBinariesSpec :=
    SpecTable.has_at hOwn 16 rfl congExtractBinariesSpec_xfree
  have hUnits : Γ.Has "kissat_congruence_find_units_equivs" congFindUnitsEquivsSpec :=
    SpecTable.has_at hOwn 17 rfl congFindUnitsEquivsSpec_xfree
  have hExtAnd : Γ.Has "kissat_congruence_extract_and_clause" congExtractAndClauseSpec :=
    SpecTable.has_at hOwn 18 rfl congExtractAndClauseSpec_xfree
  have hFid : Γ.Has "kissat_congruence_extract_gates" congExtractGatesSpec :=
    SpecTable.has_at hOwn 19 rfl congExtractGatesSpec_xfree
  have hAndMatch : Γ.Has "kissat_congruence_match_and" congMatchAndSpec :=
    SpecTable.has_at hOwn 20 rfl congMatchAndSpec_xfree
  have hXorMatch : Γ.Has "kissat_congruence_match_xor" congMatchXorSpec :=
    SpecTable.has_at hOwn 21 rfl congMatchXorSpec_xfree
  have hHtRemove : Γ.Has "kissat_congruence_ht_remove" congHtRemoveSpec :=
    SpecTable.has_at hOwn 22 rfl congHtRemoveSpec_xfree
  have hEval : Γ.Has "kissat_congruence_eval_gate" congEvalGateSpec :=
    SpecTable.has_at hOwn 23 rfl congEvalGateSpec_xfree
  have hWorkExt : Γ.Has "kissat_congruence_worklist_extract" congWorklistExtractSpec :=
    SpecTable.has_at hOwn 24 rfl congWorklistExtractSpec_xfree
  have hWorkMrg : Γ.Has "kissat_congruence_worklist_merge" congWorklistMergeSpec :=
    SpecTable.has_at hOwn 25 rfl congWorklistMergeSpec_xfree
  have hSiftPairs : Γ.Has "kissat_congruence_sift_pairs" congSiftPairsSpec :=
    SpecTable.has_at hOwn 26 rfl congSiftPairsSpec_xfree
  have hSortPairs : Γ.Has "kissat_congruence_sort_pairs" congSortPairsSpec :=
    SpecTable.has_at hOwn 27 rfl congSortPairsSpec_xfree
  have hFwd : Γ.Has "kissat_congruence_forward_subsume" congFwdSubsumeSpec :=
    SpecTable.has_at hOwn 28 rfl congFwdSubsumeSpec_xfree
  have hU64Sift : Γ.Has "kissat_congruence_u64_sift" congU64SiftSpec :=
    SpecTable.has_at hOwn 29 rfl congU64SiftSpec_xfree
  have hU64Sort : Γ.Has "kissat_congruence_u64_sort" congU64SortSpec :=
    SpecTable.has_at hOwn 30 rfl congU64SortSpec_xfree
  have hBsearch : Γ.Has "kissat_congruence_bsearch_u64" congBsearchU64Spec :=
    SpecTable.has_at hOwn 31 rfl congBsearchU64Spec_xfree
  have hCopy : Γ.Has "kissat_congruence_copy_condbin" congCopyCondbinSpec :=
    SpecTable.has_at hOwn 32 rfl congCopyCondbinSpec_xfree
  have hEx : Γ.Has "kissat_congruence_extract_condeq" congExtractCondeqSpec :=
    SpecTable.has_at hOwn 33 rfl congExtractCondeqSpec_xfree
  have hMergeCondeq : Γ.Has "kissat_congruence_merge_condeq" congMergeCondeqSpec :=
    SpecTable.has_at hOwn 34 rfl congMergeCondeqSpec_xfree
  have hIte : Γ.Has "kissat_congruence_extract_ites" congExtractItesSpec :=
    SpecTable.has_at hOwn 35 rfl congExtractItesSpec_xfree
  have hSave : Γ.Has "kissat_cong_save_clear_bins" congSaveClearBinsSpec :=
    SpecTable.has_at hOwn 36 rfl congSaveClearBinsSpec_xfree
  have hRestore : Γ.Has "kissat_cong_restore_bins" congRestoreBinsSpec :=
    SpecTable.has_at hOwn 37 rfl congRestoreBinsSpec_xfree
  unfold Src.Congruence.fns Spec.Congruence.specs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    trivial⟩
  · exact SpecEntry.Impl.of (kissat_congruence_find_wp Γ)
  · exact SpecEntry.Impl.of (kissat_congruence_merge_wp Γ hFind hAddBin)
  · exact SpecEntry.Impl.of (kissat_congruence_mark_trail_wp Γ hFind)
  · exact SpecEntry.Impl.of (kissat_congruence_unit_fold_wp Γ hAddUnit hDenseProp hMark)
  · exact SpecEntry.Impl.of (kissat_congruence_enqueue_var_wp Γ)
  · exact SpecEntry.Impl.of (kissat_congruence_equiv_fold_wp Γ hFind hMerge hUnit hAddUnit hMark)
  · exact SpecEntry.Impl.of (kissat_congruence_eval_equiv_wp Γ hFind hEquiv hEnq)
  · exact SpecEntry.Impl.of (kissat_congruence_emit_xor_wp Γ)
  · exact SpecEntry.Impl.of (kissat_congruence_has_clause_k_wp Γ)
  · exact SpecEntry.Impl.of (kissat_congruence_emit_xor4_wp Γ)
  · exact SpecEntry.Impl.of (kissat_congruence_extract_xor_k_wp Γ hHasClK hEmitXor4 hSort)
  · exact SpecEntry.Impl.of (kissat_congruence_try_xor_ite_wp Γ hHasClK hEmitXor)
  · exact SpecEntry.Impl.of (kissat_congruence_count_binaries_wp Γ)
  · exact SpecEntry.Impl.of (kissat_congruence_match_binary_wp Γ hHasBin)
  · exact SpecEntry.Impl.of (kissat_congruence_sift_lex_pairs_wp Γ)
  · exact SpecEntry.Impl.of (kissat_congruence_sort_lex_pairs_wp Γ hSiftLex)
  · exact SpecEntry.Impl.of
      (kissat_congruence_extract_binaries_wp Γ hCountBins hNext hMatchBin hHasBin hSortBin
        hSortLex hAddBin)
  · exact SpecEntry.Impl.of
      (kissat_congruence_find_units_equivs_wp Γ hAddUnit hUnit hSort hEvalEquiv)
  · exact SpecEntry.Impl.of (@kissat_congruence_extract_and_clause_wp Γ)
  · exact SpecEntry.Impl.of
      (@kissat_congruence_extract_gates_wp Γ hNext hCountBins hExtAnd hTryXorIte hExtractXorK)
  · exact SpecEntry.Impl.of (kissat_congruence_match_and_wp Γ hFind)
  · exact SpecEntry.Impl.of (@kissat_congruence_match_xor_wp Γ hFind hSort)
  · exact SpecEntry.Impl.of (kissat_congruence_ht_remove_wp Γ)
  · exact SpecEntry.Impl.of
      (kissat_congruence_eval_gate_wp Γ hSort hUnit hEvalEquiv hHtRemove hAndMatch hXorMatch
        hAddBin hDenseProp)
  · exact SpecEntry.Impl.of (kissat_congruence_worklist_extract_wp Γ hEval)
  · exact SpecEntry.Impl.of (kissat_congruence_worklist_merge_wp Γ hFind hEval)
  · exact SpecEntry.Impl.of (kissat_congruence_sift_pairs_wp Γ)
  · exact SpecEntry.Impl.of (kissat_congruence_sort_pairs_wp Γ hSiftPairs)
  · exact SpecEntry.Impl.of
      (kissat_congruence_forward_subsume_wp Γ hNext hAddUnit hFind hSortPairs hWatchPush hDenseProp)
  · exact SpecEntry.Impl.of (kissat_congruence_u64_sift_wp Γ)
  · exact SpecEntry.Impl.of (kissat_congruence_u64_sort_wp Γ hU64Sift)
  · exact SpecEntry.Impl.of (kissat_congruence_bsearch_u64_wp Γ)
  · exact SpecEntry.Impl.of (kissat_congruence_copy_condbin_wp Γ hU64Sort)
  · exact SpecEntry.Impl.of (kissat_congruence_extract_condeq_wp Γ hBsearch hU64Sort)
  · exact SpecEntry.Impl.of (kissat_congruence_merge_condeq_wp Γ)
  · exact SpecEntry.Impl.of
      (kissat_congruence_extract_ites_wp Γ hNext hWatchPush hCopy hEx hMergeCondeq)
  · exact SpecEntry.Impl.of (kissat_cong_save_clear_bins_wp Γ)
  · exact SpecEntry.Impl.of (kissat_cong_restore_bins_wp Γ hAddUnit hWatchPush)
  · exact SpecEntry.Impl.of
      (kissat_congruence_wp Γ hFind hBin hUnits hIte hFid hWorkExt hWorkMrg hSave hRestore hFwd
        hDenseProp hNext hWatchPush hDefrag hFlush)

@[expose] public def subsysCert : SubsystemCert :=
  ⟨Src.Congruence.fns, Spec.Congruence.specs, deps, specs_sigs, specs_noExit, cert⟩

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
