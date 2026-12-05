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
  have hNext : Γ.Has "kissat_arena_next" Spec.Arena.arenaNextSpec :=
    Env.Sat.has hDeps
      (e := ⟨"kissat_arena_next", [i64, i32], [i32], Spec.Arena.arenaNextSpec, true⟩)
      (by simp [deps, Spec.Arena.specs]) (by xfree)
  have hAddUnit : Γ.Has "kissat_assign_unit" Spec.Clause.assignUnitSpec :=
    Env.Sat.has hDeps
      (e := ⟨"kissat_assign_unit", [i64, i32], [.bool], Spec.Clause.assignUnitSpec, true⟩)
      (by simp [deps, Spec.Clause.specs]) (by xfree)
  have hAddBin : Γ.Has "kissat_new_binary_clause" Spec.Clause.addBinTopSpec :=
    Env.Sat.has hDeps
      (e := ⟨"kissat_new_binary_clause", [i64, i32, i32], [i64],
        Spec.Clause.addBinTopSpec, true⟩)
      (by simp [deps, Spec.Clause.specs]) (by xfree)
  have hFlush : Γ.Has "kissat_flush_binary_watches" Spec.Collect.flushBinaryWatchesSpec :=
    Env.Sat.has hDeps
      (e := ⟨"kissat_flush_binary_watches", [i64], [], Spec.Collect.flushBinaryWatchesSpec, true⟩)
      (by simp [deps, Spec.Collect.specs]) (by xfree)
  have hSort : Γ.Has "kissat_sort_u32" Spec.Limits.sortU32Spec :=
    Env.Sat.has hDeps
      (e := ⟨"kissat_sort_u32", [i64, i32], [], Spec.Limits.sortU32Spec, true⟩)
      (by simp [deps, Spec.Limits.specs]) (by xfree)
  have hHasBin : Γ.Has "kissat_has_binary" Spec.Watch.hasBinarySpec :=
    Env.Sat.has hDeps
      (e := ⟨"kissat_has_binary", [i64, i32, i32], [.bool], Spec.Watch.hasBinarySpec, true⟩)
      (by simp [deps, Spec.Watch.specs]) (by xfree)
  have hWatchPush : Γ.Has "kissat_push_watch" Spec.Watch.pushWatchSpec :=
    Env.Sat.has hDeps
      (e := ⟨"kissat_push_watch", [i64, i32, i32, i32, i32], [.bool],
        Spec.Watch.pushWatchSpec, true⟩)
      (by simp [deps, Spec.Watch.specs]) (by xfree)
  have hDefrag : Γ.Has "kissat_defrag_vectors" Spec.Watch.defragVectorsSpec :=
    Env.Sat.has hDeps
      (e := ⟨"kissat_defrag_vectors", [i64], [], Spec.Watch.defragVectorsSpec, true⟩)
      (by simp [deps, Spec.Watch.specs]) (by xfree)
  have hSortBin : Γ.Has "kissat_sort_binary_watches" Spec.Watch.sortBinaryWatchesSpec :=
    Env.Sat.has hDeps
      (e := ⟨"kissat_sort_binary_watches", [i64], [], Spec.Watch.sortBinaryWatchesSpec, true⟩)
      (by simp [deps, Spec.Watch.specs]) (by xfree)
  have hDenseProp : Γ.Has "kissat_dense_propagate" Spec.Dense.densePropagateSpec :=
    Env.Sat.has hDeps
      (e := ⟨"kissat_dense_propagate", [i64], [.bool],
        Spec.Dense.densePropagateSpec, true⟩)
      (by simp [deps, Spec.Dense.specs]) (by xfree)
  have hFind : Γ.Has "kissat_congruence_find" congFindSpec :=
    Env.Sat.has hOwn
      (e := ⟨"kissat_congruence_find", [i64, i32], [i32], congFindSpec, true⟩)
      (by simp [Spec.Congruence.specs]) congFindSpec_xfree
  have hMerge : Γ.Has "kissat_congruence_merge" congMergeSpec :=
    Env.Sat.has hOwn
      (e := ⟨"kissat_congruence_merge", [i64, i32, i32], [.bool], congMergeSpec, true⟩)
      (by simp [Spec.Congruence.specs]) congMergeSpec_xfree
  have hMark : Γ.Has "kissat_congruence_mark_trail" congMarkTrailSpec :=
    Env.Sat.has hOwn
      (e := ⟨"kissat_congruence_mark_trail", [i64, i64, i32], [], congMarkTrailSpec, true⟩)
      (by simp [Spec.Congruence.specs]) congMarkTrailSpec_xfree
  have hUnit : Γ.Has "kissat_congruence_unit_fold" congUnitFoldSpec :=
    Env.Sat.has hOwn
      (e := ⟨"kissat_congruence_unit_fold", [i64, i32, i32], [i64], congUnitFoldSpec, true⟩)
      (by simp [Spec.Congruence.specs]) congUnitFoldSpec_xfree
  have hEnq : Γ.Has "kissat_congruence_enqueue_var" congEnqVarSpec :=
    Env.Sat.has hOwn
      (e := ⟨"kissat_congruence_enqueue_var", [i64, i64, i32], [], congEnqVarSpec, true⟩)
      (by simp [Spec.Congruence.specs]) congEnqVarSpec_xfree
  have hEquiv : Γ.Has "kissat_congruence_equiv_fold" congEquivFoldSpec :=
    Env.Sat.has hOwn
      (e := ⟨"kissat_congruence_equiv_fold", [i64, i32, i32, i32], [i64],
        congEquivFoldSpec, true⟩)
      (by simp [Spec.Congruence.specs]) congEquivFoldSpec_xfree
  have hEvalEquiv : Γ.Has "kissat_congruence_eval_equiv" congEvalEquivSpec :=
    Env.Sat.has hOwn
      (e := ⟨"kissat_congruence_eval_equiv", [i64, i32, i32, i32, i64], [i64],
        congEvalEquivSpec, true⟩)
      (by simp [Spec.Congruence.specs]) congEvalEquivSpec_xfree
  have hEmitXor : Γ.Has "kissat_congruence_emit_xor" congEmitXorSpec :=
    Env.Sat.has hOwn
      (e := ⟨"kissat_congruence_emit_xor", [i64, i64, i32, i32, i32], [i64],
        congEmitXorSpec, true⟩)
      (by simp [Spec.Congruence.specs]) congEmitXorSpec_xfree
  have hHasClK : Γ.Has "kissat_congruence_has_clause_k" congHasClauseKSpec :=
    Env.Sat.has hOwn
      (e := ⟨"kissat_congruence_has_clause_k", [i64, i32, i64, i64], [.bool],
        congHasClauseKSpec, true⟩)
      (by simp [Spec.Congruence.specs]) congHasClauseKSpec_xfree
  have hEmitXor4 : Γ.Has "kissat_congruence_emit_xor4" congEmitXor4Spec :=
    Env.Sat.has hOwn
      (e := ⟨"kissat_congruence_emit_xor4", [i64, i64, i32, i32, i32, i32], [i64],
        congEmitXor4Spec, true⟩)
      (by simp [Spec.Congruence.specs]) congEmitXor4Spec_xfree
  have hExtractXorK : Γ.Has "kissat_congruence_extract_xor_k" congExtractXorKSpec :=
    Env.Sat.has hOwn
      (e := ⟨"kissat_congruence_extract_xor_k", [i64, i64, i64, i64, i64, i64], [i64],
        congExtractXorKSpec, true⟩)
      (by simp [Spec.Congruence.specs]) congExtractXorKSpec_xfree
  have hTryXorIte : Γ.Has "kissat_congruence_try_xor_ite" congTryXorIteSpec :=
    Env.Sat.has hOwn
      (e := ⟨"kissat_congruence_try_xor_ite", [i64, i64, i32, i64, i64, i64], [i64],
        congTryXorIteSpec, true⟩)
      (by simp [Spec.Congruence.specs]) congTryXorIteSpec_xfree
  have hCountBins : Γ.Has "kissat_congruence_count_binaries" congCountBinsSpec :=
    Env.Sat.has hOwn
      (e := ⟨"kissat_congruence_count_binaries", [i64], [], congCountBinsSpec, true⟩)
      (by simp [Spec.Congruence.specs]) congCountBinsSpec_xfree
  have hMatchBin : Γ.Has "kissat_congruence_match_binary" congMatchBinarySpec :=
    Env.Sat.has hOwn
      (e := ⟨"kissat_congruence_match_binary", [i64, i32, i32, i32], [.bool],
        congMatchBinarySpec, true⟩)
      (by simp [Spec.Congruence.specs]) congMatchBinarySpec_xfree
  have hSiftLex : Γ.Has "kissat_congruence_sift_lex_pairs" congSiftLexPairsSpec :=
    Env.Sat.has hOwn
      (e := ⟨"kissat_congruence_sift_lex_pairs", [i64, i64, i64], [],
        congSiftLexPairsSpec, true⟩)
      (by simp [Spec.Congruence.specs]) congSiftLexPairsSpec_xfree
  have hSortLex : Γ.Has "kissat_congruence_sort_lex_pairs" congSortLexPairsSpec :=
    Env.Sat.has hOwn
      (e := ⟨"kissat_congruence_sort_lex_pairs", [i64, i64], [],
        congSortLexPairsSpec, true⟩)
      (by simp [Spec.Congruence.specs]) congSortLexPairsSpec_xfree
  have hBin : Γ.Has "kissat_congruence_extract_binaries" congExtractBinariesSpec :=
    Env.Sat.has hOwn
      (e := ⟨"kissat_congruence_extract_binaries", [i64, i64], [i64],
        congExtractBinariesSpec, true⟩)
      (by simp [Spec.Congruence.specs]) congExtractBinariesSpec_xfree
  have hUnits : Γ.Has "kissat_congruence_find_units_equivs" congFindUnitsEquivsSpec :=
    Env.Sat.has hOwn
      (e := ⟨"kissat_congruence_find_units_equivs", [i64, i64], [i64],
        congFindUnitsEquivsSpec, true⟩)
      (by simp [Spec.Congruence.specs]) congFindUnitsEquivsSpec_xfree
  have hExtAnd : Γ.Has "kissat_congruence_extract_and_clause" congExtractAndClauseSpec :=
    Env.Sat.has hOwn
      (e := ⟨"kissat_congruence_extract_and_clause", [i64, i32, i64, i64, i64], [i64],
        congExtractAndClauseSpec, true⟩)
      (by simp [Spec.Congruence.specs]) congExtractAndClauseSpec_xfree
  have hFid : Γ.Has "kissat_congruence_extract_gates" congExtractGatesSpec :=
    Env.Sat.has hOwn
      (e := ⟨"kissat_congruence_extract_gates", [i64, i64, i64, i64], [i64],
        congExtractGatesSpec, true⟩)
      (by simp [Spec.Congruence.specs]) congExtractGatesSpec_xfree
  have hAndMatch : Γ.Has "kissat_congruence_match_and" congMatchAndSpec :=
    Env.Sat.has hOwn
      (e := ⟨"kissat_congruence_match_and", [i64, i32, i32, .bool], [.bool],
        congMatchAndSpec, true⟩)
      (by simp [Spec.Congruence.specs]) congMatchAndSpec_xfree
  have hXorMatch : Γ.Has "kissat_congruence_match_xor" congMatchXorSpec :=
    Env.Sat.has hOwn
      (e := ⟨"kissat_congruence_match_xor", [i64, i32, i32, .bool], [i32],
        congMatchXorSpec, true⟩)
      (by simp [Spec.Congruence.specs]) congMatchXorSpec_xfree
  have hHtRemove : Γ.Has "kissat_congruence_ht_remove" congHtRemoveSpec :=
    Env.Sat.has hOwn
      (e := ⟨"kissat_congruence_ht_remove", [i64, i64, i64, i64, i64], [],
        congHtRemoveSpec, true⟩)
      (by simp [Spec.Congruence.specs]) congHtRemoveSpec_xfree
  have hEval : Γ.Has "kissat_congruence_eval_gate" congEvalGateSpec :=
    Env.Sat.has hOwn
      (e := ⟨"kissat_congruence_eval_gate", [i64, i64, i64, i64, i32, i64], [i64],
        congEvalGateSpec, true⟩)
      (by simp [Spec.Congruence.specs]) congEvalGateSpec_xfree
  have hWorkExt : Γ.Has "kissat_congruence_worklist_extract" congWorklistExtractSpec :=
    Env.Sat.has hOwn
      (e := ⟨"kissat_congruence_worklist_extract", [i64, i64, i64, i64], [i64],
        congWorklistExtractSpec, true⟩)
      (by simp [Spec.Congruence.specs]) congWorklistExtractSpec_xfree
  have hWorkMrg : Γ.Has "kissat_congruence_worklist_merge" congWorklistMergeSpec :=
    Env.Sat.has hOwn
      (e := ⟨"kissat_congruence_worklist_merge", [i64, i64, i64, i64], [i64],
        congWorklistMergeSpec, true⟩)
      (by simp [Spec.Congruence.specs]) congWorklistMergeSpec_xfree
  have hSiftPairs : Γ.Has "kissat_congruence_sift_pairs" congSiftPairsSpec :=
    Env.Sat.has hOwn
      (e := ⟨"kissat_congruence_sift_pairs", [i64, i64, i64], [], congSiftPairsSpec, true⟩)
      (by simp [Spec.Congruence.specs]) congSiftPairsSpec_xfree
  have hSortPairs : Γ.Has "kissat_congruence_sort_pairs" congSortPairsSpec :=
    Env.Sat.has hOwn
      (e := ⟨"kissat_congruence_sort_pairs", [i64, i64], [], congSortPairsSpec, true⟩)
      (by simp [Spec.Congruence.specs]) congSortPairsSpec_xfree
  have hFwd : Γ.Has "kissat_congruence_forward_subsume" congFwdSubsumeSpec :=
    Env.Sat.has hOwn
      (e := ⟨"kissat_congruence_forward_subsume", [i64, i64], [i64],
        congFwdSubsumeSpec, true⟩)
      (by simp [Spec.Congruence.specs]) congFwdSubsumeSpec_xfree
  have hU64Sift : Γ.Has "kissat_congruence_u64_sift" congU64SiftSpec :=
    Env.Sat.has hOwn
      (e := ⟨"kissat_congruence_u64_sift", [i64, i64, i64], [], congU64SiftSpec, true⟩)
      (by simp [Spec.Congruence.specs]) congU64SiftSpec_xfree
  have hU64Sort : Γ.Has "kissat_congruence_u64_sort" congU64SortSpec :=
    Env.Sat.has hOwn
      (e := ⟨"kissat_congruence_u64_sort", [i64, i64], [], congU64SortSpec, true⟩)
      (by simp [Spec.Congruence.specs]) congU64SortSpec_xfree
  have hBsearch : Γ.Has "kissat_congruence_bsearch_u64" congBsearchU64Spec :=
    Env.Sat.has hOwn
      (e := ⟨"kissat_congruence_bsearch_u64", [i64, i64, i64, i64], [.bool],
        congBsearchU64Spec, true⟩)
      (by simp [Spec.Congruence.specs]) congBsearchU64Spec_xfree
  have hCopy : Γ.Has "kissat_congruence_copy_condbin" congCopyCondbinSpec :=
    Env.Sat.has hOwn
      (e := ⟨"kissat_congruence_copy_condbin", [i64, i32, i64, i64], [i64],
        congCopyCondbinSpec, true⟩)
      (by simp [Spec.Congruence.specs]) congCopyCondbinSpec_xfree
  have hEx : Γ.Has "kissat_congruence_extract_condeq" congExtractCondeqSpec :=
    Env.Sat.has hOwn
      (e := ⟨"kissat_congruence_extract_condeq", [i64, i64, i64, i64], [i64],
        congExtractCondeqSpec, true⟩)
      (by simp [Spec.Congruence.specs]) congExtractCondeqSpec_xfree
  have hMergeCondeq : Γ.Has "kissat_congruence_merge_condeq" congMergeCondeqSpec :=
    Env.Sat.has hOwn
      (e := ⟨"kissat_congruence_merge_condeq", [i64, i32, i64, i64, i32, i32], [i32],
        congMergeCondeqSpec, true⟩)
      (by simp [Spec.Congruence.specs]) congMergeCondeqSpec_xfree
  have hIte : Γ.Has "kissat_congruence_extract_ites" congExtractItesSpec :=
    Env.Sat.has hOwn
      (e := ⟨"kissat_congruence_extract_ites", [i64, i32, i32, i64], [i32],
        congExtractItesSpec, true⟩)
      (by simp [Spec.Congruence.specs]) congExtractItesSpec_xfree
  have hSave : Γ.Has "kissat_cong_save_clear_bins" congSaveClearBinsSpec :=
    Env.Sat.has hOwn
      (e := ⟨"kissat_cong_save_clear_bins", [i64, i64, i64], [i64],
        congSaveClearBinsSpec, true⟩)
      (by simp [Spec.Congruence.specs]) congSaveClearBinsSpec_xfree
  have hRestore : Γ.Has "kissat_cong_restore_bins" congRestoreBinsSpec :=
    Env.Sat.has hOwn
      (e := ⟨"kissat_cong_restore_bins", [i64, i64, i64], [],
        congRestoreBinsSpec, true⟩)
      (by simp [Spec.Congruence.specs]) congRestoreBinsSpec_xfree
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

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
