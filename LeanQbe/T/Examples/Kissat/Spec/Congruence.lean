/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_find
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_merge
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_mark_trail
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_unit_fold
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_enqueue_var
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_equiv_fold
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_eval_equiv
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_emit_xor
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_has_clause_k
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_emit_xor4
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_extract_xor_k
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_try_xor_ite
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_count_binaries
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_match_binary
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_sift_lex_pairs
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_sort_lex_pairs
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_extract_binaries
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_find_units_equivs
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_extract_and_clause
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_extract_gates
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_match_and
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_match_xor
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_ht_remove
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_eval_gate
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_worklist_extract
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_worklist_merge
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_sift_pairs
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_sort_pairs
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_forward_subsume
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_u64_sift
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_u64_sort
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_bsearch_u64
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_copy_condbin
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_extract_condeq
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_merge_condeq
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_extract_ites
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_cong_save_clear_bins
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_cong_restore_bins
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence

/-!
# Congruence Closure Specification Hub (`Spec.Congruence`)

Canonical `39`-function specification table `Spec.Congruence.specs` matching
`Src.Congruence.fns` 1:1 (`0` inline `: Spec` contracts, `0` theorems, `0` `Proof.*` imports,
`0` `Src.*` imports).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Congruence

open LeanQbe.T

/-- Canonical `39`-function specification table for `Src.Congruence.fns`. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_congruence_find", [i64, i32], [i32], congFindSpec, true⟩
  , ⟨"kissat_congruence_merge", [i64, i32, i32], [.bool], congMergeSpec, true⟩
  , ⟨"kissat_congruence_mark_trail", [i64, i64, i32], [], congMarkTrailSpec, true⟩
  , ⟨"kissat_congruence_unit_fold", [i64, i32, i32], [i64], congUnitFoldSpec, true⟩
  , ⟨"kissat_congruence_enqueue_var", [i64, i64, i32], [], congEnqVarSpec, true⟩
  , ⟨"kissat_congruence_equiv_fold", [i64, i32, i32, i32], [i64], congEquivFoldSpec, true⟩
  , ⟨"kissat_congruence_eval_equiv", [i64, i32, i32, i32, i64], [i64], congEvalEquivSpec, true⟩
  , ⟨"kissat_congruence_emit_xor", [i64, i64, i32, i32, i32], [i64], congEmitXorSpec, true⟩
  , ⟨"kissat_congruence_has_clause_k", [i64, i32, i64, i64], [.bool],
      congHasClauseKSpec, true⟩
  , ⟨"kissat_congruence_emit_xor4", [i64, i64, i32, i32, i32, i32], [i64],
      congEmitXor4Spec, true⟩
  , ⟨"kissat_congruence_extract_xor_k", [i64, i64, i64, i64, i64, i64], [i64],
      congExtractXorKSpec, true⟩
  , ⟨"kissat_congruence_try_xor_ite", [i64, i64, i32, i64, i64, i64], [i64],
      congTryXorIteSpec, true⟩
  , ⟨"kissat_congruence_count_binaries", [i64], [], congCountBinsSpec, true⟩
  , ⟨"kissat_congruence_match_binary", [i64, i32, i32, i32], [.bool],
      congMatchBinarySpec, true⟩
  , ⟨"kissat_congruence_sift_lex_pairs", [i64, i64, i64], [], congSiftLexPairsSpec, true⟩
  , ⟨"kissat_congruence_sort_lex_pairs", [i64, i64], [], congSortLexPairsSpec, true⟩
  , ⟨"kissat_congruence_extract_binaries", [i64, i64], [i64], congExtractBinariesSpec, true⟩
  , ⟨"kissat_congruence_find_units_equivs", [i64, i64], [i64], congFindUnitsEquivsSpec, true⟩
  , ⟨"kissat_congruence_extract_and_clause", [i64, i32, i64, i64, i64], [i64],
      congExtractAndClauseSpec, true⟩
  , ⟨"kissat_congruence_extract_gates", [i64, i64, i64, i64], [i64],
      congExtractGatesSpec, true⟩
  , ⟨"kissat_congruence_match_and", [i64, i32, i32, .bool], [.bool], congMatchAndSpec, true⟩
  , ⟨"kissat_congruence_match_xor", [i64, i32, i32, .bool], [i32], congMatchXorSpec, true⟩
  , ⟨"kissat_congruence_ht_remove", [i64, i64, i64, i64, i64], [], congHtRemoveSpec, true⟩
  , ⟨"kissat_congruence_eval_gate", [i64, i64, i64, i64, i32, i64], [i64],
      congEvalGateSpec, true⟩
  , ⟨"kissat_congruence_worklist_extract", [i64, i64, i64, i64], [i64],
      congWorklistExtractSpec, true⟩
  , ⟨"kissat_congruence_worklist_merge", [i64, i64, i64, i64], [i64],
      congWorklistMergeSpec, true⟩
  , ⟨"kissat_congruence_sift_pairs", [i64, i64, i64], [], congSiftPairsSpec, true⟩
  , ⟨"kissat_congruence_sort_pairs", [i64, i64], [], congSortPairsSpec, true⟩
  , ⟨"kissat_congruence_forward_subsume", [i64, i64], [i64], congFwdSubsumeSpec, true⟩
  , ⟨"kissat_congruence_u64_sift", [i64, i64, i64], [], congU64SiftSpec, true⟩
  , ⟨"kissat_congruence_u64_sort", [i64, i64], [], congU64SortSpec, true⟩
  , ⟨"kissat_congruence_bsearch_u64", [i64, i64, i64, i64], [.bool], congBsearchU64Spec, true⟩
  , ⟨"kissat_congruence_copy_condbin", [i64, i32, i64, i64], [i64], congCopyCondbinSpec, true⟩
  , ⟨"kissat_congruence_extract_condeq", [i64, i64, i64, i64], [i64],
      congExtractCondeqSpec, true⟩
  , ⟨"kissat_congruence_merge_condeq", [i64, i32, i64, i64, i32, i32], [i32],
      congMergeCondeqSpec, true⟩
  , ⟨"kissat_congruence_extract_ites", [i64, i32, i32, i64], [i32], congExtractItesSpec, true⟩
  , ⟨"kissat_cong_save_clear_bins", [i64, i64, i64], [i64], congSaveClearBinsSpec, true⟩
  , ⟨"kissat_cong_restore_bins", [i64, i64, i64], [], congRestoreBinsSpec, true⟩
  , ⟨"kissat_congruence", [i64, i64], [i64], congDenseSpec, true⟩ ]

end LeanQbe.T.Examples.Kissat.Spec.Congruence
