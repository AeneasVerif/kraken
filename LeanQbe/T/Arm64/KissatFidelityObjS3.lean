/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Congruence
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceMerge
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceUnitFold
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceEquivFold
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceEvalEquiv
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceHasClauseK
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceExtractXorK
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceTryXorIte
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceCountBinaries
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceMatchBinary
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceSortLexPairs
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceExtractBinaries
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceFindUnitsEquivs
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceExtractAndClause
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceExtractGates
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceMatchAnd
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceMatchXor
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceEvalGate
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceWorklistExtract
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceWorklistMerge
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceSortPairs
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceForwardSubsume
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceU64Sort
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceCopyCondbin
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceExtractCondeq
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceMergeCondeq
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceExtractItes
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongSaveClearBins
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongRestoreBins
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruence
import LeanQbe.T.FlatLemmas

/-!
# Kissat Hint-Equality Shard `S3` for `Arm64.KissatFidelityObj`
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.KissatFidelityObjS3

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.Kissat.Build
open LeanQbe.T.Examples.Kissat.Build.Arm64

private theorem chunksHints_append {T : Target} {lt : LegalTarget} {exits : List Sym}
    {nX : Nat} :
    ∀ (cs₁ cs₂ : List (CompiledChunk T lt exits nX)),
      chunksHints (cs₁ ++ cs₂) = chunksHints cs₁ ++ chunksHints cs₂
  | [], _ => rfl
  | c :: cs₁, cs₂ => by
    show c.hints ++ chunksHints (cs₁ ++ cs₂) = (c.hints ++ chunksHints cs₁) ++ chunksHints cs₂
    rw [chunksHints_append cs₁ cs₂, List.append_assoc]

private theorem chunksHints_allChunks_nil {T : Target} {lt : LegalTarget} {exits : List Sym}
    {nX maxB : Nat} :
    chunksHints (SegChunks.allChunks ([] : List (SegChunks T lt exits nX maxB))) = [] := rfl

private theorem chunksHints_allChunks_cons {T : Target} {lt : LegalTarget} {exits : List Sym}
    {nX maxB : Nat} (s : SegChunks T lt exits nX maxB)
    (ss : List (SegChunks T lt exits nX maxB)) :
    chunksHints (SegChunks.allChunks (s :: ss)) =
      chunksHints s.chunks ++ chunksHints (SegChunks.allChunks ss) := by
  change chunksHints (s.chunks ++ SegChunks.allChunks ss) = _
  exact chunksHints_append s.chunks (SegChunks.allChunks ss)

private theorem hints_singleton_eq {T : Target} {lt : LegalTarget} {exits : List Sym}
    {nX maxB : Nat} {a : List T.Hints} {s : SegChunks T lt exits nX maxB}
    (ha : a = chunksHints s.chunks) :
    a = chunksHints (SegChunks.allChunks [s]) := by
  rw [chunksHints_allChunks_cons, chunksHints_allChunks_nil, List.append_nil, ha]

private theorem hints_cons_eq {T : Target} {lt : LegalTarget} {exits : List Sym}
    {nX maxB : Nat} {a b : List T.Hints} {s : SegChunks T lt exits nX maxB}
    {ss : List (SegChunks T lt exits nX maxB)}
    (ha : a = chunksHints s.chunks)
    (hb : b = chunksHints (SegChunks.allChunks ss)) :
    a ++ b = chunksHints (SegChunks.allChunks (s :: ss)) := by
  rw [chunksHints_allChunks_cons, ha, hb]

private theorem hints_append_allChunks {T : Target} {lt : LegalTarget} {exits : List Sym}
    {nX maxB : Nat} {a b : List T.Hints} {ss₁ ss₂ : List (SegChunks T lt exits nX maxB)}
    (ha : a = chunksHints (SegChunks.allChunks ss₁))
    (hb : b = chunksHints (SegChunks.allChunks ss₂)) :
    a ++ b = chunksHints (SegChunks.allChunks (ss₁ ++ ss₂)) := by
  rw [SegChunks.allChunks_append, chunksHints_append, ha, hb]

private theorem h_Congruence_0 :
    [Oracle.Arm64.Congruence.hint_kissat_congruence_find] =
      chunksHints Arm64.Congruence.cert.part0.chunks := by
  t_kernel_rfl

private theorem h_Congruence_1 :
    [Oracle.Arm64.Congruence.hint_kissat_congruence_merge] =
      chunksHints Arm64.Congruence.KissatCongruenceMerge.cert.chunks := by
  t_kernel_rfl

private theorem h_Congruence_2 :
    [Oracle.Arm64.Congruence.hint_kissat_congruence_mark_trail] =
      chunksHints Arm64.Congruence.cert.part1.chunks := by
  t_kernel_rfl

private theorem h_Congruence_3 :
    [Oracle.Arm64.Congruence.hint_kissat_congruence_unit_fold] =
      chunksHints Arm64.Congruence.KissatCongruenceUnitFold.cert.chunks := by
  t_kernel_rfl

private theorem h_Congruence_4 :
    [Oracle.Arm64.Congruence.hint_kissat_congruence_enqueue_var] =
      chunksHints Arm64.Congruence.cert.part2.chunks := by
  t_kernel_rfl

private theorem h_Congruence_5 :
    [Oracle.Arm64.Congruence.hint_kissat_congruence_equiv_fold] =
      chunksHints Arm64.Congruence.KissatCongruenceEquivFold.cert.chunks := by
  t_kernel_rfl

private theorem h_Congruence_6 :
    [Oracle.Arm64.Congruence.hint_kissat_congruence_eval_equiv] =
      chunksHints Arm64.Congruence.KissatCongruenceEvalEquiv.cert.chunks := by
  t_kernel_rfl

private theorem h_Congruence_7 :
    [Oracle.Arm64.Congruence.hint_kissat_congruence_emit_xor] =
      chunksHints Arm64.Congruence.cert.part3.chunks := by
  t_kernel_rfl

private theorem h_Congruence_8 :
    [Oracle.Arm64.Congruence.hint_kissat_congruence_has_clause_k] =
      chunksHints Arm64.Congruence.KissatCongruenceHasClauseK.cert.chunks := by
  t_kernel_rfl

private theorem h_Congruence_9 :
    [Oracle.Arm64.Congruence.hint_kissat_congruence_emit_xor4] =
      chunksHints Arm64.Congruence.cert.part4.chunks := by
  t_kernel_rfl

private theorem h_Congruence_10 :
    [Oracle.Arm64.Congruence.hint_kissat_congruence_extract_xor_k] =
      chunksHints Arm64.Congruence.KissatCongruenceExtractXorK.cert.chunks := by
  t_kernel_rfl

private theorem h_Congruence_11 :
    [Oracle.Arm64.Congruence.hint_kissat_congruence_try_xor_ite] =
      chunksHints Arm64.Congruence.KissatCongruenceTryXorIte.cert.chunks := by
  t_kernel_rfl

private theorem h_Congruence_12 :
    [Oracle.Arm64.Congruence.hint_kissat_congruence_count_binaries] =
      chunksHints Arm64.Congruence.KissatCongruenceCountBinaries.cert.chunks := by
  t_kernel_rfl

private theorem h_Congruence_13 :
    [Oracle.Arm64.Congruence.hint_kissat_congruence_match_binary] =
      chunksHints Arm64.Congruence.KissatCongruenceMatchBinary.cert.chunks := by
  t_kernel_rfl

private theorem h_Congruence_14 :
    [Oracle.Arm64.Congruence.hint_kissat_congruence_sift_lex_pairs] =
      chunksHints Arm64.Congruence.cert.part5.chunks := by
  t_kernel_rfl

private theorem h_Congruence_15 :
    [Oracle.Arm64.Congruence.hint_kissat_congruence_sort_lex_pairs] =
      chunksHints Arm64.Congruence.KissatCongruenceSortLexPairs.cert.chunks := by
  t_kernel_rfl

private theorem h_Congruence_16 :
    [Oracle.Arm64.Congruence.hint_kissat_congruence_extract_binaries] =
      chunksHints Arm64.Congruence.KissatCongruenceExtractBinaries.cert.chunks := by
  t_kernel_rfl

private theorem h_Congruence_17 :
    [Oracle.Arm64.Congruence.hint_kissat_congruence_find_units_equivs] =
      chunksHints Arm64.Congruence.KissatCongruenceFindUnitsEquivs.cert.chunks := by
  t_kernel_rfl

private theorem h_Congruence_18 :
    [Oracle.Arm64.Congruence.hint_kissat_congruence_extract_and_clause] =
      chunksHints Arm64.Congruence.KissatCongruenceExtractAndClause.cert.chunks := by
  t_kernel_rfl

private theorem h_Congruence_19 :
    [Oracle.Arm64.Congruence.hint_kissat_congruence_extract_gates] =
      chunksHints Arm64.Congruence.KissatCongruenceExtractGates.cert.chunks := by
  t_kernel_rfl

private theorem h_Congruence_20 :
    [Oracle.Arm64.Congruence.hint_kissat_congruence_match_and] =
      chunksHints Arm64.Congruence.KissatCongruenceMatchAnd.cert.chunks := by
  t_kernel_rfl

private theorem h_Congruence_21 :
    [Oracle.Arm64.Congruence.hint_kissat_congruence_match_xor] =
      chunksHints Arm64.Congruence.KissatCongruenceMatchXor.cert.chunks := by
  t_kernel_rfl

private theorem h_Congruence_22 :
    [Oracle.Arm64.Congruence.hint_kissat_congruence_ht_remove] =
      chunksHints Arm64.Congruence.cert.part6.chunks := by
  t_kernel_rfl

private theorem h_Congruence_23 :
    [Oracle.Arm64.Congruence.hint_kissat_congruence_eval_gate] =
      chunksHints Arm64.Congruence.KissatCongruenceEvalGate.cert.chunks := by
  t_kernel_rfl

private theorem h_Congruence_24 :
    [Oracle.Arm64.Congruence.hint_kissat_congruence_worklist_extract] =
      chunksHints Arm64.Congruence.KissatCongruenceWorklistExtract.cert.chunks := by
  t_kernel_rfl

private theorem h_Congruence_25 :
    [Oracle.Arm64.Congruence.hint_kissat_congruence_worklist_merge] =
      chunksHints Arm64.Congruence.KissatCongruenceWorklistMerge.cert.chunks := by
  t_kernel_rfl

private theorem h_Congruence_26 :
    [Oracle.Arm64.Congruence.hint_kissat_congruence_sift_pairs] =
      chunksHints Arm64.Congruence.cert.part7.chunks := by
  t_kernel_rfl

private theorem h_Congruence_27 :
    [Oracle.Arm64.Congruence.hint_kissat_congruence_sort_pairs] =
      chunksHints Arm64.Congruence.KissatCongruenceSortPairs.cert.chunks := by
  t_kernel_rfl

private theorem h_Congruence_28 :
    [Oracle.Arm64.Congruence.hint_kissat_congruence_forward_subsume] =
      chunksHints Arm64.Congruence.KissatCongruenceForwardSubsume.cert.chunks := by
  t_kernel_rfl

private theorem h_Congruence_29 :
    [Oracle.Arm64.Congruence.hint_kissat_congruence_u64_sift] =
      chunksHints Arm64.Congruence.cert.part8.chunks := by
  t_kernel_rfl

private theorem h_Congruence_30 :
    [Oracle.Arm64.Congruence.hint_kissat_congruence_u64_sort] =
      chunksHints Arm64.Congruence.KissatCongruenceU64Sort.cert.chunks := by
  t_kernel_rfl

private theorem h_Congruence_31 :
    [Oracle.Arm64.Congruence.hint_kissat_congruence_bsearch_u64] =
      chunksHints Arm64.Congruence.cert.part9.chunks := by
  t_kernel_rfl

private theorem h_Congruence_32 :
    [Oracle.Arm64.Congruence.hint_kissat_congruence_copy_condbin] =
      chunksHints Arm64.Congruence.KissatCongruenceCopyCondbin.cert.chunks := by
  t_kernel_rfl

private theorem h_Congruence_33 :
    [Oracle.Arm64.Congruence.hint_kissat_congruence_extract_condeq] =
      chunksHints Arm64.Congruence.KissatCongruenceExtractCondeq.cert.chunks := by
  t_kernel_rfl

private theorem h_Congruence_34 :
    [Oracle.Arm64.Congruence.hint_kissat_congruence_merge_condeq] =
      chunksHints Arm64.Congruence.KissatCongruenceMergeCondeq.cert.chunks := by
  t_kernel_rfl

private theorem h_Congruence_35 :
    [Oracle.Arm64.Congruence.hint_kissat_congruence_extract_ites] =
      chunksHints Arm64.Congruence.KissatCongruenceExtractItes.cert.chunks := by
  t_kernel_rfl

private theorem h_Congruence_36 :
    [Oracle.Arm64.Congruence.hint_kissat_cong_save_clear_bins] =
      chunksHints Arm64.Congruence.KissatCongSaveClearBins.cert.chunks := by
  t_kernel_rfl

private theorem h_Congruence_37 :
    [Oracle.Arm64.Congruence.hint_kissat_cong_restore_bins] =
      chunksHints Arm64.Congruence.KissatCongRestoreBins.cert.chunks := by
  t_kernel_rfl

private theorem h_Congruence_38 :
    [Oracle.Arm64.Congruence.hint_kissat_congruence] =
      chunksHints Arm64.Congruence.KissatCongruence.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Congruence :
    Oracle.Arm64.Congruence.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Congruence.cert.part0, Arm64.Congruence.KissatCongruenceMerge.cert,
        Arm64.Congruence.cert.part1, Arm64.Congruence.KissatCongruenceUnitFold.cert,
        Arm64.Congruence.cert.part2, Arm64.Congruence.KissatCongruenceEquivFold.cert,
        Arm64.Congruence.KissatCongruenceEvalEquiv.cert, Arm64.Congruence.cert.part3,
        Arm64.Congruence.KissatCongruenceHasClauseK.cert, Arm64.Congruence.cert.part4,
        Arm64.Congruence.KissatCongruenceExtractXorK.cert,
        Arm64.Congruence.KissatCongruenceTryXorIte.cert,
        Arm64.Congruence.KissatCongruenceCountBinaries.cert,
        Arm64.Congruence.KissatCongruenceMatchBinary.cert, Arm64.Congruence.cert.part5,
        Arm64.Congruence.KissatCongruenceSortLexPairs.cert,
        Arm64.Congruence.KissatCongruenceExtractBinaries.cert,
        Arm64.Congruence.KissatCongruenceFindUnitsEquivs.cert,
        Arm64.Congruence.KissatCongruenceExtractAndClause.cert,
        Arm64.Congruence.KissatCongruenceExtractGates.cert,
        Arm64.Congruence.KissatCongruenceMatchAnd.cert,
        Arm64.Congruence.KissatCongruenceMatchXor.cert, Arm64.Congruence.cert.part6,
        Arm64.Congruence.KissatCongruenceEvalGate.cert,
        Arm64.Congruence.KissatCongruenceWorklistExtract.cert,
        Arm64.Congruence.KissatCongruenceWorklistMerge.cert, Arm64.Congruence.cert.part7,
        Arm64.Congruence.KissatCongruenceSortPairs.cert,
        Arm64.Congruence.KissatCongruenceForwardSubsume.cert, Arm64.Congruence.cert.part8,
        Arm64.Congruence.KissatCongruenceU64Sort.cert, Arm64.Congruence.cert.part9,
        Arm64.Congruence.KissatCongruenceCopyCondbin.cert,
        Arm64.Congruence.KissatCongruenceExtractCondeq.cert,
        Arm64.Congruence.KissatCongruenceMergeCondeq.cert,
        Arm64.Congruence.KissatCongruenceExtractItes.cert,
        Arm64.Congruence.KissatCongSaveClearBins.cert,
        Arm64.Congruence.KissatCongRestoreBins.cert, Arm64.Congruence.KissatCongruence.cert]) := by
  change
    [Oracle.Arm64.Congruence.hint_kissat_congruence_find] ++
    ([Oracle.Arm64.Congruence.hint_kissat_congruence_merge] ++
    ([Oracle.Arm64.Congruence.hint_kissat_congruence_mark_trail] ++
    ([Oracle.Arm64.Congruence.hint_kissat_congruence_unit_fold] ++
    ([Oracle.Arm64.Congruence.hint_kissat_congruence_enqueue_var] ++
    ([Oracle.Arm64.Congruence.hint_kissat_congruence_equiv_fold] ++
    ([Oracle.Arm64.Congruence.hint_kissat_congruence_eval_equiv] ++
    ([Oracle.Arm64.Congruence.hint_kissat_congruence_emit_xor] ++
    ([Oracle.Arm64.Congruence.hint_kissat_congruence_has_clause_k] ++
    ([Oracle.Arm64.Congruence.hint_kissat_congruence_emit_xor4] ++
    ([Oracle.Arm64.Congruence.hint_kissat_congruence_extract_xor_k] ++
    ([Oracle.Arm64.Congruence.hint_kissat_congruence_try_xor_ite] ++
    ([Oracle.Arm64.Congruence.hint_kissat_congruence_count_binaries] ++
    ([Oracle.Arm64.Congruence.hint_kissat_congruence_match_binary] ++
    ([Oracle.Arm64.Congruence.hint_kissat_congruence_sift_lex_pairs] ++
    ([Oracle.Arm64.Congruence.hint_kissat_congruence_sort_lex_pairs] ++
    ([Oracle.Arm64.Congruence.hint_kissat_congruence_extract_binaries] ++
    ([Oracle.Arm64.Congruence.hint_kissat_congruence_find_units_equivs] ++
    ([Oracle.Arm64.Congruence.hint_kissat_congruence_extract_and_clause] ++
    ([Oracle.Arm64.Congruence.hint_kissat_congruence_extract_gates] ++
    ([Oracle.Arm64.Congruence.hint_kissat_congruence_match_and] ++
    ([Oracle.Arm64.Congruence.hint_kissat_congruence_match_xor] ++
    ([Oracle.Arm64.Congruence.hint_kissat_congruence_ht_remove] ++
    ([Oracle.Arm64.Congruence.hint_kissat_congruence_eval_gate] ++
    ([Oracle.Arm64.Congruence.hint_kissat_congruence_worklist_extract] ++
    ([Oracle.Arm64.Congruence.hint_kissat_congruence_worklist_merge] ++
    ([Oracle.Arm64.Congruence.hint_kissat_congruence_sift_pairs] ++
    ([Oracle.Arm64.Congruence.hint_kissat_congruence_sort_pairs] ++
    ([Oracle.Arm64.Congruence.hint_kissat_congruence_forward_subsume] ++
    ([Oracle.Arm64.Congruence.hint_kissat_congruence_u64_sift] ++
    ([Oracle.Arm64.Congruence.hint_kissat_congruence_u64_sort] ++
    ([Oracle.Arm64.Congruence.hint_kissat_congruence_bsearch_u64] ++
    ([Oracle.Arm64.Congruence.hint_kissat_congruence_copy_condbin] ++
    ([Oracle.Arm64.Congruence.hint_kissat_congruence_extract_condeq] ++
    ([Oracle.Arm64.Congruence.hint_kissat_congruence_merge_condeq] ++
    ([Oracle.Arm64.Congruence.hint_kissat_congruence_extract_ites] ++
    ([Oracle.Arm64.Congruence.hint_kissat_cong_save_clear_bins] ++
    ([Oracle.Arm64.Congruence.hint_kissat_cong_restore_bins] ++
    [Oracle.Arm64.Congruence.hint_kissat_congruence]
    ))))))))))))))))))))))))))))))))))))) = _
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Congruence_0
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Congruence_1
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Congruence_2
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Congruence_3
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Congruence_4
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Congruence_5
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Congruence_6
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Congruence_7
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Congruence_8
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Congruence_9
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Congruence_10
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Congruence_11
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Congruence_12
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Congruence_13
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Congruence_14
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Congruence_15
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Congruence_16
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Congruence_17
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Congruence_18
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Congruence_19
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Congruence_20
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Congruence_21
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Congruence_22
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Congruence_23
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Congruence_24
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Congruence_25
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Congruence_26
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Congruence_27
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Congruence_28
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Congruence_29
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Congruence_30
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Congruence_31
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Congruence_32
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Congruence_33
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Congruence_34
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Congruence_35
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Congruence_36
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Congruence_37
  exact hints_singleton_eq (T := armTarget) h_Congruence_38

end LeanQbe.T.Arm64.KissatFidelityObjS3
