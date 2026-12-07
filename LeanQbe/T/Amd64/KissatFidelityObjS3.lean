/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Congruence
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Congruence
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Congruence.KissatCongruenceMerge
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Congruence.KissatCongruenceUnitFold
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Congruence.KissatCongruenceEquivFold
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Congruence.KissatCongruenceEvalEquiv
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Congruence.KissatCongruenceHasClauseK
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Congruence.KissatCongruenceExtractXorK
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Congruence.KissatCongruenceTryXorIte
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Congruence.KissatCongruenceCountBinaries
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Congruence.KissatCongruenceMatchBinary
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Congruence.KissatCongruenceSortLexPairs
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Congruence.KissatCongruenceExtractBinaries
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Congruence.KissatCongruenceFindUnitsEquivs
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Congruence.KissatCongruenceExtractAndClause
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Congruence.KissatCongruenceExtractGates
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Congruence.KissatCongruenceMatchAnd
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Congruence.KissatCongruenceMatchXor
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Congruence.KissatCongruenceEvalGate
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Congruence.KissatCongruenceWorklistExtract
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Congruence.KissatCongruenceWorklistMerge
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Congruence.KissatCongruenceSortPairs
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Congruence.KissatCongruenceForwardSubsume
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Congruence.KissatCongruenceU64Sort
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Congruence.KissatCongruenceCopyCondbin
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Congruence.KissatCongruenceExtractCondeq
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Congruence.KissatCongruenceMergeCondeq
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Congruence.KissatCongruenceExtractItes
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Congruence.KissatCongSaveClearBins
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Congruence.KissatCongRestoreBins
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Congruence.KissatCongruence
import LeanQbe.T.FlatLemmas

/-!
# Kissat Hint-Equality Shard `S3` for `Amd64.KissatFidelityObj`
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.KissatFidelityObjS3

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.Kissat.Build
open LeanQbe.T.Examples.Kissat.Build.Amd64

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
    [Oracle.Amd64.Congruence.hint_kissat_congruence_find] =
      chunksHints Amd64.Congruence.cert.part0.chunks := by
  t_kernel_rfl

private theorem h_Congruence_1 :
    [Oracle.Amd64.Congruence.hint_kissat_congruence_merge] =
      chunksHints Amd64.Congruence.KissatCongruenceMerge.cert.chunks := by
  t_kernel_rfl

private theorem h_Congruence_2 :
    [Oracle.Amd64.Congruence.hint_kissat_congruence_mark_trail] =
      chunksHints Amd64.Congruence.cert.part1.chunks := by
  t_kernel_rfl

private theorem h_Congruence_3 :
    [Oracle.Amd64.Congruence.hint_kissat_congruence_unit_fold] =
      chunksHints Amd64.Congruence.KissatCongruenceUnitFold.cert.chunks := by
  t_kernel_rfl

private theorem h_Congruence_4 :
    [Oracle.Amd64.Congruence.hint_kissat_congruence_enqueue_var] =
      chunksHints Amd64.Congruence.cert.part2.chunks := by
  t_kernel_rfl

private theorem h_Congruence_5 :
    [Oracle.Amd64.Congruence.hint_kissat_congruence_equiv_fold] =
      chunksHints Amd64.Congruence.KissatCongruenceEquivFold.cert.chunks := by
  t_kernel_rfl

private theorem h_Congruence_6 :
    [Oracle.Amd64.Congruence.hint_kissat_congruence_eval_equiv] =
      chunksHints Amd64.Congruence.KissatCongruenceEvalEquiv.cert.chunks := by
  t_kernel_rfl

private theorem h_Congruence_7 :
    [Oracle.Amd64.Congruence.hint_kissat_congruence_emit_xor] =
      chunksHints Amd64.Congruence.cert.part3.chunks := by
  t_kernel_rfl

private theorem h_Congruence_8 :
    [Oracle.Amd64.Congruence.hint_kissat_congruence_has_clause_k] =
      chunksHints Amd64.Congruence.KissatCongruenceHasClauseK.cert.chunks := by
  t_kernel_rfl

private theorem h_Congruence_9 :
    [Oracle.Amd64.Congruence.hint_kissat_congruence_emit_xor4] =
      chunksHints Amd64.Congruence.cert.part4.chunks := by
  t_kernel_rfl

private theorem h_Congruence_10 :
    [Oracle.Amd64.Congruence.hint_kissat_congruence_extract_xor_k] =
      chunksHints Amd64.Congruence.KissatCongruenceExtractXorK.cert.chunks := by
  t_kernel_rfl

private theorem h_Congruence_11 :
    [Oracle.Amd64.Congruence.hint_kissat_congruence_try_xor_ite] =
      chunksHints Amd64.Congruence.KissatCongruenceTryXorIte.cert.chunks := by
  t_kernel_rfl

private theorem h_Congruence_12 :
    [Oracle.Amd64.Congruence.hint_kissat_congruence_count_binaries] =
      chunksHints Amd64.Congruence.KissatCongruenceCountBinaries.cert.chunks := by
  t_kernel_rfl

private theorem h_Congruence_13 :
    [Oracle.Amd64.Congruence.hint_kissat_congruence_match_binary] =
      chunksHints Amd64.Congruence.KissatCongruenceMatchBinary.cert.chunks := by
  t_kernel_rfl

private theorem h_Congruence_14 :
    [Oracle.Amd64.Congruence.hint_kissat_congruence_sift_lex_pairs] =
      chunksHints Amd64.Congruence.cert.part5.chunks := by
  t_kernel_rfl

private theorem h_Congruence_15 :
    [Oracle.Amd64.Congruence.hint_kissat_congruence_sort_lex_pairs] =
      chunksHints Amd64.Congruence.KissatCongruenceSortLexPairs.cert.chunks := by
  t_kernel_rfl

private theorem h_Congruence_16 :
    [Oracle.Amd64.Congruence.hint_kissat_congruence_extract_binaries] =
      chunksHints Amd64.Congruence.KissatCongruenceExtractBinaries.cert.chunks := by
  t_kernel_rfl

private theorem h_Congruence_17 :
    [Oracle.Amd64.Congruence.hint_kissat_congruence_find_units_equivs] =
      chunksHints Amd64.Congruence.KissatCongruenceFindUnitsEquivs.cert.chunks := by
  t_kernel_rfl

private theorem h_Congruence_18 :
    [Oracle.Amd64.Congruence.hint_kissat_congruence_extract_and_clause] =
      chunksHints Amd64.Congruence.KissatCongruenceExtractAndClause.cert.chunks := by
  t_kernel_rfl

private theorem h_Congruence_19 :
    [Oracle.Amd64.Congruence.hint_kissat_congruence_extract_gates] =
      chunksHints Amd64.Congruence.KissatCongruenceExtractGates.cert.chunks := by
  t_kernel_rfl

private theorem h_Congruence_20 :
    [Oracle.Amd64.Congruence.hint_kissat_congruence_match_and] =
      chunksHints Amd64.Congruence.KissatCongruenceMatchAnd.cert.chunks := by
  t_kernel_rfl

private theorem h_Congruence_21 :
    [Oracle.Amd64.Congruence.hint_kissat_congruence_match_xor] =
      chunksHints Amd64.Congruence.KissatCongruenceMatchXor.cert.chunks := by
  t_kernel_rfl

private theorem h_Congruence_22 :
    [Oracle.Amd64.Congruence.hint_kissat_congruence_ht_remove] =
      chunksHints Amd64.Congruence.cert.part6.chunks := by
  t_kernel_rfl

private theorem h_Congruence_23 :
    [Oracle.Amd64.Congruence.hint_kissat_congruence_eval_gate] =
      chunksHints Amd64.Congruence.KissatCongruenceEvalGate.cert.chunks := by
  t_kernel_rfl

private theorem h_Congruence_24 :
    [Oracle.Amd64.Congruence.hint_kissat_congruence_worklist_extract] =
      chunksHints Amd64.Congruence.KissatCongruenceWorklistExtract.cert.chunks := by
  t_kernel_rfl

private theorem h_Congruence_25 :
    [Oracle.Amd64.Congruence.hint_kissat_congruence_worklist_merge] =
      chunksHints Amd64.Congruence.KissatCongruenceWorklistMerge.cert.chunks := by
  t_kernel_rfl

private theorem h_Congruence_26 :
    [Oracle.Amd64.Congruence.hint_kissat_congruence_sift_pairs] =
      chunksHints Amd64.Congruence.cert.part7.chunks := by
  t_kernel_rfl

private theorem h_Congruence_27 :
    [Oracle.Amd64.Congruence.hint_kissat_congruence_sort_pairs] =
      chunksHints Amd64.Congruence.KissatCongruenceSortPairs.cert.chunks := by
  t_kernel_rfl

private theorem h_Congruence_28 :
    [Oracle.Amd64.Congruence.hint_kissat_congruence_forward_subsume] =
      chunksHints Amd64.Congruence.KissatCongruenceForwardSubsume.cert.chunks := by
  t_kernel_rfl

private theorem h_Congruence_29 :
    [Oracle.Amd64.Congruence.hint_kissat_congruence_u64_sift] =
      chunksHints Amd64.Congruence.cert.part8.chunks := by
  t_kernel_rfl

private theorem h_Congruence_30 :
    [Oracle.Amd64.Congruence.hint_kissat_congruence_u64_sort] =
      chunksHints Amd64.Congruence.KissatCongruenceU64Sort.cert.chunks := by
  t_kernel_rfl

private theorem h_Congruence_31 :
    [Oracle.Amd64.Congruence.hint_kissat_congruence_bsearch_u64] =
      chunksHints Amd64.Congruence.cert.part9.chunks := by
  t_kernel_rfl

private theorem h_Congruence_32 :
    [Oracle.Amd64.Congruence.hint_kissat_congruence_copy_condbin] =
      chunksHints Amd64.Congruence.KissatCongruenceCopyCondbin.cert.chunks := by
  t_kernel_rfl

private theorem h_Congruence_33 :
    [Oracle.Amd64.Congruence.hint_kissat_congruence_extract_condeq] =
      chunksHints Amd64.Congruence.KissatCongruenceExtractCondeq.cert.chunks := by
  t_kernel_rfl

private theorem h_Congruence_34 :
    [Oracle.Amd64.Congruence.hint_kissat_congruence_merge_condeq] =
      chunksHints Amd64.Congruence.KissatCongruenceMergeCondeq.cert.chunks := by
  t_kernel_rfl

private theorem h_Congruence_35 :
    [Oracle.Amd64.Congruence.hint_kissat_congruence_extract_ites] =
      chunksHints Amd64.Congruence.KissatCongruenceExtractItes.cert.chunks := by
  t_kernel_rfl

private theorem h_Congruence_36 :
    [Oracle.Amd64.Congruence.hint_kissat_cong_save_clear_bins] =
      chunksHints Amd64.Congruence.KissatCongSaveClearBins.cert.chunks := by
  t_kernel_rfl

private theorem h_Congruence_37 :
    [Oracle.Amd64.Congruence.hint_kissat_cong_restore_bins] =
      chunksHints Amd64.Congruence.KissatCongRestoreBins.cert.chunks := by
  t_kernel_rfl

private theorem h_Congruence_38 :
    [Oracle.Amd64.Congruence.hint_kissat_congruence] =
      chunksHints Amd64.Congruence.KissatCongruence.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Congruence :
    Oracle.Amd64.Congruence.hints =
      chunksHints (SegChunks.allChunks
      [Amd64.Congruence.cert.part0, Amd64.Congruence.KissatCongruenceMerge.cert,
        Amd64.Congruence.cert.part1, Amd64.Congruence.KissatCongruenceUnitFold.cert,
        Amd64.Congruence.cert.part2, Amd64.Congruence.KissatCongruenceEquivFold.cert,
        Amd64.Congruence.KissatCongruenceEvalEquiv.cert, Amd64.Congruence.cert.part3,
        Amd64.Congruence.KissatCongruenceHasClauseK.cert, Amd64.Congruence.cert.part4,
        Amd64.Congruence.KissatCongruenceExtractXorK.cert,
        Amd64.Congruence.KissatCongruenceTryXorIte.cert,
        Amd64.Congruence.KissatCongruenceCountBinaries.cert,
        Amd64.Congruence.KissatCongruenceMatchBinary.cert, Amd64.Congruence.cert.part5,
        Amd64.Congruence.KissatCongruenceSortLexPairs.cert,
        Amd64.Congruence.KissatCongruenceExtractBinaries.cert,
        Amd64.Congruence.KissatCongruenceFindUnitsEquivs.cert,
        Amd64.Congruence.KissatCongruenceExtractAndClause.cert,
        Amd64.Congruence.KissatCongruenceExtractGates.cert,
        Amd64.Congruence.KissatCongruenceMatchAnd.cert,
        Amd64.Congruence.KissatCongruenceMatchXor.cert, Amd64.Congruence.cert.part6,
        Amd64.Congruence.KissatCongruenceEvalGate.cert,
        Amd64.Congruence.KissatCongruenceWorklistExtract.cert,
        Amd64.Congruence.KissatCongruenceWorklistMerge.cert, Amd64.Congruence.cert.part7,
        Amd64.Congruence.KissatCongruenceSortPairs.cert,
        Amd64.Congruence.KissatCongruenceForwardSubsume.cert, Amd64.Congruence.cert.part8,
        Amd64.Congruence.KissatCongruenceU64Sort.cert, Amd64.Congruence.cert.part9,
        Amd64.Congruence.KissatCongruenceCopyCondbin.cert,
        Amd64.Congruence.KissatCongruenceExtractCondeq.cert,
        Amd64.Congruence.KissatCongruenceMergeCondeq.cert,
        Amd64.Congruence.KissatCongruenceExtractItes.cert,
        Amd64.Congruence.KissatCongSaveClearBins.cert,
        Amd64.Congruence.KissatCongRestoreBins.cert, Amd64.Congruence.KissatCongruence.cert]) := by
  change
    [Oracle.Amd64.Congruence.hint_kissat_congruence_find] ++
    ([Oracle.Amd64.Congruence.hint_kissat_congruence_merge] ++
    ([Oracle.Amd64.Congruence.hint_kissat_congruence_mark_trail] ++
    ([Oracle.Amd64.Congruence.hint_kissat_congruence_unit_fold] ++
    ([Oracle.Amd64.Congruence.hint_kissat_congruence_enqueue_var] ++
    ([Oracle.Amd64.Congruence.hint_kissat_congruence_equiv_fold] ++
    ([Oracle.Amd64.Congruence.hint_kissat_congruence_eval_equiv] ++
    ([Oracle.Amd64.Congruence.hint_kissat_congruence_emit_xor] ++
    ([Oracle.Amd64.Congruence.hint_kissat_congruence_has_clause_k] ++
    ([Oracle.Amd64.Congruence.hint_kissat_congruence_emit_xor4] ++
    ([Oracle.Amd64.Congruence.hint_kissat_congruence_extract_xor_k] ++
    ([Oracle.Amd64.Congruence.hint_kissat_congruence_try_xor_ite] ++
    ([Oracle.Amd64.Congruence.hint_kissat_congruence_count_binaries] ++
    ([Oracle.Amd64.Congruence.hint_kissat_congruence_match_binary] ++
    ([Oracle.Amd64.Congruence.hint_kissat_congruence_sift_lex_pairs] ++
    ([Oracle.Amd64.Congruence.hint_kissat_congruence_sort_lex_pairs] ++
    ([Oracle.Amd64.Congruence.hint_kissat_congruence_extract_binaries] ++
    ([Oracle.Amd64.Congruence.hint_kissat_congruence_find_units_equivs] ++
    ([Oracle.Amd64.Congruence.hint_kissat_congruence_extract_and_clause] ++
    ([Oracle.Amd64.Congruence.hint_kissat_congruence_extract_gates] ++
    ([Oracle.Amd64.Congruence.hint_kissat_congruence_match_and] ++
    ([Oracle.Amd64.Congruence.hint_kissat_congruence_match_xor] ++
    ([Oracle.Amd64.Congruence.hint_kissat_congruence_ht_remove] ++
    ([Oracle.Amd64.Congruence.hint_kissat_congruence_eval_gate] ++
    ([Oracle.Amd64.Congruence.hint_kissat_congruence_worklist_extract] ++
    ([Oracle.Amd64.Congruence.hint_kissat_congruence_worklist_merge] ++
    ([Oracle.Amd64.Congruence.hint_kissat_congruence_sift_pairs] ++
    ([Oracle.Amd64.Congruence.hint_kissat_congruence_sort_pairs] ++
    ([Oracle.Amd64.Congruence.hint_kissat_congruence_forward_subsume] ++
    ([Oracle.Amd64.Congruence.hint_kissat_congruence_u64_sift] ++
    ([Oracle.Amd64.Congruence.hint_kissat_congruence_u64_sort] ++
    ([Oracle.Amd64.Congruence.hint_kissat_congruence_bsearch_u64] ++
    ([Oracle.Amd64.Congruence.hint_kissat_congruence_copy_condbin] ++
    ([Oracle.Amd64.Congruence.hint_kissat_congruence_extract_condeq] ++
    ([Oracle.Amd64.Congruence.hint_kissat_congruence_merge_condeq] ++
    ([Oracle.Amd64.Congruence.hint_kissat_congruence_extract_ites] ++
    ([Oracle.Amd64.Congruence.hint_kissat_cong_save_clear_bins] ++
    ([Oracle.Amd64.Congruence.hint_kissat_cong_restore_bins] ++
    [Oracle.Amd64.Congruence.hint_kissat_congruence]
    ))))))))))))))))))))))))))))))))))))) = _
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Congruence_0
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Congruence_1
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Congruence_2
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Congruence_3
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Congruence_4
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Congruence_5
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Congruence_6
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Congruence_7
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Congruence_8
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Congruence_9
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Congruence_10
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Congruence_11
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Congruence_12
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Congruence_13
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Congruence_14
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Congruence_15
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Congruence_16
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Congruence_17
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Congruence_18
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Congruence_19
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Congruence_20
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Congruence_21
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Congruence_22
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Congruence_23
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Congruence_24
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Congruence_25
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Congruence_26
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Congruence_27
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Congruence_28
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Congruence_29
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Congruence_30
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Congruence_31
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Congruence_32
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Congruence_33
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Congruence_34
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Congruence_35
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Congruence_36
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Congruence_37
  exact hints_singleton_eq (T := x64Target) h_Congruence_38

end LeanQbe.T.Amd64.KissatFidelityObjS3
