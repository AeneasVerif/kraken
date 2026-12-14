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
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Congruence.KissatCongruenceExtractBinaries
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Congruence.KissatCongruenceFindUnitsEquivs
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Congruence.KissatCongruenceExtractAndClause
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Congruence.KissatCongruenceExtractGates
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Congruence.KissatCongruenceMatchAnd
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Congruence.KissatCongruenceMatchXor
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Congruence.KissatCongruenceHtRemove
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Congruence.KissatCongruenceEvalGate
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Congruence.KissatCongruenceWorklistExtract
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Congruence.KissatCongruenceWorklistMerge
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
import LeanQbe.T.MainChunkHints

/-!
# Kissat Hint-Equality Shard `S3` for `Amd64.KissatFidelityObj`
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.KissatFidelityObjS3

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.MainChunkHints
open LeanQbe.T.Examples.Kissat.Build
open LeanQbe.T.Examples.Kissat.Build.Amd64

private theorem h_Congruence_t3 :
    Oracle.Amd64.Congruence.hints.drop 38 =
      chunksHints (SegChunks.allChunks
      [Amd64.Congruence.KissatCongruence.cert]) := by
  refine hints_singleton_eq (T := x64Target) ?_; t_kernel_rfl

private theorem h_Congruence_t2 :
    Oracle.Amd64.Congruence.hints.drop 25 =
      chunksHints (SegChunks.allChunks
      [Amd64.Congruence.KissatCongruenceWorklistMerge.cert, Amd64.Congruence.cert.part6,
        Amd64.Congruence.KissatCongruenceForwardSubsume.cert, Amd64.Congruence.cert.part7,
        Amd64.Congruence.KissatCongruenceU64Sort.cert, Amd64.Congruence.cert.part8,
        Amd64.Congruence.KissatCongruenceCopyCondbin.cert,
        Amd64.Congruence.KissatCongruenceExtractCondeq.cert,
        Amd64.Congruence.KissatCongruenceMergeCondeq.cert,
        Amd64.Congruence.KissatCongruenceExtractItes.cert,
        Amd64.Congruence.KissatCongSaveClearBins.cert,
        Amd64.Congruence.KissatCongRestoreBins.cert, Amd64.Congruence.KissatCongruence.cert]) := by
  refine hints_drop_cons x64Target 25 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 26 2 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 28 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 29 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 30 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 31 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 32 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 33 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 34 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 35 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 36 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 37 1 ?_ ?_; t_kernel_rfl
  exact h_Congruence_t3

private theorem h_Congruence_t1 :
    Oracle.Amd64.Congruence.hints.drop 12 =
      chunksHints (SegChunks.allChunks
      [Amd64.Congruence.KissatCongruenceCountBinaries.cert,
        Amd64.Congruence.KissatCongruenceMatchBinary.cert, Amd64.Congruence.cert.part5,
        Amd64.Congruence.KissatCongruenceExtractBinaries.cert,
        Amd64.Congruence.KissatCongruenceFindUnitsEquivs.cert,
        Amd64.Congruence.KissatCongruenceExtractAndClause.cert,
        Amd64.Congruence.KissatCongruenceExtractGates.cert,
        Amd64.Congruence.KissatCongruenceMatchAnd.cert,
        Amd64.Congruence.KissatCongruenceMatchXor.cert,
        Amd64.Congruence.KissatCongruenceHtRemove.cert,
        Amd64.Congruence.KissatCongruenceEvalGate.cert,
        Amd64.Congruence.KissatCongruenceWorklistExtract.cert,
        Amd64.Congruence.KissatCongruenceWorklistMerge.cert, Amd64.Congruence.cert.part6,
        Amd64.Congruence.KissatCongruenceForwardSubsume.cert, Amd64.Congruence.cert.part7,
        Amd64.Congruence.KissatCongruenceU64Sort.cert, Amd64.Congruence.cert.part8,
        Amd64.Congruence.KissatCongruenceCopyCondbin.cert,
        Amd64.Congruence.KissatCongruenceExtractCondeq.cert,
        Amd64.Congruence.KissatCongruenceMergeCondeq.cert,
        Amd64.Congruence.KissatCongruenceExtractItes.cert,
        Amd64.Congruence.KissatCongSaveClearBins.cert,
        Amd64.Congruence.KissatCongRestoreBins.cert, Amd64.Congruence.KissatCongruence.cert]) := by
  refine hints_drop_cons x64Target 12 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 13 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 14 2 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 16 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 17 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 18 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 19 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 20 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 21 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 22 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 23 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 24 1 ?_ ?_; t_kernel_rfl
  exact h_Congruence_t2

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
        Amd64.Congruence.KissatCongruenceExtractBinaries.cert,
        Amd64.Congruence.KissatCongruenceFindUnitsEquivs.cert,
        Amd64.Congruence.KissatCongruenceExtractAndClause.cert,
        Amd64.Congruence.KissatCongruenceExtractGates.cert,
        Amd64.Congruence.KissatCongruenceMatchAnd.cert,
        Amd64.Congruence.KissatCongruenceMatchXor.cert,
        Amd64.Congruence.KissatCongruenceHtRemove.cert,
        Amd64.Congruence.KissatCongruenceEvalGate.cert,
        Amd64.Congruence.KissatCongruenceWorklistExtract.cert,
        Amd64.Congruence.KissatCongruenceWorklistMerge.cert, Amd64.Congruence.cert.part6,
        Amd64.Congruence.KissatCongruenceForwardSubsume.cert, Amd64.Congruence.cert.part7,
        Amd64.Congruence.KissatCongruenceU64Sort.cert, Amd64.Congruence.cert.part8,
        Amd64.Congruence.KissatCongruenceCopyCondbin.cert,
        Amd64.Congruence.KissatCongruenceExtractCondeq.cert,
        Amd64.Congruence.KissatCongruenceMergeCondeq.cert,
        Amd64.Congruence.KissatCongruenceExtractItes.cert,
        Amd64.Congruence.KissatCongSaveClearBins.cert,
        Amd64.Congruence.KissatCongRestoreBins.cert, Amd64.Congruence.KissatCongruence.cert]) := by
  refine hints_take_drop_cons x64Target 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 1 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 2 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 3 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 4 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 5 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 6 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 7 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 8 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 9 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 10 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 11 1 ?_ ?_; t_kernel_rfl
  exact h_Congruence_t1

end LeanQbe.T.Amd64.KissatFidelityObjS3
