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
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceExtractBinaries
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceFindUnitsEquivs
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceExtractAndClause
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceExtractGates
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceMatchAnd
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceMatchXor
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceHtRemove
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceEvalGate
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceWorklistExtract
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceWorklistMerge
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
import LeanQbe.T.MainChunkHints

/-!
# Kissat Hint-Equality Shard `S3` for `Arm64.KissatFidelityObj`
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.KissatFidelityObjS3

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.MainChunkHints
open LeanQbe.T.Examples.Kissat.Build
open LeanQbe.T.Examples.Kissat.Build.Arm64

private theorem h_Congruence_t3 :
    Oracle.Arm64.Congruence.hints.drop 38 =
      chunksHints (SegChunks.allChunks
      [Arm64.Congruence.KissatCongruence.cert]) := by
  refine hints_singleton_eq (T := armTarget) ?_; t_kernel_rfl

private theorem h_Congruence_t2 :
    Oracle.Arm64.Congruence.hints.drop 25 =
      chunksHints (SegChunks.allChunks
      [Arm64.Congruence.KissatCongruenceWorklistMerge.cert, Arm64.Congruence.cert.part6,
        Arm64.Congruence.KissatCongruenceForwardSubsume.cert, Arm64.Congruence.cert.part7,
        Arm64.Congruence.KissatCongruenceU64Sort.cert, Arm64.Congruence.cert.part8,
        Arm64.Congruence.KissatCongruenceCopyCondbin.cert,
        Arm64.Congruence.KissatCongruenceExtractCondeq.cert,
        Arm64.Congruence.KissatCongruenceMergeCondeq.cert,
        Arm64.Congruence.KissatCongruenceExtractItes.cert,
        Arm64.Congruence.KissatCongSaveClearBins.cert,
        Arm64.Congruence.KissatCongRestoreBins.cert, Arm64.Congruence.KissatCongruence.cert]) := by
  refine hints_drop_cons armTarget 25 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 26 2 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 28 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 29 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 30 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 31 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 32 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 33 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 34 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 35 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 36 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 37 1 ?_ ?_; t_kernel_rfl
  exact h_Congruence_t3

private theorem h_Congruence_t1 :
    Oracle.Arm64.Congruence.hints.drop 12 =
      chunksHints (SegChunks.allChunks
      [Arm64.Congruence.KissatCongruenceCountBinaries.cert,
        Arm64.Congruence.KissatCongruenceMatchBinary.cert, Arm64.Congruence.cert.part5,
        Arm64.Congruence.KissatCongruenceExtractBinaries.cert,
        Arm64.Congruence.KissatCongruenceFindUnitsEquivs.cert,
        Arm64.Congruence.KissatCongruenceExtractAndClause.cert,
        Arm64.Congruence.KissatCongruenceExtractGates.cert,
        Arm64.Congruence.KissatCongruenceMatchAnd.cert,
        Arm64.Congruence.KissatCongruenceMatchXor.cert,
        Arm64.Congruence.KissatCongruenceHtRemove.cert,
        Arm64.Congruence.KissatCongruenceEvalGate.cert,
        Arm64.Congruence.KissatCongruenceWorklistExtract.cert,
        Arm64.Congruence.KissatCongruenceWorklistMerge.cert, Arm64.Congruence.cert.part6,
        Arm64.Congruence.KissatCongruenceForwardSubsume.cert, Arm64.Congruence.cert.part7,
        Arm64.Congruence.KissatCongruenceU64Sort.cert, Arm64.Congruence.cert.part8,
        Arm64.Congruence.KissatCongruenceCopyCondbin.cert,
        Arm64.Congruence.KissatCongruenceExtractCondeq.cert,
        Arm64.Congruence.KissatCongruenceMergeCondeq.cert,
        Arm64.Congruence.KissatCongruenceExtractItes.cert,
        Arm64.Congruence.KissatCongSaveClearBins.cert,
        Arm64.Congruence.KissatCongRestoreBins.cert, Arm64.Congruence.KissatCongruence.cert]) := by
  refine hints_drop_cons armTarget 12 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 13 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 14 2 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 16 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 17 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 18 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 19 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 20 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 21 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 22 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 23 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 24 1 ?_ ?_; t_kernel_rfl
  exact h_Congruence_t2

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
        Arm64.Congruence.KissatCongruenceExtractBinaries.cert,
        Arm64.Congruence.KissatCongruenceFindUnitsEquivs.cert,
        Arm64.Congruence.KissatCongruenceExtractAndClause.cert,
        Arm64.Congruence.KissatCongruenceExtractGates.cert,
        Arm64.Congruence.KissatCongruenceMatchAnd.cert,
        Arm64.Congruence.KissatCongruenceMatchXor.cert,
        Arm64.Congruence.KissatCongruenceHtRemove.cert,
        Arm64.Congruence.KissatCongruenceEvalGate.cert,
        Arm64.Congruence.KissatCongruenceWorklistExtract.cert,
        Arm64.Congruence.KissatCongruenceWorklistMerge.cert, Arm64.Congruence.cert.part6,
        Arm64.Congruence.KissatCongruenceForwardSubsume.cert, Arm64.Congruence.cert.part7,
        Arm64.Congruence.KissatCongruenceU64Sort.cert, Arm64.Congruence.cert.part8,
        Arm64.Congruence.KissatCongruenceCopyCondbin.cert,
        Arm64.Congruence.KissatCongruenceExtractCondeq.cert,
        Arm64.Congruence.KissatCongruenceMergeCondeq.cert,
        Arm64.Congruence.KissatCongruenceExtractItes.cert,
        Arm64.Congruence.KissatCongSaveClearBins.cert,
        Arm64.Congruence.KissatCongRestoreBins.cert, Arm64.Congruence.KissatCongruence.cert]) := by
  refine hints_take_drop_cons armTarget 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 1 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 2 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 3 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 4 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 5 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 6 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 7 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 8 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 9 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 10 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 11 1 ?_ ?_; t_kernel_rfl
  exact h_Congruence_t1

end LeanQbe.T.Arm64.KissatFidelityObjS3
