/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Congruence
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.FullCongFwdSubsume
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.FullCongCopyCondbinM7
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.FullCongExtractCondeqM7
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.FullCongExtractIteAllM7
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.FullCongruenceDense
import LeanQbe.T.Examples.Bitblast.Build.CertHelpers
import LeanQbe.T.Examples.Bitblast.Build.CertElab

/-!
# Hint-Equality Shard `S05` for `Bitblast.Build.Arm64.KLinked`
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Build.Arm64.KHints.S05

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.Bitblast.Build.CertHelpers
open LeanQbe.T.Examples.Bitblast.Build.CertElab
open LeanQbe.T.Examples

private theorem h_s05_0 :
    [Kissat.Build.Oracle.Arm64.Congruence.hint_full_cong_fwd_subsume] =
      chunksHints
        (Kissat.Build.Arm64.Congruence.FullCongFwdSubsume.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Congruence

private theorem h_s05_1 :
    [Kissat.Build.Oracle.Arm64.Congruence.hint_full_cong_u64_sift_m7,
      Kissat.Build.Oracle.Arm64.Congruence.hint_full_cong_u64_sort_m7,
      Kissat.Build.Oracle.Arm64.Congruence.hint_full_cong_bsearch_u64_m7] =
      chunksHints
        (Kissat.Build.Arm64.Congruence.cert.part6.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Congruence

private theorem h_s05_2 :
    [Kissat.Build.Oracle.Arm64.Congruence.hint_full_cong_copy_condbin_m7] =
      chunksHints
        (Kissat.Build.Arm64.Congruence.FullCongCopyCondbinM7.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Congruence

private theorem h_s05_3 :
    [Kissat.Build.Oracle.Arm64.Congruence.hint_full_cong_extract_condeq_m7] =
      chunksHints
        (Kissat.Build.Arm64.Congruence.FullCongExtractCondeqM7.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Congruence

private theorem h_s05_4 :
    [Kissat.Build.Oracle.Arm64.Congruence.hint_full_cong_merge_condeq_m7] =
      chunksHints
        (Kissat.Build.Arm64.Congruence.cert.part7.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Congruence

private theorem h_s05_5 :
    [Kissat.Build.Oracle.Arm64.Congruence.hint_full_cong_extract_ite_all_m7] =
      chunksHints
        (Kissat.Build.Arm64.Congruence.FullCongExtractIteAllM7.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Congruence

private theorem h_s05_6 :
    [Kissat.Build.Oracle.Arm64.Congruence.hint_full_congruence_dense] =
      chunksHints
        (Kissat.Build.Arm64.Congruence.FullCongruenceDense.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Congruence

@[expose] def lhs : List armIsa.Hints :=
  [Kissat.Build.Oracle.Arm64.Congruence.hint_full_cong_fwd_subsume,
    Kissat.Build.Oracle.Arm64.Congruence.hint_full_cong_u64_sift_m7,
    Kissat.Build.Oracle.Arm64.Congruence.hint_full_cong_u64_sort_m7,
    Kissat.Build.Oracle.Arm64.Congruence.hint_full_cong_bsearch_u64_m7,
    Kissat.Build.Oracle.Arm64.Congruence.hint_full_cong_copy_condbin_m7,
    Kissat.Build.Oracle.Arm64.Congruence.hint_full_cong_extract_condeq_m7,
    Kissat.Build.Oracle.Arm64.Congruence.hint_full_cong_merge_condeq_m7,
    Kissat.Build.Oracle.Arm64.Congruence.hint_full_cong_extract_ite_all_m7,
    Kissat.Build.Oracle.Arm64.Congruence.hint_full_congruence_dense]

theorem s05_eq :
    lhs =
      chunksHints (SegChunks.allChunks [
        Kissat.Build.Arm64.Congruence.FullCongFwdSubsume.cert,
        Kissat.Build.Arm64.Congruence.cert.part6,
        Kissat.Build.Arm64.Congruence.FullCongCopyCondbinM7.cert,
        Kissat.Build.Arm64.Congruence.FullCongExtractCondeqM7.cert,
        Kissat.Build.Arm64.Congruence.cert.part7,
        Kissat.Build.Arm64.Congruence.FullCongExtractIteAllM7.cert,
        Kissat.Build.Arm64.Congruence.FullCongruenceDense.cert]) := by
  change
      [Kissat.Build.Oracle.Arm64.Congruence.hint_full_cong_fwd_subsume] ++
      ([Kissat.Build.Oracle.Arm64.Congruence.hint_full_cong_u64_sift_m7,
      Kissat.Build.Oracle.Arm64.Congruence.hint_full_cong_u64_sort_m7,
      Kissat.Build.Oracle.Arm64.Congruence.hint_full_cong_bsearch_u64_m7] ++
      ([Kissat.Build.Oracle.Arm64.Congruence.hint_full_cong_copy_condbin_m7] ++
      ([Kissat.Build.Oracle.Arm64.Congruence.hint_full_cong_extract_condeq_m7] ++
      ([Kissat.Build.Oracle.Arm64.Congruence.hint_full_cong_merge_condeq_m7] ++
      ([Kissat.Build.Oracle.Arm64.Congruence.hint_full_cong_extract_ite_all_m7] ++
      [Kissat.Build.Oracle.Arm64.Congruence.hint_full_congruence_dense]))))) = _
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_s05_0
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_s05_1
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_s05_2
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_s05_3
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_s05_4
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_s05_5
  exact hints_singleton_eq (T := armTarget) h_s05_6

end LeanQbe.T.Examples.Bitblast.Build.Arm64.KHints.S05
