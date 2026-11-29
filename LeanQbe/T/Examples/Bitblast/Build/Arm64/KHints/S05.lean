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
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceForwardSubsume
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceCopyCondbin
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceExtractCondeq
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruenceExtractItes
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.KissatCongruence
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
    [Kissat.Build.Oracle.Arm64.Congruence.hint_kissat_congruence_forward_subsume] =
      chunksHints
        (Kissat.Build.Arm64.Congruence.KissatCongruenceForwardSubsume.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Congruence

private theorem h_s05_1 :
    [Kissat.Build.Oracle.Arm64.Congruence.hint_kissat_congruence_u64_sift,
      Kissat.Build.Oracle.Arm64.Congruence.hint_kissat_congruence_u64_sort,
      Kissat.Build.Oracle.Arm64.Congruence.hint_kissat_congruence_bsearch_u64] =
      chunksHints
        (Kissat.Build.Arm64.Congruence.cert.part6.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Congruence

private theorem h_s05_2 :
    [Kissat.Build.Oracle.Arm64.Congruence.hint_kissat_congruence_copy_condbin] =
      chunksHints
        (Kissat.Build.Arm64.Congruence.KissatCongruenceCopyCondbin.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Congruence

private theorem h_s05_3 :
    [Kissat.Build.Oracle.Arm64.Congruence.hint_kissat_congruence_extract_condeq] =
      chunksHints
        (Kissat.Build.Arm64.Congruence.KissatCongruenceExtractCondeq.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Congruence

private theorem h_s05_4 :
    [Kissat.Build.Oracle.Arm64.Congruence.hint_kissat_congruence_merge_condeq] =
      chunksHints
        (Kissat.Build.Arm64.Congruence.cert.part7.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Congruence

private theorem h_s05_5 :
    [Kissat.Build.Oracle.Arm64.Congruence.hint_kissat_congruence_extract_ites] =
      chunksHints
        (Kissat.Build.Arm64.Congruence.KissatCongruenceExtractItes.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Congruence

private theorem h_s05_6 :
    [Kissat.Build.Oracle.Arm64.Congruence.hint_kissat_congruence] =
      chunksHints
        (Kissat.Build.Arm64.Congruence.KissatCongruence.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Congruence

@[expose] def lhs : List armIsa.Hints :=
  [Kissat.Build.Oracle.Arm64.Congruence.hint_kissat_congruence_forward_subsume,
    Kissat.Build.Oracle.Arm64.Congruence.hint_kissat_congruence_u64_sift,
    Kissat.Build.Oracle.Arm64.Congruence.hint_kissat_congruence_u64_sort,
    Kissat.Build.Oracle.Arm64.Congruence.hint_kissat_congruence_bsearch_u64,
    Kissat.Build.Oracle.Arm64.Congruence.hint_kissat_congruence_copy_condbin,
    Kissat.Build.Oracle.Arm64.Congruence.hint_kissat_congruence_extract_condeq,
    Kissat.Build.Oracle.Arm64.Congruence.hint_kissat_congruence_merge_condeq,
    Kissat.Build.Oracle.Arm64.Congruence.hint_kissat_congruence_extract_ites,
    Kissat.Build.Oracle.Arm64.Congruence.hint_kissat_congruence]

theorem s05_eq :
    lhs =
      chunksHints (SegChunks.allChunks [
        Kissat.Build.Arm64.Congruence.KissatCongruenceForwardSubsume.cert,
        Kissat.Build.Arm64.Congruence.cert.part6,
        Kissat.Build.Arm64.Congruence.KissatCongruenceCopyCondbin.cert,
        Kissat.Build.Arm64.Congruence.KissatCongruenceExtractCondeq.cert,
        Kissat.Build.Arm64.Congruence.cert.part7,
        Kissat.Build.Arm64.Congruence.KissatCongruenceExtractItes.cert,
        Kissat.Build.Arm64.Congruence.KissatCongruence.cert]) := by
  change
      [Kissat.Build.Oracle.Arm64.Congruence.hint_kissat_congruence_forward_subsume] ++
      ([Kissat.Build.Oracle.Arm64.Congruence.hint_kissat_congruence_u64_sift,
      Kissat.Build.Oracle.Arm64.Congruence.hint_kissat_congruence_u64_sort,
      Kissat.Build.Oracle.Arm64.Congruence.hint_kissat_congruence_bsearch_u64] ++
      ([Kissat.Build.Oracle.Arm64.Congruence.hint_kissat_congruence_copy_condbin] ++
      ([Kissat.Build.Oracle.Arm64.Congruence.hint_kissat_congruence_extract_condeq] ++
      ([Kissat.Build.Oracle.Arm64.Congruence.hint_kissat_congruence_merge_condeq] ++
      ([Kissat.Build.Oracle.Arm64.Congruence.hint_kissat_congruence_extract_ites] ++
      [Kissat.Build.Oracle.Arm64.Congruence.hint_kissat_congruence]))))) = _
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
