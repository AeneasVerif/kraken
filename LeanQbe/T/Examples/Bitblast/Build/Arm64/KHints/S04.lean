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
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.FullCongFindUnitsEquivs
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.FullCongExtractAndClauseFid
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.FullCongExtractFromFid
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.FullCongEvalGate
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Congruence.FullCongWorklist
import LeanQbe.T.Examples.Bitblast.Build.CertHelpers
import LeanQbe.T.Examples.Bitblast.Build.CertElab

/-!
# Hint-Equality Shard `S04` for `Bitblast.Build.Arm64.KLinked`
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Build.Arm64.KHints.S04

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.Bitblast.Build.CertHelpers
open LeanQbe.T.Examples.Bitblast.Build.CertElab
open LeanQbe.T.Examples

private theorem h_s04_0 :
    [Kissat.Build.Oracle.Arm64.Congruence.hint_full_cong_find_units_equivs] =
      chunksHints
        (Kissat.Build.Arm64.Congruence.FullCongFindUnitsEquivs.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Congruence

private theorem h_s04_1 :
    [Kissat.Build.Oracle.Arm64.Congruence.hint_full_cong_extract_and_clause_fid] =
      chunksHints
        (Kissat.Build.Arm64.Congruence.FullCongExtractAndClauseFid.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Congruence

private theorem h_s04_2 :
    [Kissat.Build.Oracle.Arm64.Congruence.hint_full_cong_extract_from_fid] =
      chunksHints
        (Kissat.Build.Arm64.Congruence.FullCongExtractFromFid.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Congruence

private theorem h_s04_3 :
    [Kissat.Build.Oracle.Arm64.Congruence.hint_full_cong_and_match,
      Kissat.Build.Oracle.Arm64.Congruence.hint_full_cong_xor_match,
      Kissat.Build.Oracle.Arm64.Congruence.hint_full_cong_enq_var] =
      chunksHints
        (Kissat.Build.Arm64.Congruence.cert.part4.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Congruence

private theorem h_s04_4 :
    [Kissat.Build.Oracle.Arm64.Congruence.hint_full_cong_eval_gate] =
      chunksHints
        (Kissat.Build.Arm64.Congruence.FullCongEvalGate.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Congruence

private theorem h_s04_5 :
    [Kissat.Build.Oracle.Arm64.Congruence.hint_full_cong_worklist] =
      chunksHints
        (Kissat.Build.Arm64.Congruence.FullCongWorklist.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Congruence

private theorem h_s04_6 :
    [Kissat.Build.Oracle.Arm64.Congruence.hint_full_cong_sift_pairs_fid,
      Kissat.Build.Oracle.Arm64.Congruence.hint_full_cong_sort_pairs_fid] =
      chunksHints
        (Kissat.Build.Arm64.Congruence.cert.part5.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Congruence

@[expose] def lhs : List armIsa.Hints :=
  [Kissat.Build.Oracle.Arm64.Congruence.hint_full_cong_find_units_equivs,
    Kissat.Build.Oracle.Arm64.Congruence.hint_full_cong_extract_and_clause_fid,
    Kissat.Build.Oracle.Arm64.Congruence.hint_full_cong_extract_from_fid,
    Kissat.Build.Oracle.Arm64.Congruence.hint_full_cong_and_match,
    Kissat.Build.Oracle.Arm64.Congruence.hint_full_cong_xor_match,
    Kissat.Build.Oracle.Arm64.Congruence.hint_full_cong_enq_var,
    Kissat.Build.Oracle.Arm64.Congruence.hint_full_cong_eval_gate,
    Kissat.Build.Oracle.Arm64.Congruence.hint_full_cong_worklist,
    Kissat.Build.Oracle.Arm64.Congruence.hint_full_cong_sift_pairs_fid,
    Kissat.Build.Oracle.Arm64.Congruence.hint_full_cong_sort_pairs_fid]

theorem s04_eq :
    lhs =
      chunksHints (SegChunks.allChunks [
        Kissat.Build.Arm64.Congruence.FullCongFindUnitsEquivs.cert,
        Kissat.Build.Arm64.Congruence.FullCongExtractAndClauseFid.cert,
        Kissat.Build.Arm64.Congruence.FullCongExtractFromFid.cert,
        Kissat.Build.Arm64.Congruence.cert.part4,
        Kissat.Build.Arm64.Congruence.FullCongEvalGate.cert,
        Kissat.Build.Arm64.Congruence.FullCongWorklist.cert,
        Kissat.Build.Arm64.Congruence.cert.part5]) := by
  change
      [Kissat.Build.Oracle.Arm64.Congruence.hint_full_cong_find_units_equivs] ++
      ([Kissat.Build.Oracle.Arm64.Congruence.hint_full_cong_extract_and_clause_fid] ++
      ([Kissat.Build.Oracle.Arm64.Congruence.hint_full_cong_extract_from_fid] ++
      ([Kissat.Build.Oracle.Arm64.Congruence.hint_full_cong_and_match,
      Kissat.Build.Oracle.Arm64.Congruence.hint_full_cong_xor_match,
      Kissat.Build.Oracle.Arm64.Congruence.hint_full_cong_enq_var] ++
      ([Kissat.Build.Oracle.Arm64.Congruence.hint_full_cong_eval_gate] ++
      ([Kissat.Build.Oracle.Arm64.Congruence.hint_full_cong_worklist] ++
      [Kissat.Build.Oracle.Arm64.Congruence.hint_full_cong_sift_pairs_fid,
      Kissat.Build.Oracle.Arm64.Congruence.hint_full_cong_sort_pairs_fid]))))) = _
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_s04_0
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_s04_1
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_s04_2
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_s04_3
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_s04_4
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_s04_5
  exact hints_singleton_eq (T := armTarget) h_s04_6

end LeanQbe.T.Examples.Bitblast.Build.Arm64.KHints.S04
