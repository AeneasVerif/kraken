/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Congruence
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Congruence
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Congruence.KissatCongruenceEquivFold
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Congruence.KissatCongruenceHasClauseK
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Congruence.KissatCongruenceExtractXorK
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Congruence.KissatCongruenceExtractBinaries
import LeanQbe.T.Examples.Bitblast.Build.CertHelpers
import LeanQbe.T.Examples.Bitblast.Build.CertElab

/-!
# Hint-Equality Shard `S03` for `Bitblast.Build.Amd64.KLinked`
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Build.Amd64.KHints.S03

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.Bitblast.Build.CertHelpers
open LeanQbe.T.Examples.Bitblast.Build.CertElab
open LeanQbe.T.Examples

private theorem h_s03_0 :
    [Kissat.Build.Oracle.Amd64.Congruence.hint_kissat_congruence_find,
      Kissat.Build.Oracle.Amd64.Congruence.hint_kissat_congruence_merge,
      Kissat.Build.Oracle.Amd64.Congruence.hint_kissat_congruence_mark_trail,
      Kissat.Build.Oracle.Amd64.Congruence.hint_kissat_congruence_unit_fold] =
      chunksHints
        (Kissat.Build.Amd64.Congruence.cert.part0.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Congruence

private theorem h_s03_1 :
    [Kissat.Build.Oracle.Amd64.Congruence.hint_kissat_congruence_equiv_fold] =
      chunksHints
        (Kissat.Build.Amd64.Congruence.KissatCongruenceEquivFold.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Congruence

private theorem h_s03_2 :
    [Kissat.Build.Oracle.Amd64.Congruence.hint_kissat_congruence_emit_xor] =
      chunksHints
        (Kissat.Build.Amd64.Congruence.cert.part1.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Congruence

private theorem h_s03_3 :
    [Kissat.Build.Oracle.Amd64.Congruence.hint_kissat_congruence_has_clause_k] =
      chunksHints
        (Kissat.Build.Amd64.Congruence.KissatCongruenceHasClauseK.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Congruence

private theorem h_s03_4 :
    [Kissat.Build.Oracle.Amd64.Congruence.hint_kissat_congruence_emit_xor4] =
      chunksHints
        (Kissat.Build.Amd64.Congruence.cert.part2.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Congruence

private theorem h_s03_5 :
    [Kissat.Build.Oracle.Amd64.Congruence.hint_kissat_congruence_extract_xor_k] =
      chunksHints
        (Kissat.Build.Amd64.Congruence.KissatCongruenceExtractXorK.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Congruence

private theorem h_s03_6 :
    [Kissat.Build.Oracle.Amd64.Congruence.hint_kissat_congruence_try_xor_ite,
      Kissat.Build.Oracle.Amd64.Congruence.hint_kissat_congruence_count_binaries,
      Kissat.Build.Oracle.Amd64.Congruence.hint_kissat_congruence_match_binary] =
      chunksHints
        (Kissat.Build.Amd64.Congruence.cert.part3.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Congruence

private theorem h_s03_7 :
    [Kissat.Build.Oracle.Amd64.Congruence.hint_kissat_congruence_extract_binaries] =
      chunksHints
        (Kissat.Build.Amd64.Congruence.KissatCongruenceExtractBinaries.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Congruence

@[expose] def lhs : List x64Isa.Hints :=
  [Kissat.Build.Oracle.Amd64.Congruence.hint_kissat_congruence_find,
    Kissat.Build.Oracle.Amd64.Congruence.hint_kissat_congruence_merge,
    Kissat.Build.Oracle.Amd64.Congruence.hint_kissat_congruence_mark_trail,
    Kissat.Build.Oracle.Amd64.Congruence.hint_kissat_congruence_unit_fold,
    Kissat.Build.Oracle.Amd64.Congruence.hint_kissat_congruence_equiv_fold,
    Kissat.Build.Oracle.Amd64.Congruence.hint_kissat_congruence_emit_xor,
    Kissat.Build.Oracle.Amd64.Congruence.hint_kissat_congruence_has_clause_k,
    Kissat.Build.Oracle.Amd64.Congruence.hint_kissat_congruence_emit_xor4,
    Kissat.Build.Oracle.Amd64.Congruence.hint_kissat_congruence_extract_xor_k,
    Kissat.Build.Oracle.Amd64.Congruence.hint_kissat_congruence_try_xor_ite,
    Kissat.Build.Oracle.Amd64.Congruence.hint_kissat_congruence_count_binaries,
    Kissat.Build.Oracle.Amd64.Congruence.hint_kissat_congruence_match_binary,
    Kissat.Build.Oracle.Amd64.Congruence.hint_kissat_congruence_extract_binaries]

theorem s03_eq :
    lhs =
      chunksHints (SegChunks.allChunks [Kissat.Build.Amd64.Congruence.cert.part0,
        Kissat.Build.Amd64.Congruence.KissatCongruenceEquivFold.cert,
        Kissat.Build.Amd64.Congruence.cert.part1,
        Kissat.Build.Amd64.Congruence.KissatCongruenceHasClauseK.cert,
        Kissat.Build.Amd64.Congruence.cert.part2,
        Kissat.Build.Amd64.Congruence.KissatCongruenceExtractXorK.cert,
        Kissat.Build.Amd64.Congruence.cert.part3,
        Kissat.Build.Amd64.Congruence.KissatCongruenceExtractBinaries.cert]) := by
  change
      [Kissat.Build.Oracle.Amd64.Congruence.hint_kissat_congruence_find,
      Kissat.Build.Oracle.Amd64.Congruence.hint_kissat_congruence_merge,
      Kissat.Build.Oracle.Amd64.Congruence.hint_kissat_congruence_mark_trail,
      Kissat.Build.Oracle.Amd64.Congruence.hint_kissat_congruence_unit_fold] ++
      ([Kissat.Build.Oracle.Amd64.Congruence.hint_kissat_congruence_equiv_fold] ++
      ([Kissat.Build.Oracle.Amd64.Congruence.hint_kissat_congruence_emit_xor] ++
      ([Kissat.Build.Oracle.Amd64.Congruence.hint_kissat_congruence_has_clause_k] ++
      ([Kissat.Build.Oracle.Amd64.Congruence.hint_kissat_congruence_emit_xor4] ++
      ([Kissat.Build.Oracle.Amd64.Congruence.hint_kissat_congruence_extract_xor_k] ++
      ([Kissat.Build.Oracle.Amd64.Congruence.hint_kissat_congruence_try_xor_ite,
      Kissat.Build.Oracle.Amd64.Congruence.hint_kissat_congruence_count_binaries,
      Kissat.Build.Oracle.Amd64.Congruence.hint_kissat_congruence_match_binary] ++
      [Kissat.Build.Oracle.Amd64.Congruence.hint_kissat_congruence_extract_binaries])))))) = _
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_s03_0
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_s03_1
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_s03_2
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_s03_3
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_s03_4
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_s03_5
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_s03_6
  exact hints_singleton_eq (T := x64Target) h_s03_7

end LeanQbe.T.Examples.Bitblast.Build.Amd64.KHints.S03
