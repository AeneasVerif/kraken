/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Deduce
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Deduce
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Deduce.KissatDeduceFirstUipClause
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Minimize
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Minimize
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Learn
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Learn
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Analyze
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Analyze
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Decide
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Decide
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Restart
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Restart
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Extend
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Extend
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Lucky
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Lucky
import LeanQbe.T.Examples.Bitblast.Build.CertHelpers
import LeanQbe.T.Examples.Bitblast.Build.CertElab

/-!
# Hint-Equality Shard `S01` for `Bitblast.Build.Amd64.KLinked`
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Build.Amd64.KHints.S01

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.Bitblast.Build.CertHelpers
open LeanQbe.T.Examples.Bitblast.Build.CertElab
open LeanQbe.T.Examples

private theorem h_ded_0 :
    [Kissat.Build.Oracle.Amd64.Deduce.hint_kissat_analyze_literal,
      Kissat.Build.Oracle.Amd64.Deduce.hint_kissat_analyze_reason,
      Kissat.Build.Oracle.Amd64.Deduce.hint_kissat_reset_analyzed,
      Kissat.Build.Oracle.Amd64.Deduce.hint_kissat_large_on_the_fly_strengthen,
      Kissat.Build.Oracle.Amd64.Deduce.hint_kissat_binary_on_the_fly_strengthen,
      Kissat.Build.Oracle.Amd64.Deduce.hint_kissat_on_the_fly_subsume] =
      chunksHints
        (Kissat.Build.Amd64.Deduce.cert.part0.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Deduce

private theorem h_ded_1 :
    [Kissat.Build.Oracle.Amd64.Deduce.hint_kissat_deduce_first_uip_clause] =
      chunksHints
        (Kissat.Build.Amd64.Deduce.KissatDeduceFirstUipClause.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Deduce

private theorem ded_eq :
    Kissat.Build.Oracle.Amd64.Deduce.hints =
      chunksHints (SegChunks.allChunks [Kissat.Build.Amd64.Deduce.cert.part0,
        Kissat.Build.Amd64.Deduce.KissatDeduceFirstUipClause.cert]) := by
  change
      [Kissat.Build.Oracle.Amd64.Deduce.hint_kissat_analyze_literal,
      Kissat.Build.Oracle.Amd64.Deduce.hint_kissat_analyze_reason,
      Kissat.Build.Oracle.Amd64.Deduce.hint_kissat_reset_analyzed,
      Kissat.Build.Oracle.Amd64.Deduce.hint_kissat_large_on_the_fly_strengthen,
      Kissat.Build.Oracle.Amd64.Deduce.hint_kissat_binary_on_the_fly_strengthen,
      Kissat.Build.Oracle.Amd64.Deduce.hint_kissat_on_the_fly_subsume] ++
      [Kissat.Build.Oracle.Amd64.Deduce.hint_kissat_deduce_first_uip_clause] = _
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_ded_0
  exact hints_singleton_eq (T := x64Target) h_ded_1

private theorem h_Minimize :
    LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Minimize.hints =
      chunksHints LeanQbe.T.Examples.Kissat.Build.Amd64.Minimize.cert.chunks := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Minimize

private theorem h_Learn :
    LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Learn.hints =
      chunksHints LeanQbe.T.Examples.Kissat.Build.Amd64.Learn.cert.chunks := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Learn

private theorem h_Analyze :
    LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Analyze.hints =
      chunksHints LeanQbe.T.Examples.Kissat.Build.Amd64.Analyze.cert.chunks := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Analyze

private theorem h_Decide :
    LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Decide.hints =
      chunksHints LeanQbe.T.Examples.Kissat.Build.Amd64.Decide.cert.chunks := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Decide

private theorem h_Restart :
    LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Restart.hints =
      chunksHints LeanQbe.T.Examples.Kissat.Build.Amd64.Restart.cert.chunks := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Restart

private theorem h_Extend :
    LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Extend.hints =
      chunksHints LeanQbe.T.Examples.Kissat.Build.Amd64.Extend.cert.chunks := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Extend

private theorem h_Lucky :
    LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Lucky.hints =
      chunksHints LeanQbe.T.Examples.Kissat.Build.Amd64.Lucky.cert.chunks := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Lucky

@[expose] def lhs : List x64Isa.Hints :=
  LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Deduce.hints ++
  (LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Minimize.hints ++
  (LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Learn.hints ++
  (LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Analyze.hints ++
  (LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Decide.hints ++
  (LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Restart.hints ++
  (LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Extend.hints ++
  LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Lucky.hints))))))

theorem hints_eq :
    lhs =
      chunksHints (SegChunks.allChunks [Kissat.Build.Amd64.Deduce.cert.part0,
        Kissat.Build.Amd64.Deduce.KissatDeduceFirstUipClause.cert,
        LeanQbe.T.Examples.Kissat.Build.Amd64.Minimize.cert,
        LeanQbe.T.Examples.Kissat.Build.Amd64.Learn.cert,
        LeanQbe.T.Examples.Kissat.Build.Amd64.Analyze.cert,
        LeanQbe.T.Examples.Kissat.Build.Amd64.Decide.cert,
        LeanQbe.T.Examples.Kissat.Build.Amd64.Restart.cert,
        LeanQbe.T.Examples.Kissat.Build.Amd64.Extend.cert,
        LeanQbe.T.Examples.Kissat.Build.Amd64.Lucky.cert]) := by
  dsimp only [lhs]
  change _ =
      chunksHints (SegChunks.allChunks
        ([Kissat.Build.Amd64.Deduce.cert.part0,
          Kissat.Build.Amd64.Deduce.KissatDeduceFirstUipClause.cert] ++
        [LeanQbe.T.Examples.Kissat.Build.Amd64.Minimize.cert,
          LeanQbe.T.Examples.Kissat.Build.Amd64.Learn.cert,
          LeanQbe.T.Examples.Kissat.Build.Amd64.Analyze.cert,
          LeanQbe.T.Examples.Kissat.Build.Amd64.Decide.cert,
          LeanQbe.T.Examples.Kissat.Build.Amd64.Restart.cert,
          LeanQbe.T.Examples.Kissat.Build.Amd64.Extend.cert,
          LeanQbe.T.Examples.Kissat.Build.Amd64.Lucky.cert]))
  refine hints_append_allChunks (T := x64Target) ?_ ?_
  · exact ded_eq
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Minimize
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Learn
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Analyze
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Decide
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Restart
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Extend
  exact hints_singleton_eq (T := x64Target) h_Lucky

end LeanQbe.T.Examples.Bitblast.Build.Amd64.KHints.S01
