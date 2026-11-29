/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Eliminate
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Eliminate
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Eliminate.KissatEliminateVariable
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Factor
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Factor
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Factor.KissatFactorConnectClauses
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Factor.KissatFactorCommit
import LeanQbe.T.Examples.Bitblast.Build.CertHelpers
import LeanQbe.T.Examples.Bitblast.Build.CertElab

/-!
# Hint-Equality Shard `S13` for `Bitblast.Build.Amd64.KLinked`
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Build.Amd64.KHints.S13

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.Bitblast.Build.CertHelpers
open LeanQbe.T.Examples.Bitblast.Build.CertElab
open LeanQbe.T.Examples

private theorem h_elim_0 :
    [Kissat.Build.Oracle.Amd64.Eliminate.hint_kissat_bve_collect_occurrences,
      Kissat.Build.Oracle.Amd64.Eliminate.hint_kissat_generate_resolvent_pair,
      Kissat.Build.Oracle.Amd64.Eliminate.hint_kissat_bve_weaken_clauses,
      Kissat.Build.Oracle.Amd64.Eliminate.hint_kissat_bve_commit_resolvents,
      Kissat.Build.Oracle.Amd64.Eliminate.hint_kissat_bve_extend_need,
      Kissat.Build.Oracle.Amd64.Eliminate.hint_kissat_bve_weaken_unit] =
      chunksHints
        (Kissat.Build.Amd64.Eliminate.cert.part0.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Eliminate

private theorem h_elim_1 :
    [Kissat.Build.Oracle.Amd64.Eliminate.hint_kissat_eliminate_variable] =
      chunksHints
        (Kissat.Build.Amd64.Eliminate.KissatEliminateVariable.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Eliminate

private theorem h_elim_2 :
    [Kissat.Build.Oracle.Amd64.Eliminate.hint_kissat_eliminate_variable_score,
      Kissat.Build.Oracle.Amd64.Eliminate.hint_kissat_elim_heap_up,
      Kissat.Build.Oracle.Amd64.Eliminate.hint_kissat_elim_heap_down,
      Kissat.Build.Oracle.Amd64.Eliminate.hint_kissat_elim_heap_push,
      Kissat.Build.Oracle.Amd64.Eliminate.hint_kissat_elim_heap_pop,
      Kissat.Build.Oracle.Amd64.Eliminate.hint_kissat_elim_collect_neighbors,
      Kissat.Build.Oracle.Amd64.Eliminate.hint_kissat_eliminate_variables,
      Kissat.Build.Oracle.Amd64.Eliminate.hint_kissat_has_elim_candidates,
      Kissat.Build.Oracle.Amd64.Eliminate.hint_kissat_eliminate] =
      chunksHints
        (Kissat.Build.Amd64.Eliminate.cert.part1.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Eliminate

private theorem elim_eq :
    Kissat.Build.Oracle.Amd64.Eliminate.hints =
      chunksHints (SegChunks.allChunks [Kissat.Build.Amd64.Eliminate.cert.part0,
        Kissat.Build.Amd64.Eliminate.KissatEliminateVariable.cert,
        Kissat.Build.Amd64.Eliminate.cert.part1]) := by
  change
      [Kissat.Build.Oracle.Amd64.Eliminate.hint_kissat_bve_collect_occurrences,
      Kissat.Build.Oracle.Amd64.Eliminate.hint_kissat_generate_resolvent_pair,
      Kissat.Build.Oracle.Amd64.Eliminate.hint_kissat_bve_weaken_clauses,
      Kissat.Build.Oracle.Amd64.Eliminate.hint_kissat_bve_commit_resolvents,
      Kissat.Build.Oracle.Amd64.Eliminate.hint_kissat_bve_extend_need,
      Kissat.Build.Oracle.Amd64.Eliminate.hint_kissat_bve_weaken_unit] ++
      ([Kissat.Build.Oracle.Amd64.Eliminate.hint_kissat_eliminate_variable] ++
      [Kissat.Build.Oracle.Amd64.Eliminate.hint_kissat_eliminate_variable_score,
      Kissat.Build.Oracle.Amd64.Eliminate.hint_kissat_elim_heap_up,
      Kissat.Build.Oracle.Amd64.Eliminate.hint_kissat_elim_heap_down,
      Kissat.Build.Oracle.Amd64.Eliminate.hint_kissat_elim_heap_push,
      Kissat.Build.Oracle.Amd64.Eliminate.hint_kissat_elim_heap_pop,
      Kissat.Build.Oracle.Amd64.Eliminate.hint_kissat_elim_collect_neighbors,
      Kissat.Build.Oracle.Amd64.Eliminate.hint_kissat_eliminate_variables,
      Kissat.Build.Oracle.Amd64.Eliminate.hint_kissat_has_elim_candidates,
      Kissat.Build.Oracle.Amd64.Eliminate.hint_kissat_eliminate]) = _
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_elim_0
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_elim_1
  exact hints_singleton_eq (T := x64Target) h_elim_2

private theorem h_fact_0 :
    [Kissat.Build.Oracle.Amd64.Factor.hint_kissat_factor_steps_cap,
      Kissat.Build.Oracle.Amd64.Factor.hint_kissat_factor_clause_lines,
      Kissat.Build.Oracle.Amd64.Factor.hint_kissat_factor_heap_up,
      Kissat.Build.Oracle.Amd64.Factor.hint_kissat_factor_heap_down,
      Kissat.Build.Oracle.Amd64.Factor.hint_kissat_factor_count_literal_degree] =
      chunksHints
        (Kissat.Build.Amd64.Factor.cert.part0.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Factor

private theorem h_fact_1 :
    [Kissat.Build.Oracle.Amd64.Factor.hint_kissat_factor_connect_clauses] =
      chunksHints
        (Kissat.Build.Amd64.Factor.KissatFactorConnectClauses.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Factor

private theorem h_fact_2 :
    [Kissat.Build.Oracle.Amd64.Factor.hint_kissat_factor_match_large,
      Kissat.Build.Oracle.Amd64.Factor.hint_kissat_factor_scan_candidates,
      Kissat.Build.Oracle.Amd64.Factor.hint_kissat_factor_pick_candidate,
      Kissat.Build.Oracle.Amd64.Factor.hint_kissat_factor_filter_row] =
      chunksHints
        (Kissat.Build.Amd64.Factor.cert.part1.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Factor

private theorem h_fact_3 :
    [Kissat.Build.Oracle.Amd64.Factor.hint_kissat_factor_commit] =
      chunksHints
        (Kissat.Build.Amd64.Factor.KissatFactorCommit.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Factor

private theorem h_fact_4 :
    [Kissat.Build.Oracle.Amd64.Factor.hint_kissat_factor_try_literal,
      Kissat.Build.Oracle.Amd64.Factor.hint_kissat_factor_update_literal,
      Kissat.Build.Oracle.Amd64.Factor.hint_kissat_factor,
      Kissat.Build.Oracle.Amd64.Factor.hint_kissat_has_factor_candidates] =
      chunksHints
        (Kissat.Build.Amd64.Factor.cert.part2.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Factor

private theorem fact_eq :
    Kissat.Build.Oracle.Amd64.Factor.hints =
      chunksHints (SegChunks.allChunks [Kissat.Build.Amd64.Factor.cert.part0,
        Kissat.Build.Amd64.Factor.KissatFactorConnectClauses.cert,
        Kissat.Build.Amd64.Factor.cert.part1, Kissat.Build.Amd64.Factor.KissatFactorCommit.cert,
        Kissat.Build.Amd64.Factor.cert.part2]) := by
  change
      [Kissat.Build.Oracle.Amd64.Factor.hint_kissat_factor_steps_cap,
      Kissat.Build.Oracle.Amd64.Factor.hint_kissat_factor_clause_lines,
      Kissat.Build.Oracle.Amd64.Factor.hint_kissat_factor_heap_up,
      Kissat.Build.Oracle.Amd64.Factor.hint_kissat_factor_heap_down,
      Kissat.Build.Oracle.Amd64.Factor.hint_kissat_factor_count_literal_degree] ++
      ([Kissat.Build.Oracle.Amd64.Factor.hint_kissat_factor_connect_clauses] ++
      ([Kissat.Build.Oracle.Amd64.Factor.hint_kissat_factor_match_large,
      Kissat.Build.Oracle.Amd64.Factor.hint_kissat_factor_scan_candidates,
      Kissat.Build.Oracle.Amd64.Factor.hint_kissat_factor_pick_candidate,
      Kissat.Build.Oracle.Amd64.Factor.hint_kissat_factor_filter_row] ++
      ([Kissat.Build.Oracle.Amd64.Factor.hint_kissat_factor_commit] ++
      [Kissat.Build.Oracle.Amd64.Factor.hint_kissat_factor_try_literal,
      Kissat.Build.Oracle.Amd64.Factor.hint_kissat_factor_update_literal,
      Kissat.Build.Oracle.Amd64.Factor.hint_kissat_factor,
      Kissat.Build.Oracle.Amd64.Factor.hint_kissat_has_factor_candidates]))) = _
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_fact_0
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_fact_1
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_fact_2
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_fact_3
  exact hints_singleton_eq (T := x64Target) h_fact_4

@[expose] def lhs : List x64Isa.Hints :=
  LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Eliminate.hints ++
  LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Factor.hints

theorem hints_eq :
    lhs =
      chunksHints (SegChunks.allChunks [Kissat.Build.Amd64.Eliminate.cert.part0,
        Kissat.Build.Amd64.Eliminate.KissatEliminateVariable.cert,
        Kissat.Build.Amd64.Eliminate.cert.part1, Kissat.Build.Amd64.Factor.cert.part0,
        Kissat.Build.Amd64.Factor.KissatFactorConnectClauses.cert,
        Kissat.Build.Amd64.Factor.cert.part1, Kissat.Build.Amd64.Factor.KissatFactorCommit.cert,
        Kissat.Build.Amd64.Factor.cert.part2]) := by
  dsimp only [lhs]
  change _ =
      chunksHints (SegChunks.allChunks
        ([Kissat.Build.Amd64.Eliminate.cert.part0,
          Kissat.Build.Amd64.Eliminate.KissatEliminateVariable.cert,
          Kissat.Build.Amd64.Eliminate.cert.part1] ++
        [Kissat.Build.Amd64.Factor.cert.part0,
          Kissat.Build.Amd64.Factor.KissatFactorConnectClauses.cert,
          Kissat.Build.Amd64.Factor.cert.part1,
          Kissat.Build.Amd64.Factor.KissatFactorCommit.cert,
          Kissat.Build.Amd64.Factor.cert.part2]))
  refine hints_append_allChunks (T := x64Target) ?_ ?_
  · exact elim_eq
  exact fact_eq

end LeanQbe.T.Examples.Bitblast.Build.Amd64.KHints.S13
