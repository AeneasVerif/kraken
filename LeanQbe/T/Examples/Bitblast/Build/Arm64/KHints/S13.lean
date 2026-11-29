/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Eliminate
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Eliminate
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Eliminate.KissatEliminateVariable
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Factor
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Factor
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Factor.KissatFactorConnectClauses
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Factor.KissatFactorCommit
import LeanQbe.T.Examples.Bitblast.Build.CertHelpers
import LeanQbe.T.Examples.Bitblast.Build.CertElab

/-!
# Hint-Equality Shard `S13` for `Bitblast.Build.Arm64.KLinked`
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Build.Arm64.KHints.S13

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.Bitblast.Build.CertHelpers
open LeanQbe.T.Examples.Bitblast.Build.CertElab
open LeanQbe.T.Examples

private theorem h_elim_0 :
    [Kissat.Build.Oracle.Arm64.Eliminate.hint_kissat_bve_collect_occurrences,
      Kissat.Build.Oracle.Arm64.Eliminate.hint_kissat_generate_resolvent_pair,
      Kissat.Build.Oracle.Arm64.Eliminate.hint_kissat_bve_weaken_clauses,
      Kissat.Build.Oracle.Arm64.Eliminate.hint_kissat_bve_commit_resolvents,
      Kissat.Build.Oracle.Arm64.Eliminate.hint_kissat_bve_extend_need,
      Kissat.Build.Oracle.Arm64.Eliminate.hint_kissat_bve_weaken_unit] =
      chunksHints
        (Kissat.Build.Arm64.Eliminate.cert.part0.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Eliminate

private theorem h_elim_1 :
    [Kissat.Build.Oracle.Arm64.Eliminate.hint_kissat_eliminate_variable] =
      chunksHints
        (Kissat.Build.Arm64.Eliminate.KissatEliminateVariable.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Eliminate

private theorem h_elim_2 :
    [Kissat.Build.Oracle.Arm64.Eliminate.hint_kissat_eliminate_variable_score,
      Kissat.Build.Oracle.Arm64.Eliminate.hint_kissat_elim_heap_up,
      Kissat.Build.Oracle.Arm64.Eliminate.hint_kissat_elim_heap_down,
      Kissat.Build.Oracle.Arm64.Eliminate.hint_kissat_elim_heap_push,
      Kissat.Build.Oracle.Arm64.Eliminate.hint_kissat_elim_heap_pop,
      Kissat.Build.Oracle.Arm64.Eliminate.hint_kissat_elim_collect_neighbors,
      Kissat.Build.Oracle.Arm64.Eliminate.hint_kissat_eliminate_variables,
      Kissat.Build.Oracle.Arm64.Eliminate.hint_kissat_has_elim_candidates,
      Kissat.Build.Oracle.Arm64.Eliminate.hint_kissat_eliminate] =
      chunksHints
        (Kissat.Build.Arm64.Eliminate.cert.part1.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Eliminate

private theorem elim_eq :
    Kissat.Build.Oracle.Arm64.Eliminate.hints =
      chunksHints (SegChunks.allChunks [Kissat.Build.Arm64.Eliminate.cert.part0,
        Kissat.Build.Arm64.Eliminate.KissatEliminateVariable.cert,
        Kissat.Build.Arm64.Eliminate.cert.part1]) := by
  change
      [Kissat.Build.Oracle.Arm64.Eliminate.hint_kissat_bve_collect_occurrences,
      Kissat.Build.Oracle.Arm64.Eliminate.hint_kissat_generate_resolvent_pair,
      Kissat.Build.Oracle.Arm64.Eliminate.hint_kissat_bve_weaken_clauses,
      Kissat.Build.Oracle.Arm64.Eliminate.hint_kissat_bve_commit_resolvents,
      Kissat.Build.Oracle.Arm64.Eliminate.hint_kissat_bve_extend_need,
      Kissat.Build.Oracle.Arm64.Eliminate.hint_kissat_bve_weaken_unit] ++
      ([Kissat.Build.Oracle.Arm64.Eliminate.hint_kissat_eliminate_variable] ++
      [Kissat.Build.Oracle.Arm64.Eliminate.hint_kissat_eliminate_variable_score,
      Kissat.Build.Oracle.Arm64.Eliminate.hint_kissat_elim_heap_up,
      Kissat.Build.Oracle.Arm64.Eliminate.hint_kissat_elim_heap_down,
      Kissat.Build.Oracle.Arm64.Eliminate.hint_kissat_elim_heap_push,
      Kissat.Build.Oracle.Arm64.Eliminate.hint_kissat_elim_heap_pop,
      Kissat.Build.Oracle.Arm64.Eliminate.hint_kissat_elim_collect_neighbors,
      Kissat.Build.Oracle.Arm64.Eliminate.hint_kissat_eliminate_variables,
      Kissat.Build.Oracle.Arm64.Eliminate.hint_kissat_has_elim_candidates,
      Kissat.Build.Oracle.Arm64.Eliminate.hint_kissat_eliminate]) = _
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_elim_0
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_elim_1
  exact hints_singleton_eq (T := armTarget) h_elim_2

private theorem h_fact_0 :
    [Kissat.Build.Oracle.Arm64.Factor.hint_kissat_factor_steps_cap,
      Kissat.Build.Oracle.Arm64.Factor.hint_kissat_factor_clause_lines,
      Kissat.Build.Oracle.Arm64.Factor.hint_kissat_factor_heap_up,
      Kissat.Build.Oracle.Arm64.Factor.hint_kissat_factor_heap_down,
      Kissat.Build.Oracle.Arm64.Factor.hint_kissat_factor_count_literal_degree] =
      chunksHints
        (Kissat.Build.Arm64.Factor.cert.part0.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Factor

private theorem h_fact_1 :
    [Kissat.Build.Oracle.Arm64.Factor.hint_kissat_factor_connect_clauses] =
      chunksHints
        (Kissat.Build.Arm64.Factor.KissatFactorConnectClauses.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Factor

private theorem h_fact_2 :
    [Kissat.Build.Oracle.Arm64.Factor.hint_kissat_factor_match_large,
      Kissat.Build.Oracle.Arm64.Factor.hint_kissat_factor_scan_candidates,
      Kissat.Build.Oracle.Arm64.Factor.hint_kissat_factor_pick_candidate,
      Kissat.Build.Oracle.Arm64.Factor.hint_kissat_factor_filter_row] =
      chunksHints
        (Kissat.Build.Arm64.Factor.cert.part1.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Factor

private theorem h_fact_3 :
    [Kissat.Build.Oracle.Arm64.Factor.hint_kissat_factor_commit] =
      chunksHints
        (Kissat.Build.Arm64.Factor.KissatFactorCommit.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Factor

private theorem h_fact_4 :
    [Kissat.Build.Oracle.Arm64.Factor.hint_kissat_factor_try_literal,
      Kissat.Build.Oracle.Arm64.Factor.hint_kissat_factor_update_literal,
      Kissat.Build.Oracle.Arm64.Factor.hint_kissat_factor,
      Kissat.Build.Oracle.Arm64.Factor.hint_kissat_has_factor_candidates] =
      chunksHints
        (Kissat.Build.Arm64.Factor.cert.part2.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Factor

private theorem fact_eq :
    Kissat.Build.Oracle.Arm64.Factor.hints =
      chunksHints (SegChunks.allChunks [Kissat.Build.Arm64.Factor.cert.part0,
        Kissat.Build.Arm64.Factor.KissatFactorConnectClauses.cert,
        Kissat.Build.Arm64.Factor.cert.part1, Kissat.Build.Arm64.Factor.KissatFactorCommit.cert,
        Kissat.Build.Arm64.Factor.cert.part2]) := by
  change
      [Kissat.Build.Oracle.Arm64.Factor.hint_kissat_factor_steps_cap,
      Kissat.Build.Oracle.Arm64.Factor.hint_kissat_factor_clause_lines,
      Kissat.Build.Oracle.Arm64.Factor.hint_kissat_factor_heap_up,
      Kissat.Build.Oracle.Arm64.Factor.hint_kissat_factor_heap_down,
      Kissat.Build.Oracle.Arm64.Factor.hint_kissat_factor_count_literal_degree] ++
      ([Kissat.Build.Oracle.Arm64.Factor.hint_kissat_factor_connect_clauses] ++
      ([Kissat.Build.Oracle.Arm64.Factor.hint_kissat_factor_match_large,
      Kissat.Build.Oracle.Arm64.Factor.hint_kissat_factor_scan_candidates,
      Kissat.Build.Oracle.Arm64.Factor.hint_kissat_factor_pick_candidate,
      Kissat.Build.Oracle.Arm64.Factor.hint_kissat_factor_filter_row] ++
      ([Kissat.Build.Oracle.Arm64.Factor.hint_kissat_factor_commit] ++
      [Kissat.Build.Oracle.Arm64.Factor.hint_kissat_factor_try_literal,
      Kissat.Build.Oracle.Arm64.Factor.hint_kissat_factor_update_literal,
      Kissat.Build.Oracle.Arm64.Factor.hint_kissat_factor,
      Kissat.Build.Oracle.Arm64.Factor.hint_kissat_has_factor_candidates]))) = _
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_fact_0
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_fact_1
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_fact_2
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_fact_3
  exact hints_singleton_eq (T := armTarget) h_fact_4

@[expose] def lhs : List armIsa.Hints :=
  LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Eliminate.hints ++
  LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Factor.hints

theorem hints_eq :
    lhs =
      chunksHints (SegChunks.allChunks [Kissat.Build.Arm64.Eliminate.cert.part0,
        Kissat.Build.Arm64.Eliminate.KissatEliminateVariable.cert,
        Kissat.Build.Arm64.Eliminate.cert.part1, Kissat.Build.Arm64.Factor.cert.part0,
        Kissat.Build.Arm64.Factor.KissatFactorConnectClauses.cert,
        Kissat.Build.Arm64.Factor.cert.part1, Kissat.Build.Arm64.Factor.KissatFactorCommit.cert,
        Kissat.Build.Arm64.Factor.cert.part2]) := by
  dsimp only [lhs]
  change _ =
      chunksHints (SegChunks.allChunks
        ([Kissat.Build.Arm64.Eliminate.cert.part0,
          Kissat.Build.Arm64.Eliminate.KissatEliminateVariable.cert,
          Kissat.Build.Arm64.Eliminate.cert.part1] ++
        [Kissat.Build.Arm64.Factor.cert.part0,
          Kissat.Build.Arm64.Factor.KissatFactorConnectClauses.cert,
          Kissat.Build.Arm64.Factor.cert.part1,
          Kissat.Build.Arm64.Factor.KissatFactorCommit.cert,
          Kissat.Build.Arm64.Factor.cert.part2]))
  refine hints_append_allChunks (T := armTarget) ?_ ?_
  · exact elim_eq
  exact fact_eq

end LeanQbe.T.Examples.Bitblast.Build.Arm64.KHints.S13
