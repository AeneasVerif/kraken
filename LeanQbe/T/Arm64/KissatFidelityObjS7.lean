/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Eliminate
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Eliminate
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Eliminate.KissatEliminateVariable
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Factor
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Factor
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Factor.KissatFactorConnectClauses
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Factor.KissatFactorCommit
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Reorder
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Reorder
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Reorder.KissatReorderImpl
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Probe
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Probe
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Probe.KissatProbe
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Walk
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Walk
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Walk.KissatWalkPickLiteral
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Search
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Search
import LeanQbe.T.FlatLemmas

/-!
# Kissat Hint-Equality Shard `S7` for `Arm64.KissatFidelityObj`
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.KissatFidelityObjS7

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.Kissat.Build
open LeanQbe.T.Examples.Kissat.Build.Arm64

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

private theorem h_Eliminate_0 :
    [Oracle.Arm64.Eliminate.hint_kissat_elim_heap_update,
      Oracle.Arm64.Eliminate.hint_kissat_generate_resolvent_pair_lit,
      Oracle.Arm64.Eliminate.hint_kissat_generate_resolvent_pair,
      Oracle.Arm64.Eliminate.hint_kissat_bve_flush_units_while_connected,
      Oracle.Arm64.Eliminate.hint_kissat_bve_collect_occurrences,
      Oracle.Arm64.Eliminate.hint_kissat_bve_weaken_clauses,
      Oracle.Arm64.Eliminate.hint_kissat_bve_commit_resolvents,
      Oracle.Arm64.Eliminate.hint_kissat_bve_extend_need,
      Oracle.Arm64.Eliminate.hint_kissat_bve_weaken_unit] =
      chunksHints Arm64.Eliminate.cert.part0.chunks := by
  t_kernel_rfl

private theorem h_Eliminate_1 :
    [Oracle.Arm64.Eliminate.hint_kissat_eliminate_variable] =
      chunksHints Arm64.Eliminate.KissatEliminateVariable.cert.chunks := by
  t_kernel_rfl

private theorem h_Eliminate_2 :
    [Oracle.Arm64.Eliminate.hint_kissat_elim_heap_pop,
      Oracle.Arm64.Eliminate.hint_kissat_elim_collect_neighbors,
      Oracle.Arm64.Eliminate.hint_kissat_eliminate_variables,
      Oracle.Arm64.Eliminate.hint_kissat_has_elim_candidates,
      Oracle.Arm64.Eliminate.hint_kissat_eliminate] =
      chunksHints Arm64.Eliminate.cert.part1.chunks := by
  t_kernel_rfl

theorem h_sub_Eliminate :
    Oracle.Arm64.Eliminate.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Eliminate.cert.part0, Arm64.Eliminate.KissatEliminateVariable.cert,
        Arm64.Eliminate.cert.part1]) := by
  change
    [Oracle.Arm64.Eliminate.hint_kissat_elim_heap_update,
      Oracle.Arm64.Eliminate.hint_kissat_generate_resolvent_pair_lit,
      Oracle.Arm64.Eliminate.hint_kissat_generate_resolvent_pair,
      Oracle.Arm64.Eliminate.hint_kissat_bve_flush_units_while_connected,
      Oracle.Arm64.Eliminate.hint_kissat_bve_collect_occurrences,
      Oracle.Arm64.Eliminate.hint_kissat_bve_weaken_clauses,
      Oracle.Arm64.Eliminate.hint_kissat_bve_commit_resolvents,
      Oracle.Arm64.Eliminate.hint_kissat_bve_extend_need,
      Oracle.Arm64.Eliminate.hint_kissat_bve_weaken_unit] ++
    ([Oracle.Arm64.Eliminate.hint_kissat_eliminate_variable] ++
    [Oracle.Arm64.Eliminate.hint_kissat_elim_heap_pop,
      Oracle.Arm64.Eliminate.hint_kissat_elim_collect_neighbors,
      Oracle.Arm64.Eliminate.hint_kissat_eliminate_variables,
      Oracle.Arm64.Eliminate.hint_kissat_has_elim_candidates,
      Oracle.Arm64.Eliminate.hint_kissat_eliminate]
    ) = _
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Eliminate_0
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Eliminate_1
  exact hints_singleton_eq (T := armTarget) h_Eliminate_2

private theorem h_Factor_0 :
    [Oracle.Arm64.Factor.hint_kissat_factor_steps_cap,
      Oracle.Arm64.Factor.hint_kissat_factor_clause_lines,
      Oracle.Arm64.Factor.hint_kissat_factor_heap_up,
      Oracle.Arm64.Factor.hint_kissat_factor_heap_down,
      Oracle.Arm64.Factor.hint_kissat_factor_count_literal_degree] =
      chunksHints Arm64.Factor.cert.part0.chunks := by
  t_kernel_rfl

private theorem h_Factor_1 :
    [Oracle.Arm64.Factor.hint_kissat_factor_connect_clauses] =
      chunksHints Arm64.Factor.KissatFactorConnectClauses.cert.chunks := by
  t_kernel_rfl

private theorem h_Factor_2 :
    [Oracle.Arm64.Factor.hint_kissat_factor_match_large,
      Oracle.Arm64.Factor.hint_kissat_factor_scan_candidates,
      Oracle.Arm64.Factor.hint_kissat_factor_pick_candidate,
      Oracle.Arm64.Factor.hint_kissat_factor_filter_row] =
      chunksHints Arm64.Factor.cert.part1.chunks := by
  t_kernel_rfl

private theorem h_Factor_3 :
    [Oracle.Arm64.Factor.hint_kissat_factor_commit] =
      chunksHints Arm64.Factor.KissatFactorCommit.cert.chunks := by
  t_kernel_rfl

private theorem h_Factor_4 :
    [Oracle.Arm64.Factor.hint_kissat_factor_try_literal,
      Oracle.Arm64.Factor.hint_kissat_factor_update_literal,
      Oracle.Arm64.Factor.hint_kissat_factor,
      Oracle.Arm64.Factor.hint_kissat_has_factor_candidates] =
      chunksHints Arm64.Factor.cert.part2.chunks := by
  t_kernel_rfl

theorem h_sub_Factor :
    Oracle.Arm64.Factor.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Factor.cert.part0, Arm64.Factor.KissatFactorConnectClauses.cert,
        Arm64.Factor.cert.part1, Arm64.Factor.KissatFactorCommit.cert,
        Arm64.Factor.cert.part2]) := by
  change
    [Oracle.Arm64.Factor.hint_kissat_factor_steps_cap,
      Oracle.Arm64.Factor.hint_kissat_factor_clause_lines,
      Oracle.Arm64.Factor.hint_kissat_factor_heap_up,
      Oracle.Arm64.Factor.hint_kissat_factor_heap_down,
      Oracle.Arm64.Factor.hint_kissat_factor_count_literal_degree] ++
    ([Oracle.Arm64.Factor.hint_kissat_factor_connect_clauses] ++
    ([Oracle.Arm64.Factor.hint_kissat_factor_match_large,
      Oracle.Arm64.Factor.hint_kissat_factor_scan_candidates,
      Oracle.Arm64.Factor.hint_kissat_factor_pick_candidate,
      Oracle.Arm64.Factor.hint_kissat_factor_filter_row] ++
    ([Oracle.Arm64.Factor.hint_kissat_factor_commit] ++
    [Oracle.Arm64.Factor.hint_kissat_factor_try_literal,
      Oracle.Arm64.Factor.hint_kissat_factor_update_literal,
      Oracle.Arm64.Factor.hint_kissat_factor,
      Oracle.Arm64.Factor.hint_kissat_has_factor_candidates]
    ))) = _
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Factor_0
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Factor_1
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Factor_2
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Factor_3
  exact hints_singleton_eq (T := armTarget) h_Factor_4

private theorem h_Reorder_0 :
    [Oracle.Arm64.Reorder.hint_kissat_reorder_sift] =
      chunksHints Arm64.Reorder.cert.part0.chunks := by
  t_kernel_rfl

private theorem h_Reorder_1 :
    [Oracle.Arm64.Reorder.hint_kissat_reorder_impl] =
      chunksHints Arm64.Reorder.KissatReorderImpl.cert.chunks := by
  t_kernel_rfl

private theorem h_Reorder_2 :
    [Oracle.Arm64.Reorder.hint_kissat_reorder] =
      chunksHints Arm64.Reorder.cert.part1.chunks := by
  t_kernel_rfl

theorem h_sub_Reorder :
    Oracle.Arm64.Reorder.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Reorder.cert.part0, Arm64.Reorder.KissatReorderImpl.cert,
        Arm64.Reorder.cert.part1]) := by
  change
    [Oracle.Arm64.Reorder.hint_kissat_reorder_sift] ++
    ([Oracle.Arm64.Reorder.hint_kissat_reorder_impl] ++
    [Oracle.Arm64.Reorder.hint_kissat_reorder]
    ) = _
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Reorder_0
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Reorder_1
  exact hints_singleton_eq (T := armTarget) h_Reorder_2

private theorem h_Probe_0 :
    [Oracle.Arm64.Probe.hint_kissat_probe_delta_ticks] =
      chunksHints Arm64.Probe.cert.part0.chunks := by
  t_kernel_rfl

private theorem h_Probe_1 :
    [Oracle.Arm64.Probe.hint_kissat_probe] =
      chunksHints Arm64.Probe.KissatProbe.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Probe :
    Oracle.Arm64.Probe.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Probe.cert.part0, Arm64.Probe.KissatProbe.cert]) := by
  change
    [Oracle.Arm64.Probe.hint_kissat_probe_delta_ticks] ++
    [Oracle.Arm64.Probe.hint_kissat_probe] = _
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Probe_0
  exact hints_singleton_eq (T := armTarget) h_Probe_1

private theorem h_Walk_0 :
    [Oracle.Arm64.Walk.hint_kissat_walk_enter_dense,
      Oracle.Arm64.Walk.hint_kissat_walk_fit_cbval, Oracle.Arm64.Walk.hint_kissat_walk_effort,
      Oracle.Arm64.Walk.hint_kissat_walk_init_values,
      Oracle.Arm64.Walk.hint_kissat_walk_collect_clauses,
      Oracle.Arm64.Walk.hint_kissat_walk_connect_occurrences,
      Oracle.Arm64.Walk.hint_kissat_walk_break_value] =
      chunksHints Arm64.Walk.cert.part0.chunks := by
  t_kernel_rfl

private theorem h_Walk_1 :
    [Oracle.Arm64.Walk.hint_kissat_walk_pick_literal] =
      chunksHints Arm64.Walk.KissatWalkPickLiteral.cert.chunks := by
  t_kernel_rfl

private theorem h_Walk_2 :
    [Oracle.Arm64.Walk.hint_kissat_walk_flip_literal,
      Oracle.Arm64.Walk.hint_kissat_walk_save_minimum, Oracle.Arm64.Walk.hint_kissat_walk_run,
      Oracle.Arm64.Walk.hint_kissat_warmup, Oracle.Arm64.Walk.hint_kissat_walk,
      Oracle.Arm64.Walk.hint_kissat_rephase] =
      chunksHints Arm64.Walk.cert.part1.chunks := by
  t_kernel_rfl

theorem h_sub_Walk :
    Oracle.Arm64.Walk.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Walk.cert.part0, Arm64.Walk.KissatWalkPickLiteral.cert, Arm64.Walk.cert.part1]) := by
  change
    [Oracle.Arm64.Walk.hint_kissat_walk_enter_dense,
      Oracle.Arm64.Walk.hint_kissat_walk_fit_cbval,
      Oracle.Arm64.Walk.hint_kissat_walk_effort,
      Oracle.Arm64.Walk.hint_kissat_walk_init_values,
      Oracle.Arm64.Walk.hint_kissat_walk_collect_clauses,
      Oracle.Arm64.Walk.hint_kissat_walk_connect_occurrences,
      Oracle.Arm64.Walk.hint_kissat_walk_break_value] ++
    ([Oracle.Arm64.Walk.hint_kissat_walk_pick_literal] ++
    [Oracle.Arm64.Walk.hint_kissat_walk_flip_literal,
      Oracle.Arm64.Walk.hint_kissat_walk_save_minimum,
      Oracle.Arm64.Walk.hint_kissat_walk_run, Oracle.Arm64.Walk.hint_kissat_warmup,
      Oracle.Arm64.Walk.hint_kissat_walk, Oracle.Arm64.Walk.hint_kissat_rephase]
    ) = _
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Walk_0
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Walk_1
  exact hints_singleton_eq (T := armTarget) h_Walk_2

theorem h_sub_Search :
    Oracle.Arm64.Search.hints =
      chunksHints Arm64.Search.cert.chunks := by
  t_kernel_rfl

end LeanQbe.T.Arm64.KissatFidelityObjS7
