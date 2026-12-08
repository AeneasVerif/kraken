/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Eliminate
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Eliminate
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Eliminate.KissatGenerateResolventPairLit
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Eliminate.KissatBveFlushUnitsWhileConnected
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Eliminate.KissatBveCollectOccurrences
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Eliminate.KissatBveWeakenClauses
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Eliminate.KissatBveCommitResolvents
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Eliminate.KissatEliminateVariable
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Eliminate.KissatEliminateVariables
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Eliminate.KissatEliminate
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Factor
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Factor
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Factor.KissatFactorConnectClauses
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Factor.KissatFactorScanCandidates
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Factor.KissatFactorFilterRow
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Factor.KissatFactorCommit
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Factor.KissatFactorTryLiteral
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Factor.KissatFactorUpdateLiteral
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Factor.KissatFactor
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Reorder
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Reorder
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Reorder.KissatReorderImpl
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Probe
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Probe
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Probe.KissatProbe
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Walk
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Walk
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Walk.KissatWalkEnterDense
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Walk.KissatWalkCollectClauses
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Walk.KissatWalkConnectOccurrences
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Walk.KissatWalkPickLiteral
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Walk.KissatWalkFlipLiteral
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Walk.KissatWalkRun
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Walk.KissatWarmup
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Walk.KissatRephase
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Search
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Search
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Search.KissatSearch
import LeanQbe.T.FlatLemmas

/-!
# Kissat Hint-Equality Shard `S7` for `Amd64.KissatFidelityObj`
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.KissatFidelityObjS7

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.Kissat.Build
open LeanQbe.T.Examples.Kissat.Build.Amd64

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
    [Oracle.Amd64.Eliminate.hint_kissat_elim_heap_update] =
      chunksHints Amd64.Eliminate.cert.part0.chunks := by
  t_kernel_rfl

private theorem h_Eliminate_1 :
    [Oracle.Amd64.Eliminate.hint_kissat_generate_resolvent_pair_lit] =
      chunksHints Amd64.Eliminate.KissatGenerateResolventPairLit.cert.chunks := by
  t_kernel_rfl

private theorem h_Eliminate_2 :
    [Oracle.Amd64.Eliminate.hint_kissat_bve_flush_units_while_connected] =
      chunksHints Amd64.Eliminate.KissatBveFlushUnitsWhileConnected.cert.chunks := by
  t_kernel_rfl

private theorem h_Eliminate_3 :
    [Oracle.Amd64.Eliminate.hint_kissat_bve_collect_occurrences] =
      chunksHints Amd64.Eliminate.KissatBveCollectOccurrences.cert.chunks := by
  t_kernel_rfl

private theorem h_Eliminate_4 :
    [Oracle.Amd64.Eliminate.hint_kissat_bve_weaken_clauses] =
      chunksHints Amd64.Eliminate.KissatBveWeakenClauses.cert.chunks := by
  t_kernel_rfl

private theorem h_Eliminate_5 :
    [Oracle.Amd64.Eliminate.hint_kissat_bve_commit_resolvents] =
      chunksHints Amd64.Eliminate.KissatBveCommitResolvents.cert.chunks := by
  t_kernel_rfl

private theorem h_Eliminate_6 :
    [Oracle.Amd64.Eliminate.hint_kissat_bve_extend_need,
      Oracle.Amd64.Eliminate.hint_kissat_bve_weaken_unit] =
      chunksHints Amd64.Eliminate.cert.part1.chunks := by
  t_kernel_rfl

private theorem h_Eliminate_7 :
    [Oracle.Amd64.Eliminate.hint_kissat_eliminate_variable] =
      chunksHints Amd64.Eliminate.KissatEliminateVariable.cert.chunks := by
  t_kernel_rfl

private theorem h_Eliminate_8 :
    [Oracle.Amd64.Eliminate.hint_kissat_elim_heap_pop] =
      chunksHints Amd64.Eliminate.cert.part2.chunks := by
  t_kernel_rfl

private theorem h_Eliminate_9 :
    [Oracle.Amd64.Eliminate.hint_kissat_eliminate_variables] =
      chunksHints Amd64.Eliminate.KissatEliminateVariables.cert.chunks := by
  t_kernel_rfl

private theorem h_Eliminate_10 :
    [Oracle.Amd64.Eliminate.hint_kissat_has_elim_candidates] =
      chunksHints Amd64.Eliminate.cert.part3.chunks := by
  t_kernel_rfl

private theorem h_Eliminate_11 :
    [Oracle.Amd64.Eliminate.hint_kissat_eliminate] =
      chunksHints Amd64.Eliminate.KissatEliminate.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Eliminate :
    Oracle.Amd64.Eliminate.hints =
      chunksHints (SegChunks.allChunks
      [Amd64.Eliminate.cert.part0, Amd64.Eliminate.KissatGenerateResolventPairLit.cert,
        Amd64.Eliminate.KissatBveFlushUnitsWhileConnected.cert,
        Amd64.Eliminate.KissatBveCollectOccurrences.cert,
        Amd64.Eliminate.KissatBveWeakenClauses.cert,
        Amd64.Eliminate.KissatBveCommitResolvents.cert, Amd64.Eliminate.cert.part1,
        Amd64.Eliminate.KissatEliminateVariable.cert, Amd64.Eliminate.cert.part2,
        Amd64.Eliminate.KissatEliminateVariables.cert, Amd64.Eliminate.cert.part3,
        Amd64.Eliminate.KissatEliminate.cert]) := by
  change
    [Oracle.Amd64.Eliminate.hint_kissat_elim_heap_update] ++
    ([Oracle.Amd64.Eliminate.hint_kissat_generate_resolvent_pair_lit] ++
    ([Oracle.Amd64.Eliminate.hint_kissat_bve_flush_units_while_connected] ++
    ([Oracle.Amd64.Eliminate.hint_kissat_bve_collect_occurrences] ++
    ([Oracle.Amd64.Eliminate.hint_kissat_bve_weaken_clauses] ++
    ([Oracle.Amd64.Eliminate.hint_kissat_bve_commit_resolvents] ++
    ([Oracle.Amd64.Eliminate.hint_kissat_bve_extend_need,
      Oracle.Amd64.Eliminate.hint_kissat_bve_weaken_unit] ++
    ([Oracle.Amd64.Eliminate.hint_kissat_eliminate_variable] ++
    ([Oracle.Amd64.Eliminate.hint_kissat_elim_heap_pop] ++
    ([Oracle.Amd64.Eliminate.hint_kissat_eliminate_variables] ++
    ([Oracle.Amd64.Eliminate.hint_kissat_has_elim_candidates] ++
    [Oracle.Amd64.Eliminate.hint_kissat_eliminate]
    )))))))))) = _
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Eliminate_0
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Eliminate_1
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Eliminate_2
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Eliminate_3
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Eliminate_4
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Eliminate_5
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Eliminate_6
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Eliminate_7
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Eliminate_8
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Eliminate_9
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Eliminate_10
  exact hints_singleton_eq (T := x64Target) h_Eliminate_11

private theorem h_Factor_0 :
    [Oracle.Amd64.Factor.hint_kissat_factor_steps_cap,
      Oracle.Amd64.Factor.hint_kissat_factor_clause_lines,
      Oracle.Amd64.Factor.hint_kissat_factor_heap_up,
      Oracle.Amd64.Factor.hint_kissat_factor_heap_down,
      Oracle.Amd64.Factor.hint_kissat_factor_count_literal_degree] =
      chunksHints Amd64.Factor.cert.part0.chunks := by
  t_kernel_rfl

private theorem h_Factor_1 :
    [Oracle.Amd64.Factor.hint_kissat_factor_connect_clauses] =
      chunksHints Amd64.Factor.KissatFactorConnectClauses.cert.chunks := by
  t_kernel_rfl

private theorem h_Factor_2 :
    [Oracle.Amd64.Factor.hint_kissat_factor_match_large] =
      chunksHints Amd64.Factor.cert.part1.chunks := by
  t_kernel_rfl

private theorem h_Factor_3 :
    [Oracle.Amd64.Factor.hint_kissat_factor_scan_candidates] =
      chunksHints Amd64.Factor.KissatFactorScanCandidates.cert.chunks := by
  t_kernel_rfl

private theorem h_Factor_4 :
    [Oracle.Amd64.Factor.hint_kissat_factor_pick_candidate] =
      chunksHints Amd64.Factor.cert.part2.chunks := by
  t_kernel_rfl

private theorem h_Factor_5 :
    [Oracle.Amd64.Factor.hint_kissat_factor_filter_row] =
      chunksHints Amd64.Factor.KissatFactorFilterRow.cert.chunks := by
  t_kernel_rfl

private theorem h_Factor_6 :
    [Oracle.Amd64.Factor.hint_kissat_factor_commit] =
      chunksHints Amd64.Factor.KissatFactorCommit.cert.chunks := by
  t_kernel_rfl

private theorem h_Factor_7 :
    [Oracle.Amd64.Factor.hint_kissat_factor_try_literal] =
      chunksHints Amd64.Factor.KissatFactorTryLiteral.cert.chunks := by
  t_kernel_rfl

private theorem h_Factor_8 :
    [Oracle.Amd64.Factor.hint_kissat_factor_update_literal] =
      chunksHints Amd64.Factor.KissatFactorUpdateLiteral.cert.chunks := by
  t_kernel_rfl

private theorem h_Factor_9 :
    [Oracle.Amd64.Factor.hint_kissat_factor] =
      chunksHints Amd64.Factor.KissatFactor.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Factor :
    Oracle.Amd64.Factor.hints =
      chunksHints (SegChunks.allChunks
      [Amd64.Factor.cert.part0, Amd64.Factor.KissatFactorConnectClauses.cert,
        Amd64.Factor.cert.part1, Amd64.Factor.KissatFactorScanCandidates.cert,
        Amd64.Factor.cert.part2, Amd64.Factor.KissatFactorFilterRow.cert,
        Amd64.Factor.KissatFactorCommit.cert, Amd64.Factor.KissatFactorTryLiteral.cert,
        Amd64.Factor.KissatFactorUpdateLiteral.cert, Amd64.Factor.KissatFactor.cert]) := by
  change
    [Oracle.Amd64.Factor.hint_kissat_factor_steps_cap,
      Oracle.Amd64.Factor.hint_kissat_factor_clause_lines,
      Oracle.Amd64.Factor.hint_kissat_factor_heap_up,
      Oracle.Amd64.Factor.hint_kissat_factor_heap_down,
      Oracle.Amd64.Factor.hint_kissat_factor_count_literal_degree] ++
    ([Oracle.Amd64.Factor.hint_kissat_factor_connect_clauses] ++
    ([Oracle.Amd64.Factor.hint_kissat_factor_match_large] ++
    ([Oracle.Amd64.Factor.hint_kissat_factor_scan_candidates] ++
    ([Oracle.Amd64.Factor.hint_kissat_factor_pick_candidate] ++
    ([Oracle.Amd64.Factor.hint_kissat_factor_filter_row] ++
    ([Oracle.Amd64.Factor.hint_kissat_factor_commit] ++
    ([Oracle.Amd64.Factor.hint_kissat_factor_try_literal] ++
    ([Oracle.Amd64.Factor.hint_kissat_factor_update_literal] ++
    [Oracle.Amd64.Factor.hint_kissat_factor]
    )))))))) = _
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Factor_0
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Factor_1
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Factor_2
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Factor_3
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Factor_4
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Factor_5
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Factor_6
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Factor_7
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Factor_8
  exact hints_singleton_eq (T := x64Target) h_Factor_9

private theorem h_Reorder_0 :
    [Oracle.Amd64.Reorder.hint_kissat_reorder_sift] =
      chunksHints Amd64.Reorder.cert.part0.chunks := by
  t_kernel_rfl

private theorem h_Reorder_1 :
    [Oracle.Amd64.Reorder.hint_kissat_reorder_impl] =
      chunksHints Amd64.Reorder.KissatReorderImpl.cert.chunks := by
  t_kernel_rfl

private theorem h_Reorder_2 :
    [Oracle.Amd64.Reorder.hint_kissat_reorder] =
      chunksHints Amd64.Reorder.cert.part1.chunks := by
  t_kernel_rfl

theorem h_sub_Reorder :
    Oracle.Amd64.Reorder.hints =
      chunksHints (SegChunks.allChunks
      [Amd64.Reorder.cert.part0, Amd64.Reorder.KissatReorderImpl.cert,
        Amd64.Reorder.cert.part1]) := by
  change
    [Oracle.Amd64.Reorder.hint_kissat_reorder_sift] ++
    ([Oracle.Amd64.Reorder.hint_kissat_reorder_impl] ++
    [Oracle.Amd64.Reorder.hint_kissat_reorder]
    ) = _
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Reorder_0
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Reorder_1
  exact hints_singleton_eq (T := x64Target) h_Reorder_2

private theorem h_Probe_0 :
    [Oracle.Amd64.Probe.hint_kissat_probe_delta_ticks] =
      chunksHints Amd64.Probe.cert.part0.chunks := by
  t_kernel_rfl

private theorem h_Probe_1 :
    [Oracle.Amd64.Probe.hint_kissat_probe] =
      chunksHints Amd64.Probe.KissatProbe.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Probe :
    Oracle.Amd64.Probe.hints =
      chunksHints (SegChunks.allChunks
      [Amd64.Probe.cert.part0, Amd64.Probe.KissatProbe.cert]) := by
  change
    [Oracle.Amd64.Probe.hint_kissat_probe_delta_ticks] ++
    [Oracle.Amd64.Probe.hint_kissat_probe] = _
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Probe_0
  exact hints_singleton_eq (T := x64Target) h_Probe_1

private theorem h_Walk_0 :
    [Oracle.Amd64.Walk.hint_kissat_walk_enter_dense] =
      chunksHints Amd64.Walk.KissatWalkEnterDense.cert.chunks := by
  t_kernel_rfl

private theorem h_Walk_1 :
    [Oracle.Amd64.Walk.hint_kissat_walk_fit_cbval, Oracle.Amd64.Walk.hint_kissat_walk_effort,
      Oracle.Amd64.Walk.hint_kissat_walk_init_values] =
      chunksHints Amd64.Walk.cert.part0.chunks := by
  t_kernel_rfl

private theorem h_Walk_2 :
    [Oracle.Amd64.Walk.hint_kissat_walk_collect_clauses] =
      chunksHints Amd64.Walk.KissatWalkCollectClauses.cert.chunks := by
  t_kernel_rfl

private theorem h_Walk_3 :
    [Oracle.Amd64.Walk.hint_kissat_walk_connect_occurrences] =
      chunksHints Amd64.Walk.KissatWalkConnectOccurrences.cert.chunks := by
  t_kernel_rfl

private theorem h_Walk_4 :
    [Oracle.Amd64.Walk.hint_kissat_walk_break_value] =
      chunksHints Amd64.Walk.cert.part1.chunks := by
  t_kernel_rfl

private theorem h_Walk_5 :
    [Oracle.Amd64.Walk.hint_kissat_walk_pick_literal] =
      chunksHints Amd64.Walk.KissatWalkPickLiteral.cert.chunks := by
  t_kernel_rfl

private theorem h_Walk_6 :
    [Oracle.Amd64.Walk.hint_kissat_walk_flip_literal] =
      chunksHints Amd64.Walk.KissatWalkFlipLiteral.cert.chunks := by
  t_kernel_rfl

private theorem h_Walk_7 :
    [Oracle.Amd64.Walk.hint_kissat_walk_save_minimum] =
      chunksHints Amd64.Walk.cert.part2.chunks := by
  t_kernel_rfl

private theorem h_Walk_8 :
    [Oracle.Amd64.Walk.hint_kissat_walk_run] =
      chunksHints Amd64.Walk.KissatWalkRun.cert.chunks := by
  t_kernel_rfl

private theorem h_Walk_9 :
    [Oracle.Amd64.Walk.hint_kissat_warmup] =
      chunksHints Amd64.Walk.KissatWarmup.cert.chunks := by
  t_kernel_rfl

private theorem h_Walk_10 :
    [Oracle.Amd64.Walk.hint_kissat_walk] =
      chunksHints Amd64.Walk.cert.part3.chunks := by
  t_kernel_rfl

private theorem h_Walk_11 :
    [Oracle.Amd64.Walk.hint_kissat_rephase] =
      chunksHints Amd64.Walk.KissatRephase.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Walk :
    Oracle.Amd64.Walk.hints =
      chunksHints (SegChunks.allChunks
      [Amd64.Walk.KissatWalkEnterDense.cert, Amd64.Walk.cert.part0,
        Amd64.Walk.KissatWalkCollectClauses.cert,
        Amd64.Walk.KissatWalkConnectOccurrences.cert, Amd64.Walk.cert.part1,
        Amd64.Walk.KissatWalkPickLiteral.cert, Amd64.Walk.KissatWalkFlipLiteral.cert,
        Amd64.Walk.cert.part2, Amd64.Walk.KissatWalkRun.cert, Amd64.Walk.KissatWarmup.cert,
        Amd64.Walk.cert.part3, Amd64.Walk.KissatRephase.cert]) := by
  change
    [Oracle.Amd64.Walk.hint_kissat_walk_enter_dense] ++
    ([Oracle.Amd64.Walk.hint_kissat_walk_fit_cbval,
      Oracle.Amd64.Walk.hint_kissat_walk_effort,
      Oracle.Amd64.Walk.hint_kissat_walk_init_values] ++
    ([Oracle.Amd64.Walk.hint_kissat_walk_collect_clauses] ++
    ([Oracle.Amd64.Walk.hint_kissat_walk_connect_occurrences] ++
    ([Oracle.Amd64.Walk.hint_kissat_walk_break_value] ++
    ([Oracle.Amd64.Walk.hint_kissat_walk_pick_literal] ++
    ([Oracle.Amd64.Walk.hint_kissat_walk_flip_literal] ++
    ([Oracle.Amd64.Walk.hint_kissat_walk_save_minimum] ++
    ([Oracle.Amd64.Walk.hint_kissat_walk_run] ++
    ([Oracle.Amd64.Walk.hint_kissat_warmup] ++
    ([Oracle.Amd64.Walk.hint_kissat_walk] ++
    [Oracle.Amd64.Walk.hint_kissat_rephase]
    )))))))))) = _
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Walk_0
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Walk_1
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Walk_2
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Walk_3
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Walk_4
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Walk_5
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Walk_6
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Walk_7
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Walk_8
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Walk_9
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Walk_10
  exact hints_singleton_eq (T := x64Target) h_Walk_11

private theorem h_Search_0 :
    [Oracle.Amd64.Search.hint_kissat_preprocess, Oracle.Amd64.Search.hint_kissat_simplify] =
      chunksHints Amd64.Search.cert.part0.chunks := by
  t_kernel_rfl

private theorem h_Search_1 :
    [Oracle.Amd64.Search.hint_kissat_search] =
      chunksHints Amd64.Search.KissatSearch.cert.chunks := by
  t_kernel_rfl

private theorem h_Search_2 :
    [Oracle.Amd64.Search.hint_kissat_solve_bytes_seeded,
      Oracle.Amd64.Search.hint_kissat_solve_bytes] =
      chunksHints Amd64.Search.cert.part1.chunks := by
  t_kernel_rfl

theorem h_sub_Search :
    Oracle.Amd64.Search.hints =
      chunksHints (SegChunks.allChunks
      [Amd64.Search.cert.part0, Amd64.Search.KissatSearch.cert, Amd64.Search.cert.part1]) := by
  change
    [Oracle.Amd64.Search.hint_kissat_preprocess, Oracle.Amd64.Search.hint_kissat_simplify] ++
    ([Oracle.Amd64.Search.hint_kissat_search] ++
    [Oracle.Amd64.Search.hint_kissat_solve_bytes_seeded,
      Oracle.Amd64.Search.hint_kissat_solve_bytes]
    ) = _
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Search_0
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Search_1
  exact hints_singleton_eq (T := x64Target) h_Search_2

end LeanQbe.T.Amd64.KissatFidelityObjS7
