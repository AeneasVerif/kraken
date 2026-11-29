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
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Eliminate.FullBveVarM7
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Factor
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Factor
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Factor.FullBvaConnectClausesFid
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Factor.FullBvaCommit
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
    [Kissat.Build.Oracle.Amd64.Eliminate.hint_full_bve_collect_m7,
      Kissat.Build.Oracle.Amd64.Eliminate.hint_full_bve_resolve_pair,
      Kissat.Build.Oracle.Amd64.Eliminate.hint_full_bve_weaken,
      Kissat.Build.Oracle.Amd64.Eliminate.hint_full_bve_commit_res,
      Kissat.Build.Oracle.Amd64.Eliminate.hint_full_bve_ext_need,
      Kissat.Build.Oracle.Amd64.Eliminate.hint_full_bve_weaken_unit_fid] =
      chunksHints
        (Kissat.Build.Amd64.Eliminate.cert.part0.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Eliminate

private theorem h_elim_1 :
    [Kissat.Build.Oracle.Amd64.Eliminate.hint_full_bve_var_m7] =
      chunksHints
        (Kissat.Build.Amd64.Eliminate.FullBveVarM7.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Eliminate

private theorem h_elim_2 :
    [Kissat.Build.Oracle.Amd64.Eliminate.hint_full_bve_var_key_m7,
      Kissat.Build.Oracle.Amd64.Eliminate.hint_full_bve_heap_up_m7,
      Kissat.Build.Oracle.Amd64.Eliminate.hint_full_bve_heap_down_m7,
      Kissat.Build.Oracle.Amd64.Eliminate.hint_full_bve_heap_push_m7,
      Kissat.Build.Oracle.Amd64.Eliminate.hint_full_bve_heap_pop_m7,
      Kissat.Build.Oracle.Amd64.Eliminate.hint_full_bve_collect_nbrs_m7,
      Kissat.Build.Oracle.Amd64.Eliminate.hint_full_elim_bve_m7,
      Kissat.Build.Oracle.Amd64.Eliminate.hint_full_has_elim_cands_fid,
      Kissat.Build.Oracle.Amd64.Eliminate.hint_full_eliminate_m6] =
      chunksHints
        (Kissat.Build.Amd64.Eliminate.cert.part1.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Eliminate

private theorem elim_eq :
    Kissat.Build.Oracle.Amd64.Eliminate.hints =
      chunksHints (SegChunks.allChunks [Kissat.Build.Amd64.Eliminate.cert.part0,
        Kissat.Build.Amd64.Eliminate.FullBveVarM7.cert,
        Kissat.Build.Amd64.Eliminate.cert.part1]) := by
  change
      [Kissat.Build.Oracle.Amd64.Eliminate.hint_full_bve_collect_m7,
      Kissat.Build.Oracle.Amd64.Eliminate.hint_full_bve_resolve_pair,
      Kissat.Build.Oracle.Amd64.Eliminate.hint_full_bve_weaken,
      Kissat.Build.Oracle.Amd64.Eliminate.hint_full_bve_commit_res,
      Kissat.Build.Oracle.Amd64.Eliminate.hint_full_bve_ext_need,
      Kissat.Build.Oracle.Amd64.Eliminate.hint_full_bve_weaken_unit_fid] ++
      ([Kissat.Build.Oracle.Amd64.Eliminate.hint_full_bve_var_m7] ++
      [Kissat.Build.Oracle.Amd64.Eliminate.hint_full_bve_var_key_m7,
      Kissat.Build.Oracle.Amd64.Eliminate.hint_full_bve_heap_up_m7,
      Kissat.Build.Oracle.Amd64.Eliminate.hint_full_bve_heap_down_m7,
      Kissat.Build.Oracle.Amd64.Eliminate.hint_full_bve_heap_push_m7,
      Kissat.Build.Oracle.Amd64.Eliminate.hint_full_bve_heap_pop_m7,
      Kissat.Build.Oracle.Amd64.Eliminate.hint_full_bve_collect_nbrs_m7,
      Kissat.Build.Oracle.Amd64.Eliminate.hint_full_elim_bve_m7,
      Kissat.Build.Oracle.Amd64.Eliminate.hint_full_has_elim_cands_fid,
      Kissat.Build.Oracle.Amd64.Eliminate.hint_full_eliminate_m6]) = _
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_elim_0
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_elim_1
  exact hints_singleton_eq (T := x64Target) h_elim_2

private theorem h_fact_0 :
    [Kissat.Build.Oracle.Amd64.Factor.hint_full_bva_steps_cap_fid,
      Kissat.Build.Oracle.Amd64.Factor.hint_full_bva_clines_fid,
      Kissat.Build.Oracle.Amd64.Factor.hint_full_fheap_up_fid,
      Kissat.Build.Oracle.Amd64.Factor.hint_full_fheap_down_fid,
      Kissat.Build.Oracle.Amd64.Factor.hint_full_bva_count_lit_deg_fid] =
      chunksHints
        (Kissat.Build.Amd64.Factor.cert.part0.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Factor

private theorem h_fact_1 :
    [Kissat.Build.Oracle.Amd64.Factor.hint_full_bva_connect_clauses_fid] =
      chunksHints
        (Kissat.Build.Amd64.Factor.FullBvaConnectClausesFid.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Factor

private theorem h_fact_2 :
    [Kissat.Build.Oracle.Amd64.Factor.hint_full_bva_match_large_bva_fid,
      Kissat.Build.Oracle.Amd64.Factor.hint_full_bva_scan_cands,
      Kissat.Build.Oracle.Amd64.Factor.hint_full_bva_pick_cand,
      Kissat.Build.Oracle.Amd64.Factor.hint_full_bva_filter_row] =
      chunksHints
        (Kissat.Build.Amd64.Factor.cert.part1.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Factor

private theorem h_fact_3 :
    [Kissat.Build.Oracle.Amd64.Factor.hint_full_bva_commit] =
      chunksHints
        (Kissat.Build.Amd64.Factor.FullBvaCommit.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Factor

private theorem h_fact_4 :
    [Kissat.Build.Oracle.Amd64.Factor.hint_full_bva_try_lit,
      Kissat.Build.Oracle.Amd64.Factor.hint_full_bva_upd_lit_fid,
      Kissat.Build.Oracle.Amd64.Factor.hint_full_factor,
      Kissat.Build.Oracle.Amd64.Factor.hint_full_has_factor_cands_fid] =
      chunksHints
        (Kissat.Build.Amd64.Factor.cert.part2.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Factor

private theorem fact_eq :
    Kissat.Build.Oracle.Amd64.Factor.hints =
      chunksHints (SegChunks.allChunks [Kissat.Build.Amd64.Factor.cert.part0,
        Kissat.Build.Amd64.Factor.FullBvaConnectClausesFid.cert,
        Kissat.Build.Amd64.Factor.cert.part1, Kissat.Build.Amd64.Factor.FullBvaCommit.cert,
        Kissat.Build.Amd64.Factor.cert.part2]) := by
  change
      [Kissat.Build.Oracle.Amd64.Factor.hint_full_bva_steps_cap_fid,
      Kissat.Build.Oracle.Amd64.Factor.hint_full_bva_clines_fid,
      Kissat.Build.Oracle.Amd64.Factor.hint_full_fheap_up_fid,
      Kissat.Build.Oracle.Amd64.Factor.hint_full_fheap_down_fid,
      Kissat.Build.Oracle.Amd64.Factor.hint_full_bva_count_lit_deg_fid] ++
      ([Kissat.Build.Oracle.Amd64.Factor.hint_full_bva_connect_clauses_fid] ++
      ([Kissat.Build.Oracle.Amd64.Factor.hint_full_bva_match_large_bva_fid,
      Kissat.Build.Oracle.Amd64.Factor.hint_full_bva_scan_cands,
      Kissat.Build.Oracle.Amd64.Factor.hint_full_bva_pick_cand,
      Kissat.Build.Oracle.Amd64.Factor.hint_full_bva_filter_row] ++
      ([Kissat.Build.Oracle.Amd64.Factor.hint_full_bva_commit] ++
      [Kissat.Build.Oracle.Amd64.Factor.hint_full_bva_try_lit,
      Kissat.Build.Oracle.Amd64.Factor.hint_full_bva_upd_lit_fid,
      Kissat.Build.Oracle.Amd64.Factor.hint_full_factor,
      Kissat.Build.Oracle.Amd64.Factor.hint_full_has_factor_cands_fid]))) = _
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
        Kissat.Build.Amd64.Eliminate.FullBveVarM7.cert,
        Kissat.Build.Amd64.Eliminate.cert.part1, Kissat.Build.Amd64.Factor.cert.part0,
        Kissat.Build.Amd64.Factor.FullBvaConnectClausesFid.cert,
        Kissat.Build.Amd64.Factor.cert.part1, Kissat.Build.Amd64.Factor.FullBvaCommit.cert,
        Kissat.Build.Amd64.Factor.cert.part2]) := by
  dsimp only [lhs]
  change _ =
      chunksHints (SegChunks.allChunks
        ([Kissat.Build.Amd64.Eliminate.cert.part0,
          Kissat.Build.Amd64.Eliminate.FullBveVarM7.cert,
          Kissat.Build.Amd64.Eliminate.cert.part1] ++
        [Kissat.Build.Amd64.Factor.cert.part0,
          Kissat.Build.Amd64.Factor.FullBvaConnectClausesFid.cert,
          Kissat.Build.Amd64.Factor.cert.part1,
          Kissat.Build.Amd64.Factor.FullBvaCommit.cert,
          Kissat.Build.Amd64.Factor.cert.part2]))
  refine hints_append_allChunks (T := x64Target) ?_ ?_
  · exact elim_eq
  exact fact_eq

end LeanQbe.T.Examples.Bitblast.Build.Amd64.KHints.S13
