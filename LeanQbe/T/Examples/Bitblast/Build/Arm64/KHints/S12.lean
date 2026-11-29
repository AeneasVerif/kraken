/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Definition
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Definition
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Definition.FullK6AnalyzeFid
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Definition.FullK6SolveFid
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Definition.FullK6CoreFid
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Definition.FullK6ExtractAndSolveFid
import LeanQbe.T.Examples.Bitblast.Build.CertHelpers
import LeanQbe.T.Examples.Bitblast.Build.CertElab

/-!
# Hint-Equality Shard `S12` for `Bitblast.Build.Arm64.KLinked`
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Build.Arm64.KHints.S12

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.Bitblast.Build.CertHelpers
open LeanQbe.T.Examples.Bitblast.Build.CertElab
open LeanQbe.T.Examples

private theorem h_s12_0 :
    [Kissat.Build.Oracle.Arm64.Definition.hint_full_bve_gates_m7,
      Kissat.Build.Oracle.Arm64.Definition.hint_full_bve_k6_mv_fid,
      Kissat.Build.Oracle.Arm64.Definition.hint_full_fid_k6_add_ticks,
      Kissat.Build.Oracle.Arm64.Definition.hint_full_k6_watch_fid,
      Kissat.Build.Oracle.Arm64.Definition.hint_full_k6_assign_fid,
      Kissat.Build.Oracle.Arm64.Definition.hint_full_k6_mtf_fid,
      Kissat.Build.Oracle.Arm64.Definition.hint_full_k6_backtrack_fid,
      Kissat.Build.Oracle.Arm64.Definition.hint_full_k6_prop_fid,
      Kissat.Build.Oracle.Arm64.Definition.hint_full_k6_ana_cl_fid] =
      chunksHints
        (Kissat.Build.Arm64.Definition.cert.part1.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Definition

private theorem h_s12_1 :
    [Kissat.Build.Oracle.Arm64.Definition.hint_full_k6_analyze_fid] =
      chunksHints
        (Kissat.Build.Arm64.Definition.FullK6AnalyzeFid.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Definition

private theorem h_s12_2 :
    [Kissat.Build.Oracle.Arm64.Definition.hint_full_k6_solve_fid] =
      chunksHints
        (Kissat.Build.Arm64.Definition.FullK6SolveFid.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Definition

private theorem h_s12_3 :
    [Kissat.Build.Oracle.Arm64.Definition.hint_full_k6_core_fid] =
      chunksHints
        (Kissat.Build.Arm64.Definition.FullK6CoreFid.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Definition

private theorem h_s12_4 :
    [Kissat.Build.Oracle.Arm64.Definition.hint_full_k6_extract_and_solve_fid] =
      chunksHints
        (Kissat.Build.Arm64.Definition.FullK6ExtractAndSolveFid.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Definition

private theorem h_s12_5 :
    [Kissat.Build.Oracle.Arm64.Definition.hint_full_bve_def_k6_fid,
      Kissat.Build.Oracle.Arm64.Definition.hint_full_bve_gates_fid] =
      chunksHints
        (Kissat.Build.Arm64.Definition.cert.part2.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Definition

@[expose] def lhs : List armIsa.Hints :=
  [Kissat.Build.Oracle.Arm64.Definition.hint_full_bve_gates_m7,
    Kissat.Build.Oracle.Arm64.Definition.hint_full_bve_k6_mv_fid,
    Kissat.Build.Oracle.Arm64.Definition.hint_full_fid_k6_add_ticks,
    Kissat.Build.Oracle.Arm64.Definition.hint_full_k6_watch_fid,
    Kissat.Build.Oracle.Arm64.Definition.hint_full_k6_assign_fid,
    Kissat.Build.Oracle.Arm64.Definition.hint_full_k6_mtf_fid,
    Kissat.Build.Oracle.Arm64.Definition.hint_full_k6_backtrack_fid,
    Kissat.Build.Oracle.Arm64.Definition.hint_full_k6_prop_fid,
    Kissat.Build.Oracle.Arm64.Definition.hint_full_k6_ana_cl_fid,
    Kissat.Build.Oracle.Arm64.Definition.hint_full_k6_analyze_fid,
    Kissat.Build.Oracle.Arm64.Definition.hint_full_k6_solve_fid,
    Kissat.Build.Oracle.Arm64.Definition.hint_full_k6_core_fid,
    Kissat.Build.Oracle.Arm64.Definition.hint_full_k6_extract_and_solve_fid,
    Kissat.Build.Oracle.Arm64.Definition.hint_full_bve_def_k6_fid,
    Kissat.Build.Oracle.Arm64.Definition.hint_full_bve_gates_fid]

theorem s12_eq :
    lhs =
      chunksHints (SegChunks.allChunks [Kissat.Build.Arm64.Definition.cert.part1,
        Kissat.Build.Arm64.Definition.FullK6AnalyzeFid.cert,
        Kissat.Build.Arm64.Definition.FullK6SolveFid.cert,
        Kissat.Build.Arm64.Definition.FullK6CoreFid.cert,
        Kissat.Build.Arm64.Definition.FullK6ExtractAndSolveFid.cert,
        Kissat.Build.Arm64.Definition.cert.part2]) := by
  change
      [Kissat.Build.Oracle.Arm64.Definition.hint_full_bve_gates_m7,
      Kissat.Build.Oracle.Arm64.Definition.hint_full_bve_k6_mv_fid,
      Kissat.Build.Oracle.Arm64.Definition.hint_full_fid_k6_add_ticks,
      Kissat.Build.Oracle.Arm64.Definition.hint_full_k6_watch_fid,
      Kissat.Build.Oracle.Arm64.Definition.hint_full_k6_assign_fid,
      Kissat.Build.Oracle.Arm64.Definition.hint_full_k6_mtf_fid,
      Kissat.Build.Oracle.Arm64.Definition.hint_full_k6_backtrack_fid,
      Kissat.Build.Oracle.Arm64.Definition.hint_full_k6_prop_fid,
      Kissat.Build.Oracle.Arm64.Definition.hint_full_k6_ana_cl_fid] ++
      ([Kissat.Build.Oracle.Arm64.Definition.hint_full_k6_analyze_fid] ++
      ([Kissat.Build.Oracle.Arm64.Definition.hint_full_k6_solve_fid] ++
      ([Kissat.Build.Oracle.Arm64.Definition.hint_full_k6_core_fid] ++
      ([Kissat.Build.Oracle.Arm64.Definition.hint_full_k6_extract_and_solve_fid] ++
      [Kissat.Build.Oracle.Arm64.Definition.hint_full_bve_def_k6_fid,
      Kissat.Build.Oracle.Arm64.Definition.hint_full_bve_gates_fid])))) = _
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_s12_0
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_s12_1
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_s12_2
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_s12_3
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_s12_4
  exact hints_singleton_eq (T := armTarget) h_s12_5

end LeanQbe.T.Examples.Bitblast.Build.Arm64.KHints.S12
