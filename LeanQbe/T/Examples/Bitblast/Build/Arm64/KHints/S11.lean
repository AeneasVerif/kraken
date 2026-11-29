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
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Definition.FullK6AnalyzeM7
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Definition.FullK6SolveM7
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Definition.FullK6CoreM7
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Definition.FullBveCertifyUnitFid
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Definition.FullBveDefK6M7
import LeanQbe.T.Examples.Bitblast.Build.CertHelpers
import LeanQbe.T.Examples.Bitblast.Build.CertElab

/-!
# Hint-Equality Shard `S11` for `Bitblast.Build.Arm64.KLinked`
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Build.Arm64.KHints.S11

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.Bitblast.Build.CertHelpers
open LeanQbe.T.Examples.Bitblast.Build.CertElab
open LeanQbe.T.Examples

private theorem h_s11_0 :
    [Kissat.Build.Oracle.Arm64.Definition.hint_full_k6_watch_m7,
      Kissat.Build.Oracle.Arm64.Definition.hint_full_k6_assign_m7,
      Kissat.Build.Oracle.Arm64.Definition.hint_full_k6_mtf_m7,
      Kissat.Build.Oracle.Arm64.Definition.hint_full_k6_backtrack_m7,
      Kissat.Build.Oracle.Arm64.Definition.hint_full_k6_prop_m7,
      Kissat.Build.Oracle.Arm64.Definition.hint_full_k6_ana_cl_m7] =
      chunksHints
        (Kissat.Build.Arm64.Definition.cert.part0.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Definition

private theorem h_s11_1 :
    [Kissat.Build.Oracle.Arm64.Definition.hint_full_k6_analyze_m7] =
      chunksHints
        (Kissat.Build.Arm64.Definition.FullK6AnalyzeM7.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Definition

private theorem h_s11_2 :
    [Kissat.Build.Oracle.Arm64.Definition.hint_full_k6_solve_m7] =
      chunksHints
        (Kissat.Build.Arm64.Definition.FullK6SolveM7.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Definition

private theorem h_s11_3 :
    [Kissat.Build.Oracle.Arm64.Definition.hint_full_k6_core_m7] =
      chunksHints
        (Kissat.Build.Arm64.Definition.FullK6CoreM7.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Definition

private theorem h_s11_4 :
    [Kissat.Build.Oracle.Arm64.Definition.hint_full_bve_certify_unit_fid] =
      chunksHints
        (Kissat.Build.Arm64.Definition.FullBveCertifyUnitFid.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Definition

private theorem h_s11_5 :
    [Kissat.Build.Oracle.Arm64.Definition.hint_full_bve_def_k6_m7] =
      chunksHints
        (Kissat.Build.Arm64.Definition.FullBveDefK6M7.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Definition

@[expose] def lhs : List armIsa.Hints :=
  [Kissat.Build.Oracle.Arm64.Definition.hint_full_k6_watch_m7,
    Kissat.Build.Oracle.Arm64.Definition.hint_full_k6_assign_m7,
    Kissat.Build.Oracle.Arm64.Definition.hint_full_k6_mtf_m7,
    Kissat.Build.Oracle.Arm64.Definition.hint_full_k6_backtrack_m7,
    Kissat.Build.Oracle.Arm64.Definition.hint_full_k6_prop_m7,
    Kissat.Build.Oracle.Arm64.Definition.hint_full_k6_ana_cl_m7,
    Kissat.Build.Oracle.Arm64.Definition.hint_full_k6_analyze_m7,
    Kissat.Build.Oracle.Arm64.Definition.hint_full_k6_solve_m7,
    Kissat.Build.Oracle.Arm64.Definition.hint_full_k6_core_m7,
    Kissat.Build.Oracle.Arm64.Definition.hint_full_bve_certify_unit_fid,
    Kissat.Build.Oracle.Arm64.Definition.hint_full_bve_def_k6_m7]

theorem s11_eq :
    lhs =
      chunksHints (SegChunks.allChunks [Kissat.Build.Arm64.Definition.cert.part0,
        Kissat.Build.Arm64.Definition.FullK6AnalyzeM7.cert,
        Kissat.Build.Arm64.Definition.FullK6SolveM7.cert,
        Kissat.Build.Arm64.Definition.FullK6CoreM7.cert,
        Kissat.Build.Arm64.Definition.FullBveCertifyUnitFid.cert,
        Kissat.Build.Arm64.Definition.FullBveDefK6M7.cert]) := by
  change
      [Kissat.Build.Oracle.Arm64.Definition.hint_full_k6_watch_m7,
      Kissat.Build.Oracle.Arm64.Definition.hint_full_k6_assign_m7,
      Kissat.Build.Oracle.Arm64.Definition.hint_full_k6_mtf_m7,
      Kissat.Build.Oracle.Arm64.Definition.hint_full_k6_backtrack_m7,
      Kissat.Build.Oracle.Arm64.Definition.hint_full_k6_prop_m7,
      Kissat.Build.Oracle.Arm64.Definition.hint_full_k6_ana_cl_m7] ++
      ([Kissat.Build.Oracle.Arm64.Definition.hint_full_k6_analyze_m7] ++
      ([Kissat.Build.Oracle.Arm64.Definition.hint_full_k6_solve_m7] ++
      ([Kissat.Build.Oracle.Arm64.Definition.hint_full_k6_core_m7] ++
      ([Kissat.Build.Oracle.Arm64.Definition.hint_full_bve_certify_unit_fid] ++
      [Kissat.Build.Oracle.Arm64.Definition.hint_full_bve_def_k6_m7])))) = _
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_s11_0
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_s11_1
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_s11_2
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_s11_3
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_s11_4
  exact hints_singleton_eq (T := armTarget) h_s11_5

end LeanQbe.T.Examples.Bitblast.Build.Arm64.KHints.S11
