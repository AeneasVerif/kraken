/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Forward
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Forward
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Forward.FullFwdCheckClM7
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Forward.FullForwardSubM7
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Gates
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Gates
import LeanQbe.T.Examples.Bitblast.Build.CertHelpers
import LeanQbe.T.Examples.Bitblast.Build.CertElab

/-!
# Hint-Equality Shard `S10` for `Bitblast.Build.Arm64.KLinked`
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Build.Arm64.KHints.S10

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.Bitblast.Build.CertHelpers
open LeanQbe.T.Examples.Bitblast.Build.CertElab
open LeanQbe.T.Examples

private theorem h_fw10_0 :
    [Kissat.Build.Oracle.Arm64.Forward.hint_full_fwd_check_cl_m7] =
      chunksHints
        (Kissat.Build.Arm64.Forward.FullFwdCheckClM7.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Forward

private theorem h_fw10_1 :
    [Kissat.Build.Oracle.Arm64.Forward.hint_full_fwd_connect_subsumer_m7,
      Kissat.Build.Oracle.Arm64.Forward.hint_full_fwd_collect_sort_m7] =
      chunksHints
        (Kissat.Build.Arm64.Forward.cert.part2.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Forward

private theorem h_fw10_2 :
    [Kissat.Build.Oracle.Arm64.Forward.hint_full_forward_sub_m7] =
      chunksHints
        (Kissat.Build.Arm64.Forward.FullForwardSubM7.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Forward

@[expose] def fwLhs : List armIsa.Hints :=
  [Kissat.Build.Oracle.Arm64.Forward.hint_full_fwd_check_cl_m7,
    Kissat.Build.Oracle.Arm64.Forward.hint_full_fwd_connect_subsumer_m7,
    Kissat.Build.Oracle.Arm64.Forward.hint_full_fwd_collect_sort_m7,
    Kissat.Build.Oracle.Arm64.Forward.hint_full_forward_sub_m7]

private theorem fw10_eq :
    fwLhs =
      chunksHints (SegChunks.allChunks [Kissat.Build.Arm64.Forward.FullFwdCheckClM7.cert,
        Kissat.Build.Arm64.Forward.cert.part2,
        Kissat.Build.Arm64.Forward.FullForwardSubM7.cert]) := by
  change
      [Kissat.Build.Oracle.Arm64.Forward.hint_full_fwd_check_cl_m7] ++
      ([Kissat.Build.Oracle.Arm64.Forward.hint_full_fwd_connect_subsumer_m7,
      Kissat.Build.Oracle.Arm64.Forward.hint_full_fwd_collect_sort_m7] ++
      [Kissat.Build.Oracle.Arm64.Forward.hint_full_forward_sub_m7]) = _
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_fw10_0
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_fw10_1
  exact hints_singleton_eq (T := armTarget) h_fw10_2

private theorem h_Gates :
    LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Gates.hints =
      chunksHints LeanQbe.T.Examples.Kissat.Build.Arm64.Gates.cert.chunks := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Gates

@[expose] def lhs : List armIsa.Hints :=
  fwLhs ++
  LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Gates.hints

theorem hints_eq :
    lhs =
      chunksHints (SegChunks.allChunks [Kissat.Build.Arm64.Forward.FullFwdCheckClM7.cert,
        Kissat.Build.Arm64.Forward.cert.part2,
        Kissat.Build.Arm64.Forward.FullForwardSubM7.cert,
        LeanQbe.T.Examples.Kissat.Build.Arm64.Gates.cert]) := by
  dsimp only [lhs]
  change _ =
      chunksHints (SegChunks.allChunks
        ([Kissat.Build.Arm64.Forward.FullFwdCheckClM7.cert,
          Kissat.Build.Arm64.Forward.cert.part2,
          Kissat.Build.Arm64.Forward.FullForwardSubM7.cert] ++
        [LeanQbe.T.Examples.Kissat.Build.Arm64.Gates.cert]))
  refine hints_append_allChunks (T := armTarget) ?_ ?_
  · exact fw10_eq
  exact hints_singleton_eq (T := armTarget) h_Gates

end LeanQbe.T.Examples.Bitblast.Build.Arm64.KHints.S10
