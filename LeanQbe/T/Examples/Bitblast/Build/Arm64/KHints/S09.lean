/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Sweep
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep.KissatSweepVariable
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep.KissatSweepCollectCandidates
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep.KissatSweepVariables
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Forward
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Forward
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Forward.KissatForwardDenseRoundtrip
import LeanQbe.T.Examples.Bitblast.Build.CertHelpers
import LeanQbe.T.Examples.Bitblast.Build.CertElab

/-!
# Hint-Equality Shard `S09` for `Bitblast.Build.Arm64.KLinked`
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Build.Arm64.KHints.S09

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.Bitblast.Build.CertHelpers
open LeanQbe.T.Examples.Bitblast.Build.CertElab
open LeanQbe.T.Examples

private theorem h_sw9_0 :
    [Kissat.Build.Oracle.Arm64.Sweep.hint_kissat_sweep_variable] =
      chunksHints
        (Kissat.Build.Arm64.Sweep.KissatSweepVariable.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Sweep

private theorem h_sw9_1 :
    [Kissat.Build.Oracle.Arm64.Sweep.hint_kissat_sweep_candidate_sift] =
      chunksHints
        (Kissat.Build.Arm64.Sweep.cert.part2.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Sweep

private theorem h_sw9_2 :
    [Kissat.Build.Oracle.Arm64.Sweep.hint_kissat_sweep_collect_candidates] =
      chunksHints
        (Kissat.Build.Arm64.Sweep.KissatSweepCollectCandidates.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Sweep

private theorem h_sw9_3 :
    [Kissat.Build.Oracle.Arm64.Sweep.hint_kissat_sweep_variables] =
      chunksHints
        (Kissat.Build.Arm64.Sweep.KissatSweepVariables.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Sweep

private theorem h_sw9_4 :
    [Kissat.Build.Oracle.Arm64.Sweep.hint_kissat_sweep] =
      chunksHints
        (Kissat.Build.Arm64.Sweep.cert.part3.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Sweep

@[expose] def swLhs : List armIsa.Hints :=
  [Kissat.Build.Oracle.Arm64.Sweep.hint_kissat_sweep_variable,
    Kissat.Build.Oracle.Arm64.Sweep.hint_kissat_sweep_candidate_sift,
    Kissat.Build.Oracle.Arm64.Sweep.hint_kissat_sweep_collect_candidates,
    Kissat.Build.Oracle.Arm64.Sweep.hint_kissat_sweep_variables,
    Kissat.Build.Oracle.Arm64.Sweep.hint_kissat_sweep]

private theorem sw9_eq :
    swLhs =
      chunksHints (SegChunks.allChunks [Kissat.Build.Arm64.Sweep.KissatSweepVariable.cert,
        Kissat.Build.Arm64.Sweep.cert.part2,
        Kissat.Build.Arm64.Sweep.KissatSweepCollectCandidates.cert,
        Kissat.Build.Arm64.Sweep.KissatSweepVariables.cert,
        Kissat.Build.Arm64.Sweep.cert.part3]) := by
  change
      [Kissat.Build.Oracle.Arm64.Sweep.hint_kissat_sweep_variable] ++
      ([Kissat.Build.Oracle.Arm64.Sweep.hint_kissat_sweep_candidate_sift] ++
      ([Kissat.Build.Oracle.Arm64.Sweep.hint_kissat_sweep_collect_candidates] ++
      ([Kissat.Build.Oracle.Arm64.Sweep.hint_kissat_sweep_variables] ++
      [Kissat.Build.Oracle.Arm64.Sweep.hint_kissat_sweep]))) = _
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_sw9_0
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_sw9_1
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_sw9_2
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_sw9_3
  exact hints_singleton_eq (T := armTarget) h_sw9_4

private theorem h_fw9_0 :
    [Kissat.Build.Oracle.Arm64.Forward.hint_kissat_remove_duplicated_binaries,
      Kissat.Build.Oracle.Arm64.Forward.hint_kissat_forward_flush_large] =
      chunksHints
        (Kissat.Build.Arm64.Forward.cert.part0.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Forward

private theorem h_fw9_1 :
    [Kissat.Build.Oracle.Arm64.Forward.hint_kissat_forward_dense_roundtrip] =
      chunksHints
        (Kissat.Build.Arm64.Forward.KissatForwardDenseRoundtrip.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Forward

private theorem h_fw9_2 :
    [Kissat.Build.Oracle.Arm64.Forward.hint_kissat_forward_reconnect_irredundant,
      Kissat.Build.Oracle.Arm64.Forward.hint_kissat_forward_scan_literal] =
      chunksHints
        (Kissat.Build.Arm64.Forward.cert.part1.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Forward

@[expose] def fwLhs : List armIsa.Hints :=
  [Kissat.Build.Oracle.Arm64.Forward.hint_kissat_remove_duplicated_binaries,
    Kissat.Build.Oracle.Arm64.Forward.hint_kissat_forward_flush_large,
    Kissat.Build.Oracle.Arm64.Forward.hint_kissat_forward_dense_roundtrip,
    Kissat.Build.Oracle.Arm64.Forward.hint_kissat_forward_reconnect_irredundant,
    Kissat.Build.Oracle.Arm64.Forward.hint_kissat_forward_scan_literal]

private theorem fw9_eq :
    fwLhs =
      chunksHints (SegChunks.allChunks [Kissat.Build.Arm64.Forward.cert.part0,
        Kissat.Build.Arm64.Forward.KissatForwardDenseRoundtrip.cert,
        Kissat.Build.Arm64.Forward.cert.part1]) := by
  change
      [Kissat.Build.Oracle.Arm64.Forward.hint_kissat_remove_duplicated_binaries,
      Kissat.Build.Oracle.Arm64.Forward.hint_kissat_forward_flush_large] ++
      ([Kissat.Build.Oracle.Arm64.Forward.hint_kissat_forward_dense_roundtrip] ++
      [Kissat.Build.Oracle.Arm64.Forward.hint_kissat_forward_reconnect_irredundant,
      Kissat.Build.Oracle.Arm64.Forward.hint_kissat_forward_scan_literal]) = _
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_fw9_0
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_fw9_1
  exact hints_singleton_eq (T := armTarget) h_fw9_2

@[expose] def lhs : List armIsa.Hints := swLhs ++ fwLhs

theorem hints_eq :
    lhs =
      chunksHints (SegChunks.allChunks [Kissat.Build.Arm64.Sweep.KissatSweepVariable.cert,
        Kissat.Build.Arm64.Sweep.cert.part2,
        Kissat.Build.Arm64.Sweep.KissatSweepCollectCandidates.cert,
        Kissat.Build.Arm64.Sweep.KissatSweepVariables.cert,
        Kissat.Build.Arm64.Sweep.cert.part3, Kissat.Build.Arm64.Forward.cert.part0,
        Kissat.Build.Arm64.Forward.KissatForwardDenseRoundtrip.cert,
        Kissat.Build.Arm64.Forward.cert.part1]) := by
  dsimp only [lhs]
  change _ =
      chunksHints (SegChunks.allChunks
        ([Kissat.Build.Arm64.Sweep.KissatSweepVariable.cert,
          Kissat.Build.Arm64.Sweep.cert.part2,
          Kissat.Build.Arm64.Sweep.KissatSweepCollectCandidates.cert,
          Kissat.Build.Arm64.Sweep.KissatSweepVariables.cert,
          Kissat.Build.Arm64.Sweep.cert.part3] ++
        [Kissat.Build.Arm64.Forward.cert.part0,
          Kissat.Build.Arm64.Forward.KissatForwardDenseRoundtrip.cert,
          Kissat.Build.Arm64.Forward.cert.part1]))
  refine hints_append_allChunks (T := armTarget) ?_ ?_
  · exact sw9_eq
  exact fw9_eq

end LeanQbe.T.Examples.Bitblast.Build.Arm64.KHints.S09
