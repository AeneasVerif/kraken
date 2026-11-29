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
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep.FullM6SweepCone
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep.FullM6SweepFlipRound
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep.FullM6SweepSim
import LeanQbe.T.Examples.Bitblast.Build.CertHelpers
import LeanQbe.T.Examples.Bitblast.Build.CertElab

/-!
# Hint-Equality Shard `S07` for `Bitblast.Build.Arm64.KLinked`
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Build.Arm64.KHints.S07

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.Bitblast.Build.CertHelpers
open LeanQbe.T.Examples.Bitblast.Build.CertElab
open LeanQbe.T.Examples

private theorem h_s07_0 :
    [Kissat.Build.Oracle.Arm64.Sweep.hint_full_m6_sweep_cone] =
      chunksHints
        (Kissat.Build.Arm64.Sweep.FullM6SweepCone.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Sweep

private theorem h_s07_1 :
    [Kissat.Build.Oracle.Arm64.Sweep.hint_full_m6_sweep_refine_sig,
      Kissat.Build.Oracle.Arm64.Sweep.hint_full_m6_sweep_rand_phases,
      Kissat.Build.Oracle.Arm64.Sweep.hint_full_m6_sweep_solve] =
      chunksHints
        (Kissat.Build.Arm64.Sweep.cert.part0.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Sweep

private theorem h_s07_2 :
    [Kissat.Build.Oracle.Arm64.Sweep.hint_full_m6_sweep_flip_round] =
      chunksHints
        (Kissat.Build.Arm64.Sweep.FullM6SweepFlipRound.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Sweep

private theorem h_s07_3 :
    [Kissat.Build.Oracle.Arm64.Sweep.hint_full_m6_sweep_sim] =
      chunksHints
        (Kissat.Build.Arm64.Sweep.FullM6SweepSim.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Sweep

@[expose] def lhs : List armIsa.Hints :=
  [Kissat.Build.Oracle.Arm64.Sweep.hint_full_m6_sweep_cone,
    Kissat.Build.Oracle.Arm64.Sweep.hint_full_m6_sweep_refine_sig,
    Kissat.Build.Oracle.Arm64.Sweep.hint_full_m6_sweep_rand_phases,
    Kissat.Build.Oracle.Arm64.Sweep.hint_full_m6_sweep_solve,
    Kissat.Build.Oracle.Arm64.Sweep.hint_full_m6_sweep_flip_round,
    Kissat.Build.Oracle.Arm64.Sweep.hint_full_m6_sweep_sim]

theorem s07_eq :
    lhs =
      chunksHints (SegChunks.allChunks [Kissat.Build.Arm64.Sweep.FullM6SweepCone.cert,
        Kissat.Build.Arm64.Sweep.cert.part0,
        Kissat.Build.Arm64.Sweep.FullM6SweepFlipRound.cert,
        Kissat.Build.Arm64.Sweep.FullM6SweepSim.cert]) := by
  change
      [Kissat.Build.Oracle.Arm64.Sweep.hint_full_m6_sweep_cone] ++
      ([Kissat.Build.Oracle.Arm64.Sweep.hint_full_m6_sweep_refine_sig,
      Kissat.Build.Oracle.Arm64.Sweep.hint_full_m6_sweep_rand_phases,
      Kissat.Build.Oracle.Arm64.Sweep.hint_full_m6_sweep_solve] ++
      ([Kissat.Build.Oracle.Arm64.Sweep.hint_full_m6_sweep_flip_round] ++
      [Kissat.Build.Oracle.Arm64.Sweep.hint_full_m6_sweep_sim])) = _
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_s07_0
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_s07_1
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_s07_2
  exact hints_singleton_eq (T := armTarget) h_s07_3

end LeanQbe.T.Examples.Bitblast.Build.Arm64.KHints.S07
