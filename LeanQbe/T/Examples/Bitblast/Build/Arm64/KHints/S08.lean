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
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep.FullM6SweepUnits
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep.FullM6SweepClasses
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep.FullM6ElsAr
import LeanQbe.T.Examples.Bitblast.Build.CertHelpers
import LeanQbe.T.Examples.Bitblast.Build.CertElab

/-!
# Hint-Equality Shard `S08` for `Bitblast.Build.Arm64.KLinked`
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Build.Arm64.KHints.S08

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.Bitblast.Build.CertHelpers
open LeanQbe.T.Examples.Bitblast.Build.CertElab
open LeanQbe.T.Examples

private theorem h_s08_0 :
    [Kissat.Build.Oracle.Arm64.Sweep.hint_full_m6_sweep_rearm,
      Kissat.Build.Oracle.Arm64.Sweep.hint_full_m6_sweep_build_pht,
      Kissat.Build.Oracle.Arm64.Sweep.hint_full_m6_extract_pht,
      Kissat.Build.Oracle.Arm64.Sweep.hint_full_m6_refine_partition] =
      chunksHints
        (Kissat.Build.Arm64.Sweep.cert.part1.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Sweep

private theorem h_s08_1 :
    [Kissat.Build.Oracle.Arm64.Sweep.hint_full_m6_sweep_units] =
      chunksHints
        (Kissat.Build.Arm64.Sweep.FullM6SweepUnits.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Sweep

private theorem h_s08_2 :
    [Kissat.Build.Oracle.Arm64.Sweep.hint_full_m6_sweep_classes] =
      chunksHints
        (Kissat.Build.Arm64.Sweep.FullM6SweepClasses.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Sweep

private theorem h_s08_3 :
    [Kissat.Build.Oracle.Arm64.Sweep.hint_full_m6_els_ar] =
      chunksHints
        (Kissat.Build.Arm64.Sweep.FullM6ElsAr.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Sweep

private theorem h_s08_4 :
    [Kissat.Build.Oracle.Arm64.Sweep.hint_full_m6_els_lit,
      Kissat.Build.Oracle.Arm64.Sweep.hint_full_m6_dense_els] =
      chunksHints
        (Kissat.Build.Arm64.Sweep.cert.part2.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Sweep

@[expose] def lhs : List armIsa.Hints :=
  [Kissat.Build.Oracle.Arm64.Sweep.hint_full_m6_sweep_rearm,
    Kissat.Build.Oracle.Arm64.Sweep.hint_full_m6_sweep_build_pht,
    Kissat.Build.Oracle.Arm64.Sweep.hint_full_m6_extract_pht,
    Kissat.Build.Oracle.Arm64.Sweep.hint_full_m6_refine_partition,
    Kissat.Build.Oracle.Arm64.Sweep.hint_full_m6_sweep_units,
    Kissat.Build.Oracle.Arm64.Sweep.hint_full_m6_sweep_classes,
    Kissat.Build.Oracle.Arm64.Sweep.hint_full_m6_els_ar,
    Kissat.Build.Oracle.Arm64.Sweep.hint_full_m6_els_lit,
    Kissat.Build.Oracle.Arm64.Sweep.hint_full_m6_dense_els]

theorem s08_eq :
    lhs =
      chunksHints (SegChunks.allChunks [Kissat.Build.Arm64.Sweep.cert.part1,
        Kissat.Build.Arm64.Sweep.FullM6SweepUnits.cert,
        Kissat.Build.Arm64.Sweep.FullM6SweepClasses.cert,
        Kissat.Build.Arm64.Sweep.FullM6ElsAr.cert, Kissat.Build.Arm64.Sweep.cert.part2]) := by
  change
      [Kissat.Build.Oracle.Arm64.Sweep.hint_full_m6_sweep_rearm,
      Kissat.Build.Oracle.Arm64.Sweep.hint_full_m6_sweep_build_pht,
      Kissat.Build.Oracle.Arm64.Sweep.hint_full_m6_extract_pht,
      Kissat.Build.Oracle.Arm64.Sweep.hint_full_m6_refine_partition] ++
      ([Kissat.Build.Oracle.Arm64.Sweep.hint_full_m6_sweep_units] ++
      ([Kissat.Build.Oracle.Arm64.Sweep.hint_full_m6_sweep_classes] ++
      ([Kissat.Build.Oracle.Arm64.Sweep.hint_full_m6_els_ar] ++
      [Kissat.Build.Oracle.Arm64.Sweep.hint_full_m6_els_lit,
      Kissat.Build.Oracle.Arm64.Sweep.hint_full_m6_dense_els]))) = _
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_s08_0
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_s08_1
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_s08_2
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_s08_3
  exact hints_singleton_eq (T := armTarget) h_s08_4

end LeanQbe.T.Examples.Bitblast.Build.Arm64.KHints.S08
