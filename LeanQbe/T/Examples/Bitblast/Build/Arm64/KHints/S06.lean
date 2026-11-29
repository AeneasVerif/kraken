/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Kitten
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Kitten
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Kitten.FullK6Init
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Kitten.FullK6Analyze
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Kitten.FullK512AddLiveM6
import LeanQbe.T.Examples.Bitblast.Build.CertHelpers
import LeanQbe.T.Examples.Bitblast.Build.CertElab

/-!
# Hint-Equality Shard `S06` for `Bitblast.Build.Arm64.KLinked`
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Build.Arm64.KHints.S06

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.Bitblast.Build.CertHelpers
open LeanQbe.T.Examples.Bitblast.Build.CertElab
open LeanQbe.T.Examples

private theorem h_hints_0 :
    [Kissat.Build.Oracle.Arm64.Kitten.hint_full_m6_max_v,
      Kissat.Build.Oracle.Arm64.Kitten.hint_full_k6_add_ticks] =
      chunksHints
        (Kissat.Build.Arm64.Kitten.cert.part0.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Kitten

private theorem h_hints_1 :
    [Kissat.Build.Oracle.Arm64.Kitten.hint_full_k6_init] =
      chunksHints
        (Kissat.Build.Arm64.Kitten.FullK6Init.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Kitten

private theorem h_hints_2 :
    [Kissat.Build.Oracle.Arm64.Kitten.hint_full_k6_watch,
      Kissat.Build.Oracle.Arm64.Kitten.hint_full_k6_assign,
      Kissat.Build.Oracle.Arm64.Kitten.hint_full_k6_add_clause,
      Kissat.Build.Oracle.Arm64.Kitten.hint_full_k6_mtf,
      Kissat.Build.Oracle.Arm64.Kitten.hint_full_k6_backtrack,
      Kissat.Build.Oracle.Arm64.Kitten.hint_full_k6_propagate,
      Kissat.Build.Oracle.Arm64.Kitten.hint_full_k6_ana_clause] =
      chunksHints
        (Kissat.Build.Arm64.Kitten.cert.part1.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Kitten

private theorem h_hints_3 :
    [Kissat.Build.Oracle.Arm64.Kitten.hint_full_k6_analyze] =
      chunksHints
        (Kissat.Build.Arm64.Kitten.FullK6Analyze.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Kitten

private theorem h_hints_4 :
    [Kissat.Build.Oracle.Arm64.Kitten.hint_full_k6_solve,
      Kissat.Build.Oracle.Arm64.Kitten.hint_full_k6_flip] =
      chunksHints
        (Kissat.Build.Arm64.Kitten.cert.part2.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Kitten

private theorem h_hints_5 :
    [Kissat.Build.Oracle.Arm64.Kitten.hint_full_k512_add_live_m6] =
      chunksHints
        (Kissat.Build.Arm64.Kitten.FullK512AddLiveM6.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Kitten

theorem hints_eq :
    Kissat.Build.Oracle.Arm64.Kitten.hints =
      chunksHints (SegChunks.allChunks [Kissat.Build.Arm64.Kitten.cert.part0,
        Kissat.Build.Arm64.Kitten.FullK6Init.cert, Kissat.Build.Arm64.Kitten.cert.part1,
        Kissat.Build.Arm64.Kitten.FullK6Analyze.cert, Kissat.Build.Arm64.Kitten.cert.part2,
        Kissat.Build.Arm64.Kitten.FullK512AddLiveM6.cert]) := by
  change
      [Kissat.Build.Oracle.Arm64.Kitten.hint_full_m6_max_v,
      Kissat.Build.Oracle.Arm64.Kitten.hint_full_k6_add_ticks] ++
      ([Kissat.Build.Oracle.Arm64.Kitten.hint_full_k6_init] ++
      ([Kissat.Build.Oracle.Arm64.Kitten.hint_full_k6_watch,
      Kissat.Build.Oracle.Arm64.Kitten.hint_full_k6_assign,
      Kissat.Build.Oracle.Arm64.Kitten.hint_full_k6_add_clause,
      Kissat.Build.Oracle.Arm64.Kitten.hint_full_k6_mtf,
      Kissat.Build.Oracle.Arm64.Kitten.hint_full_k6_backtrack,
      Kissat.Build.Oracle.Arm64.Kitten.hint_full_k6_propagate,
      Kissat.Build.Oracle.Arm64.Kitten.hint_full_k6_ana_clause] ++
      ([Kissat.Build.Oracle.Arm64.Kitten.hint_full_k6_analyze] ++
      ([Kissat.Build.Oracle.Arm64.Kitten.hint_full_k6_solve,
      Kissat.Build.Oracle.Arm64.Kitten.hint_full_k6_flip] ++
      [Kissat.Build.Oracle.Arm64.Kitten.hint_full_k512_add_live_m6])))) = _
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_hints_0
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_hints_1
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_hints_2
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_hints_3
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_hints_4
  exact hints_singleton_eq (T := armTarget) h_hints_5

end LeanQbe.T.Examples.Bitblast.Build.Arm64.KHints.S06
