/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Kitten
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Kitten
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Kitten.KittenInit
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Kitten.KittenAnalyze
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Kitten.KittenAddLiveClause
import LeanQbe.T.Examples.Bitblast.Build.CertHelpers
import LeanQbe.T.Examples.Bitblast.Build.CertElab

/-!
# Hint-Equality Shard `S06` for `Bitblast.Build.Amd64.KLinked`
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Build.Amd64.KHints.S06

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.Bitblast.Build.CertHelpers
open LeanQbe.T.Examples.Bitblast.Build.CertElab
open LeanQbe.T.Examples

private theorem h_hints_0 :
    [Kissat.Build.Oracle.Amd64.Kitten.hint_kitten_max_vars,
      Kissat.Build.Oracle.Amd64.Kitten.hint_kitten_add_ticks] =
      chunksHints
        (Kissat.Build.Amd64.Kitten.cert.part0.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Kitten

private theorem h_hints_1 :
    [Kissat.Build.Oracle.Amd64.Kitten.hint_kitten_init] =
      chunksHints
        (Kissat.Build.Amd64.Kitten.KittenInit.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Kitten

private theorem h_hints_2 :
    [Kissat.Build.Oracle.Amd64.Kitten.hint_kitten_watch_clause,
      Kissat.Build.Oracle.Amd64.Kitten.hint_kitten_assign,
      Kissat.Build.Oracle.Amd64.Kitten.hint_kitten_add_clause,
      Kissat.Build.Oracle.Amd64.Kitten.hint_kitten_move_to_front,
      Kissat.Build.Oracle.Amd64.Kitten.hint_kitten_backtrack,
      Kissat.Build.Oracle.Amd64.Kitten.hint_kitten_propagate,
      Kissat.Build.Oracle.Amd64.Kitten.hint_kitten_analyze_clause] =
      chunksHints
        (Kissat.Build.Amd64.Kitten.cert.part1.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Kitten

private theorem h_hints_3 :
    [Kissat.Build.Oracle.Amd64.Kitten.hint_kitten_analyze] =
      chunksHints
        (Kissat.Build.Amd64.Kitten.KittenAnalyze.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Kitten

private theorem h_hints_4 :
    [Kissat.Build.Oracle.Amd64.Kitten.hint_kitten_solve,
      Kissat.Build.Oracle.Amd64.Kitten.hint_kitten_flip_literal] =
      chunksHints
        (Kissat.Build.Amd64.Kitten.cert.part2.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Kitten

private theorem h_hints_5 :
    [Kissat.Build.Oracle.Amd64.Kitten.hint_kitten_add_live_clause] =
      chunksHints
        (Kissat.Build.Amd64.Kitten.KittenAddLiveClause.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Kitten

theorem hints_eq :
    Kissat.Build.Oracle.Amd64.Kitten.hints =
      chunksHints (SegChunks.allChunks [Kissat.Build.Amd64.Kitten.cert.part0,
        Kissat.Build.Amd64.Kitten.KittenInit.cert, Kissat.Build.Amd64.Kitten.cert.part1,
        Kissat.Build.Amd64.Kitten.KittenAnalyze.cert, Kissat.Build.Amd64.Kitten.cert.part2,
        Kissat.Build.Amd64.Kitten.KittenAddLiveClause.cert]) := by
  change
      [Kissat.Build.Oracle.Amd64.Kitten.hint_kitten_max_vars,
      Kissat.Build.Oracle.Amd64.Kitten.hint_kitten_add_ticks] ++
      ([Kissat.Build.Oracle.Amd64.Kitten.hint_kitten_init] ++
      ([Kissat.Build.Oracle.Amd64.Kitten.hint_kitten_watch_clause,
      Kissat.Build.Oracle.Amd64.Kitten.hint_kitten_assign,
      Kissat.Build.Oracle.Amd64.Kitten.hint_kitten_add_clause,
      Kissat.Build.Oracle.Amd64.Kitten.hint_kitten_move_to_front,
      Kissat.Build.Oracle.Amd64.Kitten.hint_kitten_backtrack,
      Kissat.Build.Oracle.Amd64.Kitten.hint_kitten_propagate,
      Kissat.Build.Oracle.Amd64.Kitten.hint_kitten_analyze_clause] ++
      ([Kissat.Build.Oracle.Amd64.Kitten.hint_kitten_analyze] ++
      ([Kissat.Build.Oracle.Amd64.Kitten.hint_kitten_solve,
      Kissat.Build.Oracle.Amd64.Kitten.hint_kitten_flip_literal] ++
      [Kissat.Build.Oracle.Amd64.Kitten.hint_kitten_add_live_clause])))) = _
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_hints_0
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_hints_1
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_hints_2
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_hints_3
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_hints_4
  exact hints_singleton_eq (T := x64Target) h_hints_5

end LeanQbe.T.Examples.Bitblast.Build.Amd64.KHints.S06
