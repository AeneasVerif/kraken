/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Float64
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Float64
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Dimacs
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Dimacs
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Limits
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Limits
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Arena
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Arena
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Watch
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Watch
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Heap
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Heap
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Backtrack
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Backtrack
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Clause
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Clause
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Tiers
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Tiers
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Bump
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Bump
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Internal
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Internal
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.PropSearch
public import LeanQbe.T.Examples.Kissat.Build.Amd64.PropSearch
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Parse
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Parse
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Collect
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Collect
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Compact
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Compact
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Reduce
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Reduce
import LeanQbe.T.Examples.Bitblast.Build.CertHelpers
import LeanQbe.T.Examples.Bitblast.Build.CertElab

/-!
# Hint-Equality Shard `S00` for `Bitblast.Build.Amd64.KLinked`
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Build.Amd64.KHints.S00

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.Bitblast.Build.CertHelpers
open LeanQbe.T.Examples.Bitblast.Build.CertElab
open LeanQbe.T.Examples

private theorem h_Float64 :
    LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Float64.hints =
      chunksHints LeanQbe.T.Examples.Kissat.Build.Amd64.Float64.cert.chunks := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Float64

private theorem h_Dimacs :
    LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Dimacs.hints =
      chunksHints LeanQbe.T.Examples.Kissat.Build.Amd64.Dimacs.cert.chunks := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Dimacs

private theorem h_Limits :
    LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Limits.hints =
      chunksHints LeanQbe.T.Examples.Kissat.Build.Amd64.Limits.cert.chunks := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Limits

private theorem h_Arena :
    LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Arena.hints =
      chunksHints LeanQbe.T.Examples.Kissat.Build.Amd64.Arena.cert.chunks := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Arena

private theorem h_Watch :
    LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Watch.hints =
      chunksHints LeanQbe.T.Examples.Kissat.Build.Amd64.Watch.cert.chunks := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Watch

private theorem h_Heap :
    LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Heap.hints =
      chunksHints LeanQbe.T.Examples.Kissat.Build.Amd64.Heap.cert.chunks := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Heap

private theorem h_Backtrack :
    LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Backtrack.hints =
      chunksHints LeanQbe.T.Examples.Kissat.Build.Amd64.Backtrack.cert.chunks := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Backtrack

private theorem h_Clause :
    LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Clause.hints =
      chunksHints LeanQbe.T.Examples.Kissat.Build.Amd64.Clause.cert.chunks := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Clause

private theorem h_Tiers :
    LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Tiers.hints =
      chunksHints LeanQbe.T.Examples.Kissat.Build.Amd64.Tiers.cert.chunks := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Tiers

private theorem h_Bump :
    LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Bump.hints =
      chunksHints LeanQbe.T.Examples.Kissat.Build.Amd64.Bump.cert.chunks := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Bump

private theorem h_Internal :
    LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Internal.hints =
      chunksHints LeanQbe.T.Examples.Kissat.Build.Amd64.Internal.cert.chunks := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Internal

private theorem h_PropSearch :
    LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.PropSearch.hints =
      chunksHints LeanQbe.T.Examples.Kissat.Build.Amd64.PropSearch.cert.chunks := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.PropSearch

private theorem h_Parse :
    LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Parse.hints =
      chunksHints LeanQbe.T.Examples.Kissat.Build.Amd64.Parse.cert.chunks := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Parse

private theorem h_Collect :
    LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Collect.hints =
      chunksHints LeanQbe.T.Examples.Kissat.Build.Amd64.Collect.cert.chunks := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Collect

private theorem h_Compact :
    LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Compact.hints =
      chunksHints LeanQbe.T.Examples.Kissat.Build.Amd64.Compact.cert.chunks := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Compact

private theorem h_Reduce :
    LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Reduce.hints =
      chunksHints LeanQbe.T.Examples.Kissat.Build.Amd64.Reduce.cert.chunks := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Reduce

@[expose] def lhs : List x64Isa.Hints :=
  LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Float64.hints ++
  (LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Dimacs.hints ++
  (LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Limits.hints ++
  (LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Arena.hints ++
  (LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Watch.hints ++
  (LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Heap.hints ++
  (LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Backtrack.hints ++
  (LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Clause.hints ++
  (LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Tiers.hints ++
  (LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Bump.hints ++
  (LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Internal.hints ++
  (LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.PropSearch.hints ++
  (LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Parse.hints ++
  (LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Collect.hints ++
  (LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Compact.hints ++
  LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Reduce.hints))))))))))))))

theorem hints_eq :
    lhs =
      chunksHints (SegChunks.allChunks [LeanQbe.T.Examples.Kissat.Build.Amd64.Float64.cert,
        LeanQbe.T.Examples.Kissat.Build.Amd64.Dimacs.cert,
        LeanQbe.T.Examples.Kissat.Build.Amd64.Limits.cert,
        LeanQbe.T.Examples.Kissat.Build.Amd64.Arena.cert,
        LeanQbe.T.Examples.Kissat.Build.Amd64.Watch.cert,
        LeanQbe.T.Examples.Kissat.Build.Amd64.Heap.cert,
        LeanQbe.T.Examples.Kissat.Build.Amd64.Backtrack.cert,
        LeanQbe.T.Examples.Kissat.Build.Amd64.Clause.cert,
        LeanQbe.T.Examples.Kissat.Build.Amd64.Tiers.cert,
        LeanQbe.T.Examples.Kissat.Build.Amd64.Bump.cert,
        LeanQbe.T.Examples.Kissat.Build.Amd64.Internal.cert,
        LeanQbe.T.Examples.Kissat.Build.Amd64.PropSearch.cert,
        LeanQbe.T.Examples.Kissat.Build.Amd64.Parse.cert,
        LeanQbe.T.Examples.Kissat.Build.Amd64.Collect.cert,
        LeanQbe.T.Examples.Kissat.Build.Amd64.Compact.cert,
        LeanQbe.T.Examples.Kissat.Build.Amd64.Reduce.cert]) := by
  dsimp only [lhs]
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Float64
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Dimacs
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Limits
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Arena
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Watch
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Heap
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Backtrack
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Clause
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Tiers
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Bump
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Internal
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_PropSearch
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Parse
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Collect
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Compact
  exact hints_singleton_eq (T := x64Target) h_Reduce

end LeanQbe.T.Examples.Bitblast.Build.Amd64.KHints.S00
