/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Reorder
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Reorder
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Reorder.KissatReorderImpl
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Probe
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Probe
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Probe.KissatProbe
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Walk
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Walk
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Walk.KissatWalkPickLiteral
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Search
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Search
import LeanQbe.T.Examples.Bitblast.Build.CertHelpers
import LeanQbe.T.Examples.Bitblast.Build.CertElab

/-!
# Hint-Equality Shard `S14` for `Bitblast.Build.Arm64.KLinked`
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Build.Arm64.KHints.S14

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.Bitblast.Build.CertHelpers
open LeanQbe.T.Examples.Bitblast.Build.CertElab
open LeanQbe.T.Examples

private theorem h_reord_0 :
    [Kissat.Build.Oracle.Arm64.Reorder.hint_kissat_reorder_sift] =
      chunksHints
        (Kissat.Build.Arm64.Reorder.cert.part0.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Reorder

private theorem h_reord_1 :
    [Kissat.Build.Oracle.Arm64.Reorder.hint_kissat_reorder_impl] =
      chunksHints
        (Kissat.Build.Arm64.Reorder.KissatReorderImpl.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Reorder

private theorem h_reord_2 :
    [Kissat.Build.Oracle.Arm64.Reorder.hint_kissat_reorder] =
      chunksHints
        (Kissat.Build.Arm64.Reorder.cert.part1.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Reorder

private theorem reord_eq :
    Kissat.Build.Oracle.Arm64.Reorder.hints =
      chunksHints (SegChunks.allChunks [Kissat.Build.Arm64.Reorder.cert.part0,
        Kissat.Build.Arm64.Reorder.KissatReorderImpl.cert,
        Kissat.Build.Arm64.Reorder.cert.part1]) := by
  change
      [Kissat.Build.Oracle.Arm64.Reorder.hint_kissat_reorder_sift] ++
      ([Kissat.Build.Oracle.Arm64.Reorder.hint_kissat_reorder_impl] ++
      [Kissat.Build.Oracle.Arm64.Reorder.hint_kissat_reorder]) = _
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_reord_0
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_reord_1
  exact hints_singleton_eq (T := armTarget) h_reord_2

private theorem h_prb_0 :
    [Kissat.Build.Oracle.Arm64.Probe.hint_kissat_probe_delta_ticks] =
      chunksHints
        (Kissat.Build.Arm64.Probe.cert.part0.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Probe

private theorem h_prb_1 :
    [Kissat.Build.Oracle.Arm64.Probe.hint_kissat_probe] =
      chunksHints
        (Kissat.Build.Arm64.Probe.KissatProbe.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Probe

private theorem prb_eq :
    Kissat.Build.Oracle.Arm64.Probe.hints =
      chunksHints (SegChunks.allChunks [Kissat.Build.Arm64.Probe.cert.part0,
        Kissat.Build.Arm64.Probe.KissatProbe.cert]) := by
  change
      [Kissat.Build.Oracle.Arm64.Probe.hint_kissat_probe_delta_ticks] ++
      [Kissat.Build.Oracle.Arm64.Probe.hint_kissat_probe] = _
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_prb_0
  exact hints_singleton_eq (T := armTarget) h_prb_1

private theorem h_walk_0 :
    [Kissat.Build.Oracle.Arm64.Walk.hint_kissat_walk_fit_cbval,
      Kissat.Build.Oracle.Arm64.Walk.hint_kissat_walk_effort,
      Kissat.Build.Oracle.Arm64.Walk.hint_kissat_walk_init_values,
      Kissat.Build.Oracle.Arm64.Walk.hint_kissat_walk_collect_clauses,
      Kissat.Build.Oracle.Arm64.Walk.hint_kissat_walk_connect_occurrences,
      Kissat.Build.Oracle.Arm64.Walk.hint_kissat_walk_break_value] =
      chunksHints
        (Kissat.Build.Arm64.Walk.cert.part0.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Walk

private theorem h_walk_1 :
    [Kissat.Build.Oracle.Arm64.Walk.hint_kissat_walk_pick_literal] =
      chunksHints
        (Kissat.Build.Arm64.Walk.KissatWalkPickLiteral.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Walk

private theorem h_walk_2 :
    [Kissat.Build.Oracle.Arm64.Walk.hint_kissat_walk_flip_literal,
      Kissat.Build.Oracle.Arm64.Walk.hint_kissat_walk_save_minimum,
      Kissat.Build.Oracle.Arm64.Walk.hint_kissat_walk_run,
      Kissat.Build.Oracle.Arm64.Walk.hint_kissat_warmup,
      Kissat.Build.Oracle.Arm64.Walk.hint_kissat_walk,
      Kissat.Build.Oracle.Arm64.Walk.hint_kissat_rephase] =
      chunksHints
        (Kissat.Build.Arm64.Walk.cert.part1.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Walk

private theorem walk_eq :
    Kissat.Build.Oracle.Arm64.Walk.hints =
      chunksHints (SegChunks.allChunks [Kissat.Build.Arm64.Walk.cert.part0,
        Kissat.Build.Arm64.Walk.KissatWalkPickLiteral.cert,
        Kissat.Build.Arm64.Walk.cert.part1]) := by
  change
      [Kissat.Build.Oracle.Arm64.Walk.hint_kissat_walk_fit_cbval,
      Kissat.Build.Oracle.Arm64.Walk.hint_kissat_walk_effort,
      Kissat.Build.Oracle.Arm64.Walk.hint_kissat_walk_init_values,
      Kissat.Build.Oracle.Arm64.Walk.hint_kissat_walk_collect_clauses,
      Kissat.Build.Oracle.Arm64.Walk.hint_kissat_walk_connect_occurrences,
      Kissat.Build.Oracle.Arm64.Walk.hint_kissat_walk_break_value] ++
      ([Kissat.Build.Oracle.Arm64.Walk.hint_kissat_walk_pick_literal] ++
      [Kissat.Build.Oracle.Arm64.Walk.hint_kissat_walk_flip_literal,
      Kissat.Build.Oracle.Arm64.Walk.hint_kissat_walk_save_minimum,
      Kissat.Build.Oracle.Arm64.Walk.hint_kissat_walk_run,
      Kissat.Build.Oracle.Arm64.Walk.hint_kissat_warmup,
      Kissat.Build.Oracle.Arm64.Walk.hint_kissat_walk,
      Kissat.Build.Oracle.Arm64.Walk.hint_kissat_rephase]) = _
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_walk_0
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_walk_1
  exact hints_singleton_eq (T := armTarget) h_walk_2

private theorem h_Search :
    LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Search.hints =
      chunksHints LeanQbe.T.Examples.Kissat.Build.Arm64.Search.cert.chunks := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Search

@[expose] def lhs : List armIsa.Hints :=
  LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Reorder.hints ++
  (LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Probe.hints ++
  (LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Walk.hints ++
  LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Search.hints))

theorem hints_eq :
    lhs =
      chunksHints (SegChunks.allChunks [Kissat.Build.Arm64.Reorder.cert.part0,
        Kissat.Build.Arm64.Reorder.KissatReorderImpl.cert,
        Kissat.Build.Arm64.Reorder.cert.part1, Kissat.Build.Arm64.Probe.cert.part0,
        Kissat.Build.Arm64.Probe.KissatProbe.cert,
        LeanQbe.T.Examples.Kissat.Build.Arm64.Walk.cert.part0,
        LeanQbe.T.Examples.Kissat.Build.Arm64.Walk.KissatWalkPickLiteral.cert,
        LeanQbe.T.Examples.Kissat.Build.Arm64.Walk.cert.part1,
        LeanQbe.T.Examples.Kissat.Build.Arm64.Search.cert]) := by
  dsimp only [lhs]
  change _ =
      chunksHints (SegChunks.allChunks
        ([Kissat.Build.Arm64.Reorder.cert.part0,
          Kissat.Build.Arm64.Reorder.KissatReorderImpl.cert,
          Kissat.Build.Arm64.Reorder.cert.part1] ++
        ([Kissat.Build.Arm64.Probe.cert.part0, Kissat.Build.Arm64.Probe.KissatProbe.cert] ++
        ([LeanQbe.T.Examples.Kissat.Build.Arm64.Walk.cert.part0,
          LeanQbe.T.Examples.Kissat.Build.Arm64.Walk.KissatWalkPickLiteral.cert,
          LeanQbe.T.Examples.Kissat.Build.Arm64.Walk.cert.part1] ++
        [LeanQbe.T.Examples.Kissat.Build.Arm64.Search.cert]))))
  refine hints_append_allChunks (T := armTarget) ?_ ?_
  · exact reord_eq
  refine hints_append_allChunks (T := armTarget) ?_ ?_
  · exact prb_eq
  refine hints_append_allChunks (T := armTarget) ?_ ?_
  · exact walk_eq
  exact hints_singleton_eq (T := armTarget) h_Search

end LeanQbe.T.Examples.Bitblast.Build.Arm64.KHints.S14
