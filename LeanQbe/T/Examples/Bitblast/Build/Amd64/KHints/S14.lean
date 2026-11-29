/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Reorder
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Reorder
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Reorder.FullReorderQueueM7
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Probe
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Probe
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Probe.FullProbeM6
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Walk
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Walk
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Search
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Search
import LeanQbe.T.Examples.Bitblast.Build.CertHelpers
import LeanQbe.T.Examples.Bitblast.Build.CertElab

/-!
# Hint-Equality Shard `S14` for `Bitblast.Build.Amd64.KLinked`
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Build.Amd64.KHints.S14

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.Bitblast.Build.CertHelpers
open LeanQbe.T.Examples.Bitblast.Build.CertElab
open LeanQbe.T.Examples

private theorem h_reord_0 :
    [Kissat.Build.Oracle.Amd64.Reorder.hint_full_reorder_sift_fid] =
      chunksHints
        (Kissat.Build.Amd64.Reorder.cert.part0.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Reorder

private theorem h_reord_1 :
    [Kissat.Build.Oracle.Amd64.Reorder.hint_full_reorder_queue_m7] =
      chunksHints
        (Kissat.Build.Amd64.Reorder.FullReorderQueueM7.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Reorder

private theorem h_reord_2 :
    [Kissat.Build.Oracle.Amd64.Reorder.hint_full_reorder_m6] =
      chunksHints
        (Kissat.Build.Amd64.Reorder.cert.part1.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Reorder

private theorem reord_eq :
    Kissat.Build.Oracle.Amd64.Reorder.hints =
      chunksHints (SegChunks.allChunks [Kissat.Build.Amd64.Reorder.cert.part0,
        Kissat.Build.Amd64.Reorder.FullReorderQueueM7.cert,
        Kissat.Build.Amd64.Reorder.cert.part1]) := by
  change
      [Kissat.Build.Oracle.Amd64.Reorder.hint_full_reorder_sift_fid] ++
      ([Kissat.Build.Oracle.Amd64.Reorder.hint_full_reorder_queue_m7] ++
      [Kissat.Build.Oracle.Amd64.Reorder.hint_full_reorder_m6]) = _
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_reord_0
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_reord_1
  exact hints_singleton_eq (T := x64Target) h_reord_2

private theorem h_prb_0 :
    [Kissat.Build.Oracle.Amd64.Probe.hint_full_probe_dticks_m6_hdr] =
      chunksHints
        (Kissat.Build.Amd64.Probe.cert.part0.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Probe

private theorem h_prb_1 :
    [Kissat.Build.Oracle.Amd64.Probe.hint_full_probe_m6] =
      chunksHints
        (Kissat.Build.Amd64.Probe.FullProbeM6.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Probe

private theorem prb_eq :
    Kissat.Build.Oracle.Amd64.Probe.hints =
      chunksHints (SegChunks.allChunks [Kissat.Build.Amd64.Probe.cert.part0,
        Kissat.Build.Amd64.Probe.FullProbeM6.cert]) := by
  change
      [Kissat.Build.Oracle.Amd64.Probe.hint_full_probe_dticks_m6_hdr] ++
      [Kissat.Build.Oracle.Amd64.Probe.hint_full_probe_m6] = _
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_prb_0
  exact hints_singleton_eq (T := x64Target) h_prb_1

private theorem h_Walk :
    LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Walk.hints =
      chunksHints LeanQbe.T.Examples.Kissat.Build.Amd64.Walk.cert.chunks := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Walk

private theorem h_Search :
    LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Search.hints =
      chunksHints LeanQbe.T.Examples.Kissat.Build.Amd64.Search.cert.chunks := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Search

@[expose] def lhs : List x64Isa.Hints :=
  LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Reorder.hints ++
  (LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Probe.hints ++
  (LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Walk.hints ++
  LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Search.hints))

theorem hints_eq :
    lhs =
      chunksHints (SegChunks.allChunks [Kissat.Build.Amd64.Reorder.cert.part0,
        Kissat.Build.Amd64.Reorder.FullReorderQueueM7.cert,
        Kissat.Build.Amd64.Reorder.cert.part1, Kissat.Build.Amd64.Probe.cert.part0,
        Kissat.Build.Amd64.Probe.FullProbeM6.cert,
        LeanQbe.T.Examples.Kissat.Build.Amd64.Walk.cert,
        LeanQbe.T.Examples.Kissat.Build.Amd64.Search.cert]) := by
  dsimp only [lhs]
  change _ =
      chunksHints (SegChunks.allChunks
        ([Kissat.Build.Amd64.Reorder.cert.part0,
          Kissat.Build.Amd64.Reorder.FullReorderQueueM7.cert,
          Kissat.Build.Amd64.Reorder.cert.part1] ++
        ([Kissat.Build.Amd64.Probe.cert.part0, Kissat.Build.Amd64.Probe.FullProbeM6.cert] ++
        [LeanQbe.T.Examples.Kissat.Build.Amd64.Walk.cert,
          LeanQbe.T.Examples.Kissat.Build.Amd64.Search.cert])))
  refine hints_append_allChunks (T := x64Target) ?_ ?_
  · exact reord_eq
  refine hints_append_allChunks (T := x64Target) ?_ ?_
  · exact prb_eq
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Walk
  exact hints_singleton_eq (T := x64Target) h_Search

end LeanQbe.T.Examples.Bitblast.Build.Amd64.KHints.S14
