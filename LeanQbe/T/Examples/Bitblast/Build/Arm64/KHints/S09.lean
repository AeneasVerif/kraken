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
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep.FullM6SweepVar
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep.FullM6SweepVars
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Forward
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Forward
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Forward.FullDenseBinRoundtripFid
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
    [Kissat.Build.Oracle.Arm64.Sweep.hint_full_m6_sweep_var] =
      chunksHints
        (Kissat.Build.Arm64.Sweep.FullM6SweepVar.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Sweep

private theorem h_sw9_1 :
    [Kissat.Build.Oracle.Arm64.Sweep.hint_full_m6_cand_sift,
      Kissat.Build.Oracle.Arm64.Sweep.hint_full_m6_collect_cands] =
      chunksHints
        (Kissat.Build.Arm64.Sweep.cert.part3.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Sweep

private theorem h_sw9_2 :
    [Kissat.Build.Oracle.Arm64.Sweep.hint_full_m6_sweep_vars] =
      chunksHints
        (Kissat.Build.Arm64.Sweep.FullM6SweepVars.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Sweep

private theorem h_sw9_3 :
    [Kissat.Build.Oracle.Arm64.Sweep.hint_full_sweep_dense_m6] =
      chunksHints
        (Kissat.Build.Arm64.Sweep.cert.part4.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Sweep

@[expose] def swLhs : List armIsa.Hints :=
  [Kissat.Build.Oracle.Arm64.Sweep.hint_full_m6_sweep_var,
    Kissat.Build.Oracle.Arm64.Sweep.hint_full_m6_cand_sift,
    Kissat.Build.Oracle.Arm64.Sweep.hint_full_m6_collect_cands,
    Kissat.Build.Oracle.Arm64.Sweep.hint_full_m6_sweep_vars,
    Kissat.Build.Oracle.Arm64.Sweep.hint_full_sweep_dense_m6]

private theorem sw9_eq :
    swLhs =
      chunksHints (SegChunks.allChunks [Kissat.Build.Arm64.Sweep.FullM6SweepVar.cert,
        Kissat.Build.Arm64.Sweep.cert.part3, Kissat.Build.Arm64.Sweep.FullM6SweepVars.cert,
        Kissat.Build.Arm64.Sweep.cert.part4]) := by
  change
      [Kissat.Build.Oracle.Arm64.Sweep.hint_full_m6_sweep_var] ++
      ([Kissat.Build.Oracle.Arm64.Sweep.hint_full_m6_cand_sift,
      Kissat.Build.Oracle.Arm64.Sweep.hint_full_m6_collect_cands] ++
      ([Kissat.Build.Oracle.Arm64.Sweep.hint_full_m6_sweep_vars] ++
      [Kissat.Build.Oracle.Arm64.Sweep.hint_full_sweep_dense_m6])) = _
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_sw9_0
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_sw9_1
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_sw9_2
  exact hints_singleton_eq (T := armTarget) h_sw9_3

private theorem h_fw9_0 :
    [Kissat.Build.Oracle.Arm64.Forward.hint_full_fwd_dedup_bins,
      Kissat.Build.Oracle.Arm64.Forward.hint_full_fwd_flush_large_m7] =
      chunksHints
        (Kissat.Build.Arm64.Forward.cert.part0.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Forward

private theorem h_fw9_1 :
    [Kissat.Build.Oracle.Arm64.Forward.hint_full_dense_bin_roundtrip_fid] =
      chunksHints
        (Kissat.Build.Arm64.Forward.FullDenseBinRoundtripFid.cert.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Forward

private theorem h_fw9_2 :
    [Kissat.Build.Oracle.Arm64.Forward.hint_full_fwd_reconnect_irred_m7,
      Kissat.Build.Oracle.Arm64.Forward.hint_full_fwd_scan_lit_m7] =
      chunksHints
        (Kissat.Build.Arm64.Forward.cert.part1.chunks) := by
  kb_hints_unfold LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Forward

@[expose] def fwLhs : List armIsa.Hints :=
  [Kissat.Build.Oracle.Arm64.Forward.hint_full_fwd_dedup_bins,
    Kissat.Build.Oracle.Arm64.Forward.hint_full_fwd_flush_large_m7,
    Kissat.Build.Oracle.Arm64.Forward.hint_full_dense_bin_roundtrip_fid,
    Kissat.Build.Oracle.Arm64.Forward.hint_full_fwd_reconnect_irred_m7,
    Kissat.Build.Oracle.Arm64.Forward.hint_full_fwd_scan_lit_m7]

private theorem fw9_eq :
    fwLhs =
      chunksHints (SegChunks.allChunks [Kissat.Build.Arm64.Forward.cert.part0,
        Kissat.Build.Arm64.Forward.FullDenseBinRoundtripFid.cert,
        Kissat.Build.Arm64.Forward.cert.part1]) := by
  change
      [Kissat.Build.Oracle.Arm64.Forward.hint_full_fwd_dedup_bins,
      Kissat.Build.Oracle.Arm64.Forward.hint_full_fwd_flush_large_m7] ++
      ([Kissat.Build.Oracle.Arm64.Forward.hint_full_dense_bin_roundtrip_fid] ++
      [Kissat.Build.Oracle.Arm64.Forward.hint_full_fwd_reconnect_irred_m7,
      Kissat.Build.Oracle.Arm64.Forward.hint_full_fwd_scan_lit_m7]) = _
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_fw9_0
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_fw9_1
  exact hints_singleton_eq (T := armTarget) h_fw9_2

@[expose] def lhs : List armIsa.Hints := swLhs ++ fwLhs

theorem hints_eq :
    lhs =
      chunksHints (SegChunks.allChunks [Kissat.Build.Arm64.Sweep.FullM6SweepVar.cert,
        Kissat.Build.Arm64.Sweep.cert.part3, Kissat.Build.Arm64.Sweep.FullM6SweepVars.cert,
        Kissat.Build.Arm64.Sweep.cert.part4, Kissat.Build.Arm64.Forward.cert.part0,
        Kissat.Build.Arm64.Forward.FullDenseBinRoundtripFid.cert,
        Kissat.Build.Arm64.Forward.cert.part1]) := by
  dsimp only [lhs]
  change _ =
      chunksHints (SegChunks.allChunks
        ([Kissat.Build.Arm64.Sweep.FullM6SweepVar.cert,
          Kissat.Build.Arm64.Sweep.cert.part3,
          Kissat.Build.Arm64.Sweep.FullM6SweepVars.cert,
          Kissat.Build.Arm64.Sweep.cert.part4] ++
        [Kissat.Build.Arm64.Forward.cert.part0,
          Kissat.Build.Arm64.Forward.FullDenseBinRoundtripFid.cert,
          Kissat.Build.Arm64.Forward.cert.part1]))
  refine hints_append_allChunks (T := armTarget) ?_ ?_
  · exact sw9_eq
  exact fw9_eq

end LeanQbe.T.Examples.Bitblast.Build.Arm64.KHints.S09
