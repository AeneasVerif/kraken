/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Float64
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Float64
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Dimacs
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Dimacs
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Limits
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Limits
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Arena
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Arena
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Watch
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Watch
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Heap
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Heap
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Backtrack
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Backtrack
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Clause
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Clause
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Tiers
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Tiers
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Bump
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Bump
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Internal
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Internal
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.PropSearch
public import LeanQbe.T.Examples.Kissat.Build.Arm64.PropSearch
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Parse
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Parse
import LeanQbe.T.FlatLemmas

/-!
# Kissat Hint-Equality Shard `S0` for `Arm64.KissatFidelityObj`
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.KissatFidelityObjS0

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.Kissat.Build
open LeanQbe.T.Examples.Kissat.Build.Arm64

theorem h_sub_Float64 :
    Oracle.Arm64.Float64.hints =
      chunksHints Arm64.Float64.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Dimacs :
    Oracle.Arm64.Dimacs.hints =
      chunksHints Arm64.Dimacs.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Limits :
    Oracle.Arm64.Limits.hints =
      chunksHints Arm64.Limits.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Arena :
    Oracle.Arm64.Arena.hints =
      chunksHints Arm64.Arena.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Watch :
    Oracle.Arm64.Watch.hints =
      chunksHints Arm64.Watch.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Heap :
    Oracle.Arm64.Heap.hints =
      chunksHints Arm64.Heap.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Backtrack :
    Oracle.Arm64.Backtrack.hints =
      chunksHints Arm64.Backtrack.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Clause :
    Oracle.Arm64.Clause.hints =
      chunksHints Arm64.Clause.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Tiers :
    Oracle.Arm64.Tiers.hints =
      chunksHints Arm64.Tiers.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Bump :
    Oracle.Arm64.Bump.hints =
      chunksHints Arm64.Bump.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Internal :
    Oracle.Arm64.Internal.hints =
      chunksHints Arm64.Internal.cert.chunks := by
  t_kernel_rfl

theorem h_sub_PropSearch :
    Oracle.Arm64.PropSearch.hints =
      chunksHints Arm64.PropSearch.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Parse :
    Oracle.Arm64.Parse.hints =
      chunksHints Arm64.Parse.cert.chunks := by
  t_kernel_rfl

end LeanQbe.T.Arm64.KissatFidelityObjS0
