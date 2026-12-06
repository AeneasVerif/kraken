/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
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
import LeanQbe.T.FlatLemmas

/-!
# Kissat Hint-Equality Shard `S0` for `Amd64.KissatFidelityObj`
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.KissatFidelityObjS0

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.Kissat.Build
open LeanQbe.T.Examples.Kissat.Build.Amd64

theorem h_sub_Float64 :
    Oracle.Amd64.Float64.hints =
      chunksHints Amd64.Float64.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Dimacs :
    Oracle.Amd64.Dimacs.hints =
      chunksHints Amd64.Dimacs.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Limits :
    Oracle.Amd64.Limits.hints =
      chunksHints Amd64.Limits.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Arena :
    Oracle.Amd64.Arena.hints =
      chunksHints Amd64.Arena.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Watch :
    Oracle.Amd64.Watch.hints =
      chunksHints Amd64.Watch.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Heap :
    Oracle.Amd64.Heap.hints =
      chunksHints Amd64.Heap.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Backtrack :
    Oracle.Amd64.Backtrack.hints =
      chunksHints Amd64.Backtrack.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Clause :
    Oracle.Amd64.Clause.hints =
      chunksHints Amd64.Clause.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Tiers :
    Oracle.Amd64.Tiers.hints =
      chunksHints Amd64.Tiers.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Bump :
    Oracle.Amd64.Bump.hints =
      chunksHints Amd64.Bump.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Internal :
    Oracle.Amd64.Internal.hints =
      chunksHints Amd64.Internal.cert.chunks := by
  t_kernel_rfl

theorem h_sub_PropSearch :
    Oracle.Amd64.PropSearch.hints =
      chunksHints Amd64.PropSearch.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Parse :
    Oracle.Amd64.Parse.hints =
      chunksHints Amd64.Parse.cert.chunks := by
  t_kernel_rfl

end LeanQbe.T.Amd64.KissatFidelityObjS0
