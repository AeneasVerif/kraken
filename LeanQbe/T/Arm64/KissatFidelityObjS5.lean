/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Forward
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Forward
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Forward.KissatForwardScanLiteral
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Forward.KissatForwardCheckClause
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Forward.KissatForwardCollectAndSort
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Forward.KissatForwardSubsumeDuringElimination
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Gates
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Gates
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Gates.KissatFindEquivalenceGateDir
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Gates.KissatEliminateVariableScore
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Gates.KissatElimHeapPush
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Gates.KissatFindAndGate
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Gates.KissatFindIteGateSide
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainChunkHints

/-!
# Kissat Hint-Equality Shard `S5` for `Arm64.KissatFidelityObj`
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.KissatFidelityObjS5

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.MainChunkHints
open LeanQbe.T.Examples.Kissat.Build
open LeanQbe.T.Examples.Kissat.Build.Arm64

theorem h_sub_Forward :
    Oracle.Arm64.Forward.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Forward.cert.part0, Arm64.Forward.KissatForwardScanLiteral.cert,
        Arm64.Forward.KissatForwardCheckClause.cert, Arm64.Forward.cert.part1,
        Arm64.Forward.KissatForwardCollectAndSort.cert,
        Arm64.Forward.KissatForwardSubsumeDuringElimination.cert]) := by
  refine hints_take_drop_cons armTarget 3 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 3 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 4 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 5 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 6 1 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := armTarget) ?_; t_kernel_rfl

theorem h_sub_Gates :
    Oracle.Arm64.Gates.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Gates.KissatFindEquivalenceGateDir.cert,
        Arm64.Gates.KissatEliminateVariableScore.cert, Arm64.Gates.cert.part0,
        Arm64.Gates.KissatElimHeapPush.cert, Arm64.Gates.cert.part1,
        Arm64.Gates.KissatFindAndGate.cert, Arm64.Gates.cert.part2,
        Arm64.Gates.KissatFindIteGateSide.cert]) := by
  refine hints_take_drop_cons armTarget 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 1 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 2 2 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 4 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 5 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 6 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 7 2 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := armTarget) ?_; t_kernel_rfl

end LeanQbe.T.Arm64.KissatFidelityObjS5
