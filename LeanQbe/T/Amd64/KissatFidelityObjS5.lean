/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Forward
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Forward
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Forward.KissatForwardScanLiteral
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Forward.KissatForwardCheckClause
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Forward.KissatForwardCollectAndSort
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Forward.KissatForwardSubsumeDuringElimination
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Gates
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Gates
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Gates.KissatFindEquivalenceGateDir
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Gates.KissatEliminateVariableScore
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Gates.KissatElimHeapPush
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Gates.KissatFindAndGate
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Gates.KissatFindIteGateSide
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainChunkHints

/-!
# Kissat Hint-Equality Shard `S5` for `Amd64.KissatFidelityObj`
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.KissatFidelityObjS5

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.MainChunkHints
open LeanQbe.T.Examples.Kissat.Build
open LeanQbe.T.Examples.Kissat.Build.Amd64

theorem h_sub_Forward :
    Oracle.Amd64.Forward.hints =
      chunksHints (SegChunks.allChunks
      [Amd64.Forward.cert.part0, Amd64.Forward.KissatForwardScanLiteral.cert,
        Amd64.Forward.KissatForwardCheckClause.cert, Amd64.Forward.cert.part1,
        Amd64.Forward.KissatForwardCollectAndSort.cert,
        Amd64.Forward.KissatForwardSubsumeDuringElimination.cert]) := by
  refine hints_take_drop_cons x64Target 3 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 3 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 4 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 5 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 6 1 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := x64Target) ?_; t_kernel_rfl

theorem h_sub_Gates :
    Oracle.Amd64.Gates.hints =
      chunksHints (SegChunks.allChunks
      [Amd64.Gates.KissatFindEquivalenceGateDir.cert,
        Amd64.Gates.KissatEliminateVariableScore.cert, Amd64.Gates.cert.part0,
        Amd64.Gates.KissatElimHeapPush.cert, Amd64.Gates.cert.part1,
        Amd64.Gates.KissatFindAndGate.cert, Amd64.Gates.cert.part2,
        Amd64.Gates.KissatFindIteGateSide.cert]) := by
  refine hints_take_drop_cons x64Target 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 1 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 2 2 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 4 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 5 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 6 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 7 2 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := x64Target) ?_; t_kernel_rfl

end LeanQbe.T.Amd64.KissatFidelityObjS5
