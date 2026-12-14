/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Eliminate
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Eliminate
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Eliminate.KissatGenerateResolventPairLit
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Eliminate.KissatBveFlushUnitsWhileConnected
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Eliminate.KissatBveCollectOccurrences
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Eliminate.KissatBveWeakenClauses
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Eliminate.KissatBveCommitResolvents
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Eliminate.KissatBveWeakenUnit
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Eliminate.KissatEliminateVariable
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Eliminate.KissatEliminateVariables
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Factor
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Factor
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Factor.KissatFactorConnectClauses
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Factor.KissatFactorScanCandidates
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Factor.KissatFactorFilterRow
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Factor.KissatFactorCommit
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Factor.KissatFactorTryLiteral
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Factor.KissatFactor
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Reorder
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Reorder
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Reorder.KissatReorderImpl
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Probe
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Probe
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Probe.KissatProbe
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Walk
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Walk
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Walk.KissatWalkEnterDense
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Walk.KissatWalkCollectClauses
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Walk.KissatWalkConnectOccurrences
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Walk.KissatWalkPickLiteral
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Walk.KissatWalkFlipLiteral
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Walk.KissatWalkRun
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Walk.KissatWarmup
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Walk.KissatRephase
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Search
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Search
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Search.KissatSearch
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainChunkHints

/-!
# Kissat Hint-Equality Shard `S7` for `Amd64.KissatFidelityObj`
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.KissatFidelityObjS7

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.MainChunkHints
open LeanQbe.T.Examples.Kissat.Build
open LeanQbe.T.Examples.Kissat.Build.Amd64

theorem h_sub_Eliminate :
    Oracle.Amd64.Eliminate.hints =
      chunksHints (SegChunks.allChunks
      [Amd64.Eliminate.cert.part0, Amd64.Eliminate.KissatGenerateResolventPairLit.cert,
        Amd64.Eliminate.KissatBveFlushUnitsWhileConnected.cert,
        Amd64.Eliminate.KissatBveCollectOccurrences.cert,
        Amd64.Eliminate.KissatBveWeakenClauses.cert,
        Amd64.Eliminate.KissatBveCommitResolvents.cert, Amd64.Eliminate.cert.part1,
        Amd64.Eliminate.KissatBveWeakenUnit.cert,
        Amd64.Eliminate.KissatEliminateVariable.cert, Amd64.Eliminate.cert.part2,
        Amd64.Eliminate.KissatEliminateVariables.cert, Amd64.Eliminate.cert.part3]) := by
  refine hints_take_drop_cons x64Target 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 1 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 2 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 3 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 4 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 5 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 6 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 7 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 8 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 9 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 10 1 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := x64Target) ?_; t_kernel_rfl

theorem h_sub_Factor :
    Oracle.Amd64.Factor.hints =
      chunksHints (SegChunks.allChunks
      [Amd64.Factor.cert.part0, Amd64.Factor.KissatFactorConnectClauses.cert,
        Amd64.Factor.cert.part1, Amd64.Factor.KissatFactorScanCandidates.cert,
        Amd64.Factor.cert.part2, Amd64.Factor.KissatFactorFilterRow.cert,
        Amd64.Factor.KissatFactorCommit.cert, Amd64.Factor.KissatFactorTryLiteral.cert,
        Amd64.Factor.cert.part3, Amd64.Factor.KissatFactor.cert]) := by
  refine hints_take_drop_cons x64Target 5 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 5 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 6 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 7 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 8 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 9 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 10 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 11 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 12 1 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := x64Target) ?_; t_kernel_rfl

theorem h_sub_Reorder :
    Oracle.Amd64.Reorder.hints =
      chunksHints (SegChunks.allChunks
      [Amd64.Reorder.cert.part0, Amd64.Reorder.KissatReorderImpl.cert,
        Amd64.Reorder.cert.part1]) := by
  refine hints_take_drop_cons x64Target 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 1 1 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := x64Target) ?_; t_kernel_rfl

theorem h_sub_Probe :
    Oracle.Amd64.Probe.hints =
      chunksHints (SegChunks.allChunks
      [Amd64.Probe.cert.part0, Amd64.Probe.KissatProbe.cert]) := by
  refine hints_take_drop_cons x64Target 1 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := x64Target) ?_; t_kernel_rfl

theorem h_sub_Walk :
    Oracle.Amd64.Walk.hints =
      chunksHints (SegChunks.allChunks
      [Amd64.Walk.KissatWalkEnterDense.cert, Amd64.Walk.cert.part0,
        Amd64.Walk.KissatWalkCollectClauses.cert,
        Amd64.Walk.KissatWalkConnectOccurrences.cert, Amd64.Walk.cert.part1,
        Amd64.Walk.KissatWalkPickLiteral.cert, Amd64.Walk.KissatWalkFlipLiteral.cert,
        Amd64.Walk.cert.part2, Amd64.Walk.KissatWalkRun.cert, Amd64.Walk.KissatWarmup.cert,
        Amd64.Walk.cert.part3, Amd64.Walk.KissatRephase.cert]) := by
  refine hints_take_drop_cons x64Target 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 1 3 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 4 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 5 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 6 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 7 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 8 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 9 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 10 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 11 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 12 1 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := x64Target) ?_; t_kernel_rfl

theorem h_sub_Search :
    Oracle.Amd64.Search.hints =
      chunksHints (SegChunks.allChunks
      [Amd64.Search.cert.part0, Amd64.Search.KissatSearch.cert, Amd64.Search.cert.part1]) := by
  refine hints_take_drop_cons x64Target 2 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 2 1 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := x64Target) ?_; t_kernel_rfl

end LeanQbe.T.Amd64.KissatFidelityObjS7
