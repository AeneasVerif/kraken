/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Eliminate
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Eliminate
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Eliminate.KissatGenerateResolventPairLit
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Eliminate.KissatBveFlushUnitsWhileConnected
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Eliminate.KissatBveCollectOccurrences
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Eliminate.KissatBveWeakenClauses
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Eliminate.KissatBveCommitResolvents
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Eliminate.KissatBveWeakenUnit
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Eliminate.KissatEliminateVariable
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Eliminate.KissatEliminateVariables
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Factor
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Factor
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Factor.KissatFactorConnectClauses
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Factor.KissatFactorScanCandidates
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Factor.KissatFactorFilterRow
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Factor.KissatFactorCommit
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Factor.KissatFactorTryLiteral
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Factor.KissatFactor
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Reorder
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Reorder
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Reorder.KissatReorderImpl
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Probe
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Probe
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Probe.KissatProbe
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Walk
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Walk
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Walk.KissatWalkEnterDense
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Walk.KissatWalkCollectClauses
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Walk.KissatWalkConnectOccurrences
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Walk.KissatWalkPickLiteral
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Walk.KissatWalkFlipLiteral
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Walk.KissatWalkRun
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Walk.KissatWarmup
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Walk.KissatRephase
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Search
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Search
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Search.KissatSearch
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainChunkHints

/-!
# Kissat Hint-Equality Shard `S7` for `Arm64.KissatFidelityObj`
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.KissatFidelityObjS7

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.MainChunkHints
open LeanQbe.T.Examples.Kissat.Build
open LeanQbe.T.Examples.Kissat.Build.Arm64

theorem h_sub_Eliminate :
    Oracle.Arm64.Eliminate.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Eliminate.cert.part0, Arm64.Eliminate.KissatGenerateResolventPairLit.cert,
        Arm64.Eliminate.KissatBveFlushUnitsWhileConnected.cert,
        Arm64.Eliminate.KissatBveCollectOccurrences.cert,
        Arm64.Eliminate.KissatBveWeakenClauses.cert,
        Arm64.Eliminate.KissatBveCommitResolvents.cert, Arm64.Eliminate.cert.part1,
        Arm64.Eliminate.KissatBveWeakenUnit.cert,
        Arm64.Eliminate.KissatEliminateVariable.cert, Arm64.Eliminate.cert.part2,
        Arm64.Eliminate.KissatEliminateVariables.cert, Arm64.Eliminate.cert.part3]) := by
  refine hints_take_drop_cons armTarget 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 1 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 2 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 3 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 4 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 5 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 6 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 7 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 8 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 9 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 10 1 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := armTarget) ?_; t_kernel_rfl

theorem h_sub_Factor :
    Oracle.Arm64.Factor.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Factor.cert.part0, Arm64.Factor.KissatFactorConnectClauses.cert,
        Arm64.Factor.cert.part1, Arm64.Factor.KissatFactorScanCandidates.cert,
        Arm64.Factor.cert.part2, Arm64.Factor.KissatFactorFilterRow.cert,
        Arm64.Factor.KissatFactorCommit.cert, Arm64.Factor.KissatFactorTryLiteral.cert,
        Arm64.Factor.cert.part3, Arm64.Factor.KissatFactor.cert]) := by
  refine hints_take_drop_cons armTarget 5 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 5 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 6 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 7 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 8 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 9 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 10 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 11 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 12 1 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := armTarget) ?_; t_kernel_rfl

theorem h_sub_Reorder :
    Oracle.Arm64.Reorder.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Reorder.cert.part0, Arm64.Reorder.KissatReorderImpl.cert,
        Arm64.Reorder.cert.part1]) := by
  refine hints_take_drop_cons armTarget 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 1 1 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := armTarget) ?_; t_kernel_rfl

theorem h_sub_Probe :
    Oracle.Arm64.Probe.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Probe.cert.part0, Arm64.Probe.KissatProbe.cert]) := by
  refine hints_take_drop_cons armTarget 1 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := armTarget) ?_; t_kernel_rfl

theorem h_sub_Walk :
    Oracle.Arm64.Walk.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Walk.KissatWalkEnterDense.cert, Arm64.Walk.cert.part0,
        Arm64.Walk.KissatWalkCollectClauses.cert,
        Arm64.Walk.KissatWalkConnectOccurrences.cert, Arm64.Walk.cert.part1,
        Arm64.Walk.KissatWalkPickLiteral.cert, Arm64.Walk.KissatWalkFlipLiteral.cert,
        Arm64.Walk.cert.part2, Arm64.Walk.KissatWalkRun.cert, Arm64.Walk.KissatWarmup.cert,
        Arm64.Walk.cert.part3, Arm64.Walk.KissatRephase.cert]) := by
  refine hints_take_drop_cons armTarget 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 1 3 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 4 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 5 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 6 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 7 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 8 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 9 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 10 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 11 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 12 1 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := armTarget) ?_; t_kernel_rfl

theorem h_sub_Search :
    Oracle.Arm64.Search.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Search.cert.part0, Arm64.Search.KissatSearch.cert, Arm64.Search.cert.part1]) := by
  refine hints_take_drop_cons armTarget 2 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 2 1 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := armTarget) ?_; t_kernel_rfl

end LeanQbe.T.Arm64.KissatFidelityObjS7
