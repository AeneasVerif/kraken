/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Kitten
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Kitten
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Kitten.KittenInit
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Kitten.KittenAssign
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Kitten.KittenAddClause
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Kitten.KittenPropagate
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Kitten.KittenAnalyzeClause
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Kitten.KittenAnalyze
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Kitten.KittenComputeFailingCid
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Kitten.KittenSaveCoreToTop
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Kitten.KittenSolve
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Kitten.KittenFlipLiteral
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Sweep
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep.KissatSweepApplyCore
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep.KissatSweepAddCone
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep.KissatSweepRandomizePhases
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep.KissatSweepRefinePartitionStack
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep.KissatSweepBackboneUnits
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep.KissatSweepSubstituteArena
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep.KissatSweepSubstituteLiteral
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep.KissatSweepEquivalenceClasses
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep.KissatSweepVariable
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep.KissatSweepCollectCandidates
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep.KissatSweepVariables
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainChunkHints

/-!
# Kissat Hint-Equality Shard `S4` for `Arm64.KissatFidelityObj`
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.KissatFidelityObjS4

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.MainChunkHints
open LeanQbe.T.Examples.Kissat.Build
open LeanQbe.T.Examples.Kissat.Build.Arm64

theorem h_sub_Kitten :
    Oracle.Arm64.Kitten.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Kitten.cert.part0, Arm64.Kitten.KittenInit.cert, Arm64.Kitten.cert.part1,
        Arm64.Kitten.KittenAssign.cert, Arm64.Kitten.KittenAddClause.cert,
        Arm64.Kitten.cert.part2, Arm64.Kitten.KittenPropagate.cert,
        Arm64.Kitten.KittenAnalyzeClause.cert, Arm64.Kitten.KittenAnalyze.cert,
        Arm64.Kitten.cert.part3, Arm64.Kitten.KittenComputeFailingCid.cert,
        Arm64.Kitten.KittenSaveCoreToTop.cert, Arm64.Kitten.KittenSolve.cert,
        Arm64.Kitten.KittenFlipLiteral.cert]) := by
  refine hints_take_drop_cons armTarget 2 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 2 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 3 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 4 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 5 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 6 2 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 8 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 9 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 10 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 11 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 12 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 13 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 14 1 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := armTarget) ?_; t_kernel_rfl

theorem h_sub_Sweep :
    Oracle.Arm64.Sweep.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Sweep.KissatSweepApplyCore.cert, Arm64.Sweep.cert.part0,
        Arm64.Sweep.KissatSweepAddCone.cert, Arm64.Sweep.cert.part1,
        Arm64.Sweep.KissatSweepRandomizePhases.cert, Arm64.Sweep.cert.part2,
        Arm64.Sweep.KissatSweepRefinePartitionStack.cert,
        Arm64.Sweep.KissatSweepBackboneUnits.cert,
        Arm64.Sweep.KissatSweepSubstituteArena.cert,
        Arm64.Sweep.KissatSweepSubstituteLiteral.cert,
        Arm64.Sweep.KissatSweepEquivalenceClasses.cert,
        Arm64.Sweep.KissatSweepVariable.cert, Arm64.Sweep.cert.part3,
        Arm64.Sweep.KissatSweepCollectCandidates.cert,
        Arm64.Sweep.KissatSweepVariables.cert, Arm64.Sweep.cert.part4]) := by
  refine hints_take_drop_cons armTarget 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 1 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 2 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 3 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 4 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 5 2 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 7 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 8 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 9 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 10 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 11 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 12 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 13 3 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 16 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 17 1 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := armTarget) ?_; t_kernel_rfl

end LeanQbe.T.Arm64.KissatFidelityObjS4
