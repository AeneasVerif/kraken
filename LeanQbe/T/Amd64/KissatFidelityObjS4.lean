/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Kitten
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Kitten
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Kitten.KittenInit
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Kitten.KittenAssign
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Kitten.KittenAddClause
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Kitten.KittenPropagate
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Kitten.KittenAnalyzeClause
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Kitten.KittenAnalyze
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Kitten.KittenComputeFailingCid
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Kitten.KittenSaveCoreToTop
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Kitten.KittenSolve
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Kitten.KittenFlipLiteral
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Sweep
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Sweep
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Sweep.KissatSweepApplyCore
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Sweep.KissatSweepAddCone
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Sweep.KissatSweepRandomizePhases
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Sweep.KissatSweepRefinePartitionStack
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Sweep.KissatSweepBackboneUnits
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Sweep.KissatSweepSubstituteArena
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Sweep.KissatSweepSubstituteLiteral
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Sweep.KissatSweepEquivalenceClasses
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Sweep.KissatSweepVariable
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Sweep.KissatSweepCollectCandidates
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Sweep.KissatSweepVariables
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainChunkHints

/-!
# Kissat Hint-Equality Shard `S4` for `Amd64.KissatFidelityObj`
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.KissatFidelityObjS4

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.MainChunkHints
open LeanQbe.T.Examples.Kissat.Build
open LeanQbe.T.Examples.Kissat.Build.Amd64

theorem h_sub_Kitten :
    Oracle.Amd64.Kitten.hints =
      chunksHints (SegChunks.allChunks
      [Amd64.Kitten.cert.part0, Amd64.Kitten.KittenInit.cert, Amd64.Kitten.cert.part1,
        Amd64.Kitten.KittenAssign.cert, Amd64.Kitten.KittenAddClause.cert,
        Amd64.Kitten.cert.part2, Amd64.Kitten.KittenPropagate.cert,
        Amd64.Kitten.KittenAnalyzeClause.cert, Amd64.Kitten.KittenAnalyze.cert,
        Amd64.Kitten.cert.part3, Amd64.Kitten.KittenComputeFailingCid.cert,
        Amd64.Kitten.KittenSaveCoreToTop.cert, Amd64.Kitten.KittenSolve.cert,
        Amd64.Kitten.KittenFlipLiteral.cert]) := by
  refine hints_take_drop_cons x64Target 2 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 2 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 3 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 4 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 5 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 6 2 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 8 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 9 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 10 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 11 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 12 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 13 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 14 1 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := x64Target) ?_; t_kernel_rfl

theorem h_sub_Sweep :
    Oracle.Amd64.Sweep.hints =
      chunksHints (SegChunks.allChunks
      [Amd64.Sweep.KissatSweepApplyCore.cert, Amd64.Sweep.cert.part0,
        Amd64.Sweep.KissatSweepAddCone.cert, Amd64.Sweep.cert.part1,
        Amd64.Sweep.KissatSweepRandomizePhases.cert, Amd64.Sweep.cert.part2,
        Amd64.Sweep.KissatSweepRefinePartitionStack.cert,
        Amd64.Sweep.KissatSweepBackboneUnits.cert,
        Amd64.Sweep.KissatSweepSubstituteArena.cert,
        Amd64.Sweep.KissatSweepSubstituteLiteral.cert,
        Amd64.Sweep.KissatSweepEquivalenceClasses.cert,
        Amd64.Sweep.KissatSweepVariable.cert, Amd64.Sweep.cert.part3,
        Amd64.Sweep.KissatSweepCollectCandidates.cert,
        Amd64.Sweep.KissatSweepVariables.cert, Amd64.Sweep.cert.part4]) := by
  refine hints_take_drop_cons x64Target 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 1 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 2 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 3 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 4 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 5 2 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 7 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 8 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 9 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 10 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 11 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 12 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 13 3 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 16 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 17 1 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := x64Target) ?_; t_kernel_rfl

end LeanQbe.T.Amd64.KissatFidelityObjS4
