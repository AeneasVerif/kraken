/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Definition
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Definition
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Definition.KissatDefCertifyUnit
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Definition.KissatDefKittenPropagate
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Definition.KissatDefKittenAnalyzeClause
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Definition.KissatDefKittenAnalyze
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Definition.KissatDefKittenSolve
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Definition.KissatDefKittenCore
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Definition.KissatDefKittenShrinkAndShuffle
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Definition.KissatDefKittenExtractAndSolve
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainChunkHints

/-!
# Kissat Hint-Equality Shard `S6` for `Arm64.KissatFidelityObj`
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.KissatFidelityObjS6

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.MainChunkHints
open LeanQbe.T.Examples.Kissat.Build
open LeanQbe.T.Examples.Kissat.Build.Arm64

theorem h_sub_Definition :
    Oracle.Arm64.Definition.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Definition.KissatDefCertifyUnit.cert, Arm64.Definition.cert.part0,
        Arm64.Definition.KissatDefKittenPropagate.cert,
        Arm64.Definition.KissatDefKittenAnalyzeClause.cert,
        Arm64.Definition.KissatDefKittenAnalyze.cert,
        Arm64.Definition.KissatDefKittenSolve.cert,
        Arm64.Definition.KissatDefKittenCore.cert, Arm64.Definition.cert.part1,
        Arm64.Definition.KissatDefKittenShrinkAndShuffle.cert,
        Arm64.Definition.KissatDefKittenExtractAndSolve.cert, Arm64.Definition.cert.part2]) := by
  refine hints_take_drop_cons armTarget 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 1 6 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 7 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 8 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 9 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 10 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 11 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 12 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 13 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 14 1 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := armTarget) ?_; t_kernel_rfl

end LeanQbe.T.Arm64.KissatFidelityObjS6
