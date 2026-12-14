/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Definition
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Definition
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Definition.KissatDefCertifyUnit
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Definition.KissatDefKittenPropagate
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Definition.KissatDefKittenAnalyzeClause
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Definition.KissatDefKittenAnalyze
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Definition.KissatDefKittenSolve
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Definition.KissatDefKittenCore
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Definition.KissatDefKittenShrinkAndShuffle
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Definition.KissatDefKittenExtractAndSolve
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainChunkHints

/-!
# Kissat Hint-Equality Shard `S6` for `Amd64.KissatFidelityObj`
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.KissatFidelityObjS6

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.MainChunkHints
open LeanQbe.T.Examples.Kissat.Build
open LeanQbe.T.Examples.Kissat.Build.Amd64

theorem h_sub_Definition :
    Oracle.Amd64.Definition.hints =
      chunksHints (SegChunks.allChunks
      [Amd64.Definition.KissatDefCertifyUnit.cert, Amd64.Definition.cert.part0,
        Amd64.Definition.KissatDefKittenPropagate.cert,
        Amd64.Definition.KissatDefKittenAnalyzeClause.cert,
        Amd64.Definition.KissatDefKittenAnalyze.cert,
        Amd64.Definition.KissatDefKittenSolve.cert,
        Amd64.Definition.KissatDefKittenCore.cert, Amd64.Definition.cert.part1,
        Amd64.Definition.KissatDefKittenShrinkAndShuffle.cert,
        Amd64.Definition.KissatDefKittenExtractAndSolve.cert, Amd64.Definition.cert.part2]) := by
  refine hints_take_drop_cons x64Target 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 1 6 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 7 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 8 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 9 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 10 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 11 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 12 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 13 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 14 1 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := x64Target) ?_; t_kernel_rfl

end LeanQbe.T.Amd64.KissatFidelityObjS6
