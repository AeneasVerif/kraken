/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Vivify
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Vivify
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Vivify.KissatVivifySimplify
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Vivify.KissatVivifyCommit
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Vivify.KissatVivifyMarkGarbage
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Vivify.KissatVivifyDeduce
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Vivify.KissatVivifyInstantiate
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Vivify.KissatVivifyFinish
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Vivify.KissatVivifySortByCounts
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Vivify.KissatVivifyClause
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Vivify.KissatVivifyCollect
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Vivify.KissatVivifySortSift
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Vivify.KissatVivifySortSchedule
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Vivify.KissatVivifyTier
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Vivify.KissatVivify
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Backbone
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Backbone
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Backbone.KissatBackboneRound
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Backbone.KissatBinaryClausesBackbone
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Transitive
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Transitive
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Transitive.KissatTransitiveReduceLiteral
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Transitive.KissatTransitiveSortCandidates
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Substitute
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Substitute
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Substitute.KissatDetermineRepresentatives
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Substitute.KissatSubstituteBinaries
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Substitute.KissatSubstituteClauses
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Dense
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Dense
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Dense.KissatDensePropagateLiteral
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Dense.KissatDenseFlushUnits
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainChunkHints

/-!
# Kissat Hint-Equality Shard `S2` for `Amd64.KissatFidelityObj`
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.KissatFidelityObjS2

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.MainChunkHints
open LeanQbe.T.Examples.Kissat.Build
open LeanQbe.T.Examples.Kissat.Build.Amd64

theorem h_sub_Vivify :
    Oracle.Amd64.Vivify.hints =
      chunksHints (SegChunks.allChunks
      [Amd64.Vivify.cert.part0, Amd64.Vivify.KissatVivifySimplify.cert,
        Amd64.Vivify.KissatVivifyCommit.cert, Amd64.Vivify.KissatVivifyMarkGarbage.cert,
        Amd64.Vivify.cert.part1, Amd64.Vivify.KissatVivifyDeduce.cert,
        Amd64.Vivify.cert.part2, Amd64.Vivify.KissatVivifyInstantiate.cert,
        Amd64.Vivify.KissatVivifyFinish.cert, Amd64.Vivify.cert.part3,
        Amd64.Vivify.KissatVivifySortByCounts.cert, Amd64.Vivify.KissatVivifyClause.cert,
        Amd64.Vivify.cert.part4, Amd64.Vivify.KissatVivifyCollect.cert,
        Amd64.Vivify.KissatVivifySortSift.cert, Amd64.Vivify.KissatVivifySortSchedule.cert,
        Amd64.Vivify.KissatVivifyTier.cert, Amd64.Vivify.KissatVivify.cert]) := by
  refine hints_take_drop_cons x64Target 2 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 2 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 3 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 4 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 5 3 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 8 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 9 2 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 11 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 12 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 13 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 14 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 15 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 16 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 17 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 18 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 19 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 20 1 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := x64Target) ?_; t_kernel_rfl

theorem h_sub_Backbone :
    Oracle.Amd64.Backbone.hints =
      chunksHints (SegChunks.allChunks
      [Amd64.Backbone.cert.part0, Amd64.Backbone.KissatBackboneRound.cert,
        Amd64.Backbone.KissatBinaryClausesBackbone.cert, Amd64.Backbone.cert.part1]) := by
  refine hints_take_drop_cons x64Target 5 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 5 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 6 1 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := x64Target) ?_; t_kernel_rfl

theorem h_sub_Transitive :
    Oracle.Amd64.Transitive.hints =
      chunksHints (SegChunks.allChunks
      [Amd64.Transitive.KissatTransitiveReduceLiteral.cert, Amd64.Transitive.cert.part0,
        Amd64.Transitive.KissatTransitiveSortCandidates.cert, Amd64.Transitive.cert.part1]) := by
  refine hints_take_drop_cons x64Target 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 1 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 2 1 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := x64Target) ?_; t_kernel_rfl

theorem h_sub_Substitute :
    Oracle.Amd64.Substitute.hints =
      chunksHints (SegChunks.allChunks
      [Amd64.Substitute.cert.part0, Amd64.Substitute.KissatDetermineRepresentatives.cert,
        Amd64.Substitute.cert.part1, Amd64.Substitute.KissatSubstituteBinaries.cert,
        Amd64.Substitute.KissatSubstituteClauses.cert, Amd64.Substitute.cert.part2]) := by
  refine hints_take_drop_cons x64Target 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 1 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 2 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 3 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 4 1 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := x64Target) ?_; t_kernel_rfl

theorem h_sub_Dense :
    Oracle.Amd64.Dense.hints =
      chunksHints (SegChunks.allChunks
      [Amd64.Dense.cert.part0, Amd64.Dense.KissatDensePropagateLiteral.cert,
        Amd64.Dense.cert.part1, Amd64.Dense.KissatDenseFlushUnits.cert,
        Amd64.Dense.cert.part2]) := by
  refine hints_take_drop_cons x64Target 7 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 7 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 8 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons x64Target 9 1 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := x64Target) ?_; t_kernel_rfl

end LeanQbe.T.Amd64.KissatFidelityObjS2
