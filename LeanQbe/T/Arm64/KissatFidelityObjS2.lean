/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Vivify
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifySimplify
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifyCommit
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifyMarkGarbage
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifyDeduce
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifyInstantiate
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifyFinish
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifySortByCounts
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifyClause
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifyCollect
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifySortSift
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifySortSchedule
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifyTier
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivify
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Backbone
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Backbone
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Backbone.KissatBackboneRound
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Backbone.KissatBinaryClausesBackbone
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Transitive
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Transitive
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Transitive.KissatTransitiveReduceLiteral
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Transitive.KissatTransitiveSortCandidates
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Substitute
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Substitute
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Substitute.KissatDetermineRepresentatives
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Substitute.KissatSubstituteBinaries
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Substitute.KissatSubstituteClauses
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Dense
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Dense
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Dense.KissatDensePropagateLiteral
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Dense.KissatDenseFlushUnits
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainChunkHints

/-!
# Kissat Hint-Equality Shard `S2` for `Arm64.KissatFidelityObj`
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.KissatFidelityObjS2

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.MainChunkHints
open LeanQbe.T.Examples.Kissat.Build
open LeanQbe.T.Examples.Kissat.Build.Arm64

theorem h_sub_Vivify :
    Oracle.Arm64.Vivify.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Vivify.cert.part0, Arm64.Vivify.KissatVivifySimplify.cert,
        Arm64.Vivify.KissatVivifyCommit.cert, Arm64.Vivify.KissatVivifyMarkGarbage.cert,
        Arm64.Vivify.cert.part1, Arm64.Vivify.KissatVivifyDeduce.cert,
        Arm64.Vivify.cert.part2, Arm64.Vivify.KissatVivifyInstantiate.cert,
        Arm64.Vivify.KissatVivifyFinish.cert, Arm64.Vivify.cert.part3,
        Arm64.Vivify.KissatVivifySortByCounts.cert, Arm64.Vivify.KissatVivifyClause.cert,
        Arm64.Vivify.cert.part4, Arm64.Vivify.KissatVivifyCollect.cert,
        Arm64.Vivify.KissatVivifySortSift.cert, Arm64.Vivify.KissatVivifySortSchedule.cert,
        Arm64.Vivify.KissatVivifyTier.cert, Arm64.Vivify.KissatVivify.cert]) := by
  refine hints_take_drop_cons armTarget 2 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 2 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 3 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 4 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 5 3 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 8 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 9 2 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 11 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 12 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 13 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 14 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 15 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 16 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 17 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 18 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 19 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 20 1 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := armTarget) ?_; t_kernel_rfl

theorem h_sub_Backbone :
    Oracle.Arm64.Backbone.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Backbone.cert.part0, Arm64.Backbone.KissatBackboneRound.cert,
        Arm64.Backbone.KissatBinaryClausesBackbone.cert, Arm64.Backbone.cert.part1]) := by
  refine hints_take_drop_cons armTarget 5 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 5 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 6 1 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := armTarget) ?_; t_kernel_rfl

theorem h_sub_Transitive :
    Oracle.Arm64.Transitive.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Transitive.KissatTransitiveReduceLiteral.cert, Arm64.Transitive.cert.part0,
        Arm64.Transitive.KissatTransitiveSortCandidates.cert, Arm64.Transitive.cert.part1]) := by
  refine hints_take_drop_cons armTarget 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 1 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 2 1 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := armTarget) ?_; t_kernel_rfl

theorem h_sub_Substitute :
    Oracle.Arm64.Substitute.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Substitute.cert.part0, Arm64.Substitute.KissatDetermineRepresentatives.cert,
        Arm64.Substitute.cert.part1, Arm64.Substitute.KissatSubstituteBinaries.cert,
        Arm64.Substitute.KissatSubstituteClauses.cert, Arm64.Substitute.cert.part2]) := by
  refine hints_take_drop_cons armTarget 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 1 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 2 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 3 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 4 1 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := armTarget) ?_; t_kernel_rfl

theorem h_sub_Dense :
    Oracle.Arm64.Dense.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Dense.cert.part0, Arm64.Dense.KissatDensePropagateLiteral.cert,
        Arm64.Dense.cert.part1, Arm64.Dense.KissatDenseFlushUnits.cert,
        Arm64.Dense.cert.part2]) := by
  refine hints_take_drop_cons armTarget 7 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 7 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 8 1 ?_ ?_; t_kernel_rfl
  refine hints_drop_cons armTarget 9 1 ?_ ?_; t_kernel_rfl
  refine hints_singleton_eq (T := armTarget) ?_; t_kernel_rfl

end LeanQbe.T.Arm64.KissatFidelityObjS2
