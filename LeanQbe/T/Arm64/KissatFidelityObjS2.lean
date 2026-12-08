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
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatRecomputeAndPromote
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifyDeduce
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifyInstantiate
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifyFinish
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifySortByCounts
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifyClause
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifyCollect
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifySortSift
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifySortSchedule
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivify
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Backbone
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Backbone
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Backbone.KissatKeepBackboneCandidates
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
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Dense.KissatEnterDenseModeOpts
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Dense.KissatDensePropagateLiteral
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Dense.KissatDenseFlushUnits
import LeanQbe.T.FlatLemmas

/-!
# Kissat Hint-Equality Shard `S2` for `Arm64.KissatFidelityObj`
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.KissatFidelityObjS2

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.Kissat.Build
open LeanQbe.T.Examples.Kissat.Build.Arm64

private theorem chunksHints_append {T : Target} {lt : LegalTarget} {exits : List Sym}
    {nX : Nat} :
    ∀ (cs₁ cs₂ : List (CompiledChunk T lt exits nX)),
      chunksHints (cs₁ ++ cs₂) = chunksHints cs₁ ++ chunksHints cs₂
  | [], _ => rfl
  | c :: cs₁, cs₂ => by
    show c.hints ++ chunksHints (cs₁ ++ cs₂) = (c.hints ++ chunksHints cs₁) ++ chunksHints cs₂
    rw [chunksHints_append cs₁ cs₂, List.append_assoc]

private theorem chunksHints_allChunks_nil {T : Target} {lt : LegalTarget} {exits : List Sym}
    {nX maxB : Nat} :
    chunksHints (SegChunks.allChunks ([] : List (SegChunks T lt exits nX maxB))) = [] := rfl

private theorem chunksHints_allChunks_cons {T : Target} {lt : LegalTarget} {exits : List Sym}
    {nX maxB : Nat} (s : SegChunks T lt exits nX maxB)
    (ss : List (SegChunks T lt exits nX maxB)) :
    chunksHints (SegChunks.allChunks (s :: ss)) =
      chunksHints s.chunks ++ chunksHints (SegChunks.allChunks ss) := by
  change chunksHints (s.chunks ++ SegChunks.allChunks ss) = _
  exact chunksHints_append s.chunks (SegChunks.allChunks ss)

private theorem hints_singleton_eq {T : Target} {lt : LegalTarget} {exits : List Sym}
    {nX maxB : Nat} {a : List T.Hints} {s : SegChunks T lt exits nX maxB}
    (ha : a = chunksHints s.chunks) :
    a = chunksHints (SegChunks.allChunks [s]) := by
  rw [chunksHints_allChunks_cons, chunksHints_allChunks_nil, List.append_nil, ha]

private theorem hints_cons_eq {T : Target} {lt : LegalTarget} {exits : List Sym}
    {nX maxB : Nat} {a b : List T.Hints} {s : SegChunks T lt exits nX maxB}
    {ss : List (SegChunks T lt exits nX maxB)}
    (ha : a = chunksHints s.chunks)
    (hb : b = chunksHints (SegChunks.allChunks ss)) :
    a ++ b = chunksHints (SegChunks.allChunks (s :: ss)) := by
  rw [chunksHints_allChunks_cons, ha, hb]

private theorem hints_append_allChunks {T : Target} {lt : LegalTarget} {exits : List Sym}
    {nX maxB : Nat} {a b : List T.Hints} {ss₁ ss₂ : List (SegChunks T lt exits nX maxB)}
    (ha : a = chunksHints (SegChunks.allChunks ss₁))
    (hb : b = chunksHints (SegChunks.allChunks ss₂)) :
    a ++ b = chunksHints (SegChunks.allChunks (ss₁ ++ ss₂)) := by
  rw [SegChunks.allChunks_append, chunksHints_append, ha, hb]

private theorem h_Vivify_0 :
    [Oracle.Arm64.Vivify.hint_kissat_vivify_unreason,
      Oracle.Arm64.Vivify.hint_kissat_vivify_best_watch_slice] =
      chunksHints Arm64.Vivify.cert.part0.chunks := by
  t_kernel_rfl

private theorem h_Vivify_1 :
    [Oracle.Arm64.Vivify.hint_kissat_vivify_simplify] =
      chunksHints Arm64.Vivify.KissatVivifySimplify.cert.chunks := by
  t_kernel_rfl

private theorem h_Vivify_2 :
    [Oracle.Arm64.Vivify.hint_kissat_vivify_commit] =
      chunksHints Arm64.Vivify.KissatVivifyCommit.cert.chunks := by
  t_kernel_rfl

private theorem h_Vivify_3 :
    [Oracle.Arm64.Vivify.hint_kissat_vivify_mark_garbage] =
      chunksHints Arm64.Vivify.KissatVivifyMarkGarbage.cert.chunks := by
  t_kernel_rfl

private theorem h_Vivify_4 :
    [Oracle.Arm64.Vivify.hint_kissat_vivify_subsumes_binary,
      Oracle.Arm64.Vivify.hint_kissat_vivify_subsumes_clause] =
      chunksHints Arm64.Vivify.cert.part1.chunks := by
  t_kernel_rfl

private theorem h_Vivify_5 :
    [Oracle.Arm64.Vivify.hint_kissat_recompute_and_promote] =
      chunksHints Arm64.Vivify.KissatRecomputeAndPromote.cert.chunks := by
  t_kernel_rfl

private theorem h_Vivify_6 :
    [Oracle.Arm64.Vivify.hint_kissat_vivify_deduce] =
      chunksHints Arm64.Vivify.KissatVivifyDeduce.cert.chunks := by
  t_kernel_rfl

private theorem h_Vivify_7 :
    [Oracle.Arm64.Vivify.hint_kissat_vivify_best_implied,
      Oracle.Arm64.Vivify.hint_kissat_vivify_reestablish] =
      chunksHints Arm64.Vivify.cert.part2.chunks := by
  t_kernel_rfl

private theorem h_Vivify_8 :
    [Oracle.Arm64.Vivify.hint_kissat_vivify_instantiate] =
      chunksHints Arm64.Vivify.KissatVivifyInstantiate.cert.chunks := by
  t_kernel_rfl

private theorem h_Vivify_9 :
    [Oracle.Arm64.Vivify.hint_kissat_vivify_finish] =
      chunksHints Arm64.Vivify.KissatVivifyFinish.cert.chunks := by
  t_kernel_rfl

private theorem h_Vivify_10 :
    [Oracle.Arm64.Vivify.hint_kissat_vivify_sift_counts] =
      chunksHints Arm64.Vivify.cert.part3.chunks := by
  t_kernel_rfl

private theorem h_Vivify_11 :
    [Oracle.Arm64.Vivify.hint_kissat_vivify_sort_by_counts] =
      chunksHints Arm64.Vivify.KissatVivifySortByCounts.cert.chunks := by
  t_kernel_rfl

private theorem h_Vivify_12 :
    [Oracle.Arm64.Vivify.hint_kissat_vivify_clause] =
      chunksHints Arm64.Vivify.KissatVivifyClause.cert.chunks := by
  t_kernel_rfl

private theorem h_Vivify_13 :
    [Oracle.Arm64.Vivify.hint_kissat_vivify_tier_match] =
      chunksHints Arm64.Vivify.cert.part4.chunks := by
  t_kernel_rfl

private theorem h_Vivify_14 :
    [Oracle.Arm64.Vivify.hint_kissat_vivify_collect] =
      chunksHints Arm64.Vivify.KissatVivifyCollect.cert.chunks := by
  t_kernel_rfl

private theorem h_Vivify_15 :
    [Oracle.Arm64.Vivify.hint_kissat_vivify_sort_sift] =
      chunksHints Arm64.Vivify.KissatVivifySortSift.cert.chunks := by
  t_kernel_rfl

private theorem h_Vivify_16 :
    [Oracle.Arm64.Vivify.hint_kissat_vivify_sort_schedule] =
      chunksHints Arm64.Vivify.KissatVivifySortSchedule.cert.chunks := by
  t_kernel_rfl

private theorem h_Vivify_17 :
    [Oracle.Arm64.Vivify.hint_kissat_vivify_tier] =
      chunksHints Arm64.Vivify.cert.part5.chunks := by
  t_kernel_rfl

private theorem h_Vivify_18 :
    [Oracle.Arm64.Vivify.hint_kissat_vivify] =
      chunksHints Arm64.Vivify.KissatVivify.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Vivify :
    Oracle.Arm64.Vivify.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Vivify.cert.part0, Arm64.Vivify.KissatVivifySimplify.cert,
        Arm64.Vivify.KissatVivifyCommit.cert, Arm64.Vivify.KissatVivifyMarkGarbage.cert,
        Arm64.Vivify.cert.part1, Arm64.Vivify.KissatRecomputeAndPromote.cert,
        Arm64.Vivify.KissatVivifyDeduce.cert, Arm64.Vivify.cert.part2,
        Arm64.Vivify.KissatVivifyInstantiate.cert, Arm64.Vivify.KissatVivifyFinish.cert,
        Arm64.Vivify.cert.part3, Arm64.Vivify.KissatVivifySortByCounts.cert,
        Arm64.Vivify.KissatVivifyClause.cert, Arm64.Vivify.cert.part4,
        Arm64.Vivify.KissatVivifyCollect.cert, Arm64.Vivify.KissatVivifySortSift.cert,
        Arm64.Vivify.KissatVivifySortSchedule.cert, Arm64.Vivify.cert.part5,
        Arm64.Vivify.KissatVivify.cert]) := by
  change
    [Oracle.Arm64.Vivify.hint_kissat_vivify_unreason,
      Oracle.Arm64.Vivify.hint_kissat_vivify_best_watch_slice] ++
    ([Oracle.Arm64.Vivify.hint_kissat_vivify_simplify] ++
    ([Oracle.Arm64.Vivify.hint_kissat_vivify_commit] ++
    ([Oracle.Arm64.Vivify.hint_kissat_vivify_mark_garbage] ++
    ([Oracle.Arm64.Vivify.hint_kissat_vivify_subsumes_binary,
      Oracle.Arm64.Vivify.hint_kissat_vivify_subsumes_clause] ++
    ([Oracle.Arm64.Vivify.hint_kissat_recompute_and_promote] ++
    ([Oracle.Arm64.Vivify.hint_kissat_vivify_deduce] ++
    ([Oracle.Arm64.Vivify.hint_kissat_vivify_best_implied,
      Oracle.Arm64.Vivify.hint_kissat_vivify_reestablish] ++
    ([Oracle.Arm64.Vivify.hint_kissat_vivify_instantiate] ++
    ([Oracle.Arm64.Vivify.hint_kissat_vivify_finish] ++
    ([Oracle.Arm64.Vivify.hint_kissat_vivify_sift_counts] ++
    ([Oracle.Arm64.Vivify.hint_kissat_vivify_sort_by_counts] ++
    ([Oracle.Arm64.Vivify.hint_kissat_vivify_clause] ++
    ([Oracle.Arm64.Vivify.hint_kissat_vivify_tier_match] ++
    ([Oracle.Arm64.Vivify.hint_kissat_vivify_collect] ++
    ([Oracle.Arm64.Vivify.hint_kissat_vivify_sort_sift] ++
    ([Oracle.Arm64.Vivify.hint_kissat_vivify_sort_schedule] ++
    ([Oracle.Arm64.Vivify.hint_kissat_vivify_tier] ++
    [Oracle.Arm64.Vivify.hint_kissat_vivify]
    ))))))))))))))))) = _
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Vivify_0
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Vivify_1
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Vivify_2
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Vivify_3
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Vivify_4
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Vivify_5
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Vivify_6
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Vivify_7
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Vivify_8
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Vivify_9
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Vivify_10
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Vivify_11
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Vivify_12
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Vivify_13
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Vivify_14
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Vivify_15
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Vivify_16
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Vivify_17
  exact hints_singleton_eq (T := armTarget) h_Vivify_18

private theorem h_Backbone_0 :
    [Oracle.Arm64.Backbone.hint_kissat_schedule_backbone_candidates] =
      chunksHints Arm64.Backbone.cert.part0.chunks := by
  t_kernel_rfl

private theorem h_Backbone_1 :
    [Oracle.Arm64.Backbone.hint_kissat_keep_backbone_candidates] =
      chunksHints Arm64.Backbone.KissatKeepBackboneCandidates.cert.chunks := by
  t_kernel_rfl

private theorem h_Backbone_2 :
    [Oracle.Arm64.Backbone.hint_kissat_backbone_backtrack,
      Oracle.Arm64.Backbone.hint_kissat_backbone_propagate,
      Oracle.Arm64.Backbone.hint_kissat_backbone_analyze] =
      chunksHints Arm64.Backbone.cert.part1.chunks := by
  t_kernel_rfl

private theorem h_Backbone_3 :
    [Oracle.Arm64.Backbone.hint_kissat_backbone_round] =
      chunksHints Arm64.Backbone.KissatBackboneRound.cert.chunks := by
  t_kernel_rfl

private theorem h_Backbone_4 :
    [Oracle.Arm64.Backbone.hint_kissat_binary_clauses_backbone] =
      chunksHints Arm64.Backbone.KissatBinaryClausesBackbone.cert.chunks := by
  t_kernel_rfl

private theorem h_Backbone_5 :
    [Oracle.Arm64.Backbone.hint_kissat_count_watches] =
      chunksHints Arm64.Backbone.cert.part2.chunks := by
  t_kernel_rfl

theorem h_sub_Backbone :
    Oracle.Arm64.Backbone.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Backbone.cert.part0, Arm64.Backbone.KissatKeepBackboneCandidates.cert,
        Arm64.Backbone.cert.part1, Arm64.Backbone.KissatBackboneRound.cert,
        Arm64.Backbone.KissatBinaryClausesBackbone.cert, Arm64.Backbone.cert.part2]) := by
  change
    [Oracle.Arm64.Backbone.hint_kissat_schedule_backbone_candidates] ++
    ([Oracle.Arm64.Backbone.hint_kissat_keep_backbone_candidates] ++
    ([Oracle.Arm64.Backbone.hint_kissat_backbone_backtrack,
      Oracle.Arm64.Backbone.hint_kissat_backbone_propagate,
      Oracle.Arm64.Backbone.hint_kissat_backbone_analyze] ++
    ([Oracle.Arm64.Backbone.hint_kissat_backbone_round] ++
    ([Oracle.Arm64.Backbone.hint_kissat_binary_clauses_backbone] ++
    [Oracle.Arm64.Backbone.hint_kissat_count_watches]
    )))) = _
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Backbone_0
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Backbone_1
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Backbone_2
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Backbone_3
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Backbone_4
  exact hints_singleton_eq (T := armTarget) h_Backbone_5

private theorem h_Transitive_0 :
    [Oracle.Arm64.Transitive.hint_kissat_transitive_reduce_literal] =
      chunksHints Arm64.Transitive.KissatTransitiveReduceLiteral.cert.chunks := by
  t_kernel_rfl

private theorem h_Transitive_1 :
    [Oracle.Arm64.Transitive.hint_kissat_transitive_less] =
      chunksHints Arm64.Transitive.cert.part0.chunks := by
  t_kernel_rfl

private theorem h_Transitive_2 :
    [Oracle.Arm64.Transitive.hint_kissat_transitive_sort_candidates] =
      chunksHints Arm64.Transitive.KissatTransitiveSortCandidates.cert.chunks := by
  t_kernel_rfl

private theorem h_Transitive_3 :
    [Oracle.Arm64.Transitive.hint_kissat_transitive_reduction] =
      chunksHints Arm64.Transitive.cert.part1.chunks := by
  t_kernel_rfl

theorem h_sub_Transitive :
    Oracle.Arm64.Transitive.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Transitive.KissatTransitiveReduceLiteral.cert, Arm64.Transitive.cert.part0,
        Arm64.Transitive.KissatTransitiveSortCandidates.cert, Arm64.Transitive.cert.part1]) := by
  change
    [Oracle.Arm64.Transitive.hint_kissat_transitive_reduce_literal] ++
    ([Oracle.Arm64.Transitive.hint_kissat_transitive_less] ++
    ([Oracle.Arm64.Transitive.hint_kissat_transitive_sort_candidates] ++
    [Oracle.Arm64.Transitive.hint_kissat_transitive_reduction]
    )) = _
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Transitive_0
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Transitive_1
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Transitive_2
  exact hints_singleton_eq (T := armTarget) h_Transitive_3

private theorem h_Substitute_0 :
    [Oracle.Arm64.Substitute.hint_kissat_tarjan_pop_scc] =
      chunksHints Arm64.Substitute.cert.part0.chunks := by
  t_kernel_rfl

private theorem h_Substitute_1 :
    [Oracle.Arm64.Substitute.hint_kissat_determine_representatives] =
      chunksHints Arm64.Substitute.KissatDetermineRepresentatives.cert.chunks := by
  t_kernel_rfl

private theorem h_Substitute_2 :
    [Oracle.Arm64.Substitute.hint_kissat_substitute_eliminate_vars] =
      chunksHints Arm64.Substitute.cert.part1.chunks := by
  t_kernel_rfl

private theorem h_Substitute_3 :
    [Oracle.Arm64.Substitute.hint_kissat_substitute_binaries] =
      chunksHints Arm64.Substitute.KissatSubstituteBinaries.cert.chunks := by
  t_kernel_rfl

private theorem h_Substitute_4 :
    [Oracle.Arm64.Substitute.hint_kissat_substitute_clauses] =
      chunksHints Arm64.Substitute.KissatSubstituteClauses.cert.chunks := by
  t_kernel_rfl

private theorem h_Substitute_5 :
    [Oracle.Arm64.Substitute.hint_kissat_substitute] =
      chunksHints Arm64.Substitute.cert.part2.chunks := by
  t_kernel_rfl

theorem h_sub_Substitute :
    Oracle.Arm64.Substitute.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Substitute.cert.part0, Arm64.Substitute.KissatDetermineRepresentatives.cert,
        Arm64.Substitute.cert.part1, Arm64.Substitute.KissatSubstituteBinaries.cert,
        Arm64.Substitute.KissatSubstituteClauses.cert, Arm64.Substitute.cert.part2]) := by
  change
    [Oracle.Arm64.Substitute.hint_kissat_tarjan_pop_scc] ++
    ([Oracle.Arm64.Substitute.hint_kissat_determine_representatives] ++
    ([Oracle.Arm64.Substitute.hint_kissat_substitute_eliminate_vars] ++
    ([Oracle.Arm64.Substitute.hint_kissat_substitute_binaries] ++
    ([Oracle.Arm64.Substitute.hint_kissat_substitute_clauses] ++
    [Oracle.Arm64.Substitute.hint_kissat_substitute]
    )))) = _
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Substitute_0
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Substitute_1
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Substitute_2
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Substitute_3
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Substitute_4
  exact hints_singleton_eq (T := armTarget) h_Substitute_5

private theorem h_Dense_0 :
    [Oracle.Arm64.Dense.hint_kissat_count_occurrences] =
      chunksHints Arm64.Dense.cert.part0.chunks := by
  t_kernel_rfl

private theorem h_Dense_1 :
    [Oracle.Arm64.Dense.hint_kissat_enter_dense_mode_opts] =
      chunksHints Arm64.Dense.KissatEnterDenseModeOpts.cert.chunks := by
  t_kernel_rfl

private theorem h_Dense_2 :
    [Oracle.Arm64.Dense.hint_kissat_enter_dense_mode_extended,
      Oracle.Arm64.Dense.hint_kissat_enter_dense_mode_cong,
      Oracle.Arm64.Dense.hint_kissat_enter_dense_mode,
      Oracle.Arm64.Dense.hint_kissat_resume_sparse_nosort,
      Oracle.Arm64.Dense.hint_kissat_resume_sparse_mode] =
      chunksHints Arm64.Dense.cert.part1.chunks := by
  t_kernel_rfl

private theorem h_Dense_3 :
    [Oracle.Arm64.Dense.hint_kissat_dense_propagate_literal] =
      chunksHints Arm64.Dense.KissatDensePropagateLiteral.cert.chunks := by
  t_kernel_rfl

private theorem h_Dense_4 :
    [Oracle.Arm64.Dense.hint_kissat_dense_propagate] =
      chunksHints Arm64.Dense.cert.part2.chunks := by
  t_kernel_rfl

private theorem h_Dense_5 :
    [Oracle.Arm64.Dense.hint_kissat_dense_flush_units] =
      chunksHints Arm64.Dense.KissatDenseFlushUnits.cert.chunks := by
  t_kernel_rfl

private theorem h_Dense_6 :
    [Oracle.Arm64.Dense.hint_kissat_forward_mark_removed_clause] =
      chunksHints Arm64.Dense.cert.part3.chunks := by
  t_kernel_rfl

theorem h_sub_Dense :
    Oracle.Arm64.Dense.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Dense.cert.part0, Arm64.Dense.KissatEnterDenseModeOpts.cert,
        Arm64.Dense.cert.part1, Arm64.Dense.KissatDensePropagateLiteral.cert,
        Arm64.Dense.cert.part2, Arm64.Dense.KissatDenseFlushUnits.cert,
        Arm64.Dense.cert.part3]) := by
  change
    [Oracle.Arm64.Dense.hint_kissat_count_occurrences] ++
    ([Oracle.Arm64.Dense.hint_kissat_enter_dense_mode_opts] ++
    ([Oracle.Arm64.Dense.hint_kissat_enter_dense_mode_extended,
      Oracle.Arm64.Dense.hint_kissat_enter_dense_mode_cong,
      Oracle.Arm64.Dense.hint_kissat_enter_dense_mode,
      Oracle.Arm64.Dense.hint_kissat_resume_sparse_nosort,
      Oracle.Arm64.Dense.hint_kissat_resume_sparse_mode] ++
    ([Oracle.Arm64.Dense.hint_kissat_dense_propagate_literal] ++
    ([Oracle.Arm64.Dense.hint_kissat_dense_propagate] ++
    ([Oracle.Arm64.Dense.hint_kissat_dense_flush_units] ++
    [Oracle.Arm64.Dense.hint_kissat_forward_mark_removed_clause]
    ))))) = _
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Dense_0
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Dense_1
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Dense_2
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Dense_3
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Dense_4
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Dense_5
  exact hints_singleton_eq (T := armTarget) h_Dense_6

end LeanQbe.T.Arm64.KissatFidelityObjS2
