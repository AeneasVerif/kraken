/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Vivify
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifyCommit
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifyDeduce
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifyInstantiate
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifyFinish
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifyClause
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifyCollect
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Vivify.KissatVivifySortSift
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Backbone
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Backbone
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Transitive
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Transitive
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Substitute
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Substitute
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Dense
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Dense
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
      Oracle.Arm64.Vivify.hint_kissat_vivify_best_watch_slice,
      Oracle.Arm64.Vivify.hint_kissat_vivify_simplify] =
      chunksHints Arm64.Vivify.cert.part0.chunks := by
  t_kernel_rfl

private theorem h_Vivify_1 :
    [Oracle.Arm64.Vivify.hint_kissat_vivify_commit] =
      chunksHints Arm64.Vivify.KissatVivifyCommit.cert.chunks := by
  t_kernel_rfl

private theorem h_Vivify_2 :
    [Oracle.Arm64.Vivify.hint_kissat_vivify_mark_garbage,
      Oracle.Arm64.Vivify.hint_kissat_vivify_subsumes_binary,
      Oracle.Arm64.Vivify.hint_kissat_vivify_subsumes_clause,
      Oracle.Arm64.Vivify.hint_kissat_recompute_and_promote] =
      chunksHints Arm64.Vivify.cert.part1.chunks := by
  t_kernel_rfl

private theorem h_Vivify_3 :
    [Oracle.Arm64.Vivify.hint_kissat_vivify_deduce] =
      chunksHints Arm64.Vivify.KissatVivifyDeduce.cert.chunks := by
  t_kernel_rfl

private theorem h_Vivify_4 :
    [Oracle.Arm64.Vivify.hint_kissat_vivify_best_implied,
      Oracle.Arm64.Vivify.hint_kissat_vivify_reestablish,
      Oracle.Arm64.Vivify.hint_kissat_vivify_instantiate_check] =
      chunksHints Arm64.Vivify.cert.part2.chunks := by
  t_kernel_rfl

private theorem h_Vivify_5 :
    [Oracle.Arm64.Vivify.hint_kissat_vivify_instantiate] =
      chunksHints Arm64.Vivify.KissatVivifyInstantiate.cert.chunks := by
  t_kernel_rfl

private theorem h_Vivify_6 :
    [Oracle.Arm64.Vivify.hint_kissat_vivify_finish] =
      chunksHints Arm64.Vivify.KissatVivifyFinish.cert.chunks := by
  t_kernel_rfl

private theorem h_Vivify_7 :
    [Oracle.Arm64.Vivify.hint_kissat_vivify_sift_counts,
      Oracle.Arm64.Vivify.hint_kissat_vivify_sort_by_counts,
      Oracle.Arm64.Vivify.hint_kissat_vivify_has_root_lit,
      Oracle.Arm64.Vivify.hint_kissat_vivify_root_simplify,
      Oracle.Arm64.Vivify.hint_kissat_vivify_reuse_prefix] =
      chunksHints Arm64.Vivify.cert.part3.chunks := by
  t_kernel_rfl

private theorem h_Vivify_8 :
    [Oracle.Arm64.Vivify.hint_kissat_vivify_clause] =
      chunksHints Arm64.Vivify.KissatVivifyClause.cert.chunks := by
  t_kernel_rfl

private theorem h_Vivify_9 :
    [Oracle.Arm64.Vivify.hint_kissat_vivify_tier_match] =
      chunksHints Arm64.Vivify.cert.part4.chunks := by
  t_kernel_rfl

private theorem h_Vivify_10 :
    [Oracle.Arm64.Vivify.hint_kissat_vivify_collect] =
      chunksHints Arm64.Vivify.KissatVivifyCollect.cert.chunks := by
  t_kernel_rfl

private theorem h_Vivify_11 :
    [Oracle.Arm64.Vivify.hint_kissat_vivify_sort_sift] =
      chunksHints Arm64.Vivify.KissatVivifySortSift.cert.chunks := by
  t_kernel_rfl

private theorem h_Vivify_12 :
    [Oracle.Arm64.Vivify.hint_kissat_vivify_sort_schedule,
      Oracle.Arm64.Vivify.hint_kissat_vivify_tier, Oracle.Arm64.Vivify.hint_kissat_vivify] =
      chunksHints Arm64.Vivify.cert.part5.chunks := by
  t_kernel_rfl

theorem h_sub_Vivify :
    Oracle.Arm64.Vivify.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Vivify.cert.part0, Arm64.Vivify.KissatVivifyCommit.cert,
        Arm64.Vivify.cert.part1, Arm64.Vivify.KissatVivifyDeduce.cert,
        Arm64.Vivify.cert.part2, Arm64.Vivify.KissatVivifyInstantiate.cert,
        Arm64.Vivify.KissatVivifyFinish.cert, Arm64.Vivify.cert.part3,
        Arm64.Vivify.KissatVivifyClause.cert, Arm64.Vivify.cert.part4,
        Arm64.Vivify.KissatVivifyCollect.cert, Arm64.Vivify.KissatVivifySortSift.cert,
        Arm64.Vivify.cert.part5]) := by
  change
    [Oracle.Arm64.Vivify.hint_kissat_vivify_unreason,
      Oracle.Arm64.Vivify.hint_kissat_vivify_best_watch_slice,
      Oracle.Arm64.Vivify.hint_kissat_vivify_simplify] ++
    ([Oracle.Arm64.Vivify.hint_kissat_vivify_commit] ++
    ([Oracle.Arm64.Vivify.hint_kissat_vivify_mark_garbage,
      Oracle.Arm64.Vivify.hint_kissat_vivify_subsumes_binary,
      Oracle.Arm64.Vivify.hint_kissat_vivify_subsumes_clause,
      Oracle.Arm64.Vivify.hint_kissat_recompute_and_promote] ++
    ([Oracle.Arm64.Vivify.hint_kissat_vivify_deduce] ++
    ([Oracle.Arm64.Vivify.hint_kissat_vivify_best_implied,
      Oracle.Arm64.Vivify.hint_kissat_vivify_reestablish,
      Oracle.Arm64.Vivify.hint_kissat_vivify_instantiate_check] ++
    ([Oracle.Arm64.Vivify.hint_kissat_vivify_instantiate] ++
    ([Oracle.Arm64.Vivify.hint_kissat_vivify_finish] ++
    ([Oracle.Arm64.Vivify.hint_kissat_vivify_sift_counts,
      Oracle.Arm64.Vivify.hint_kissat_vivify_sort_by_counts,
      Oracle.Arm64.Vivify.hint_kissat_vivify_has_root_lit,
      Oracle.Arm64.Vivify.hint_kissat_vivify_root_simplify,
      Oracle.Arm64.Vivify.hint_kissat_vivify_reuse_prefix] ++
    ([Oracle.Arm64.Vivify.hint_kissat_vivify_clause] ++
    ([Oracle.Arm64.Vivify.hint_kissat_vivify_tier_match] ++
    ([Oracle.Arm64.Vivify.hint_kissat_vivify_collect] ++
    ([Oracle.Arm64.Vivify.hint_kissat_vivify_sort_sift] ++
    [Oracle.Arm64.Vivify.hint_kissat_vivify_sort_schedule,
      Oracle.Arm64.Vivify.hint_kissat_vivify_tier, Oracle.Arm64.Vivify.hint_kissat_vivify]
    ))))))))))) = _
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
  exact hints_singleton_eq (T := armTarget) h_Vivify_12

theorem h_sub_Backbone :
    Oracle.Arm64.Backbone.hints =
      chunksHints Arm64.Backbone.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Transitive :
    Oracle.Arm64.Transitive.hints =
      chunksHints Arm64.Transitive.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Substitute :
    Oracle.Arm64.Substitute.hints =
      chunksHints Arm64.Substitute.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Dense :
    Oracle.Arm64.Dense.hints =
      chunksHints Arm64.Dense.cert.chunks := by
  t_kernel_rfl

end LeanQbe.T.Arm64.KissatFidelityObjS2
