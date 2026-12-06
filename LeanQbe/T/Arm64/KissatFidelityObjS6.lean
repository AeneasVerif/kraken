/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Definition
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Definition
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Definition.KissatDefKittenAnalyzeFallback
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Definition.KissatDefKittenCoreFallback
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Definition.KissatDefCertifyUnit
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Definition.KissatFindDefinitionFallback
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Definition.KissatDefKittenPropagate
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Definition.KissatDefKittenAnalyze
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Definition.KissatDefKittenSolve
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Definition.KissatDefKittenCore
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Definition.KissatDefKittenShrinkAndShuffle
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Definition.KissatDefKittenExtractAndSolve
import LeanQbe.T.FlatLemmas

/-!
# Kissat Hint-Equality Shard `S6` for `Arm64.KissatFidelityObj`
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.KissatFidelityObjS6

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

private theorem h_Definition_0 :
    [Oracle.Arm64.Definition.hint_kissat_def_kitten_watch_fallback,
      Oracle.Arm64.Definition.hint_kissat_def_kitten_assign_fallback,
      Oracle.Arm64.Definition.hint_kissat_def_kitten_mtf_fallback,
      Oracle.Arm64.Definition.hint_kissat_def_kitten_backtrack_fallback,
      Oracle.Arm64.Definition.hint_kissat_def_kitten_propagate_fallback,
      Oracle.Arm64.Definition.hint_kissat_def_kitten_analyze_clause_fallback] =
      chunksHints Arm64.Definition.cert.part0.chunks := by
  t_kernel_rfl

private theorem h_Definition_1 :
    [Oracle.Arm64.Definition.hint_kissat_def_kitten_analyze_fallback] =
      chunksHints Arm64.Definition.KissatDefKittenAnalyzeFallback.cert.chunks := by
  t_kernel_rfl

private theorem h_Definition_2 :
    [Oracle.Arm64.Definition.hint_kissat_def_kitten_solve_fallback] =
      chunksHints Arm64.Definition.cert.part1.chunks := by
  t_kernel_rfl

private theorem h_Definition_3 :
    [Oracle.Arm64.Definition.hint_kissat_def_kitten_core_fallback] =
      chunksHints Arm64.Definition.KissatDefKittenCoreFallback.cert.chunks := by
  t_kernel_rfl

private theorem h_Definition_4 :
    [Oracle.Arm64.Definition.hint_kissat_def_certify_unit] =
      chunksHints Arm64.Definition.KissatDefCertifyUnit.cert.chunks := by
  t_kernel_rfl

private theorem h_Definition_5 :
    [Oracle.Arm64.Definition.hint_kissat_find_definition_fallback] =
      chunksHints Arm64.Definition.KissatFindDefinitionFallback.cert.chunks := by
  t_kernel_rfl

private theorem h_Definition_6 :
    [Oracle.Arm64.Definition.hint_kissat_find_gates_fallback,
      Oracle.Arm64.Definition.hint_kissat_def_kitten_max_vars,
      Oracle.Arm64.Definition.hint_kissat_def_kitten_add_ticks,
      Oracle.Arm64.Definition.hint_kissat_def_kitten_watch,
      Oracle.Arm64.Definition.hint_kissat_def_kitten_assign,
      Oracle.Arm64.Definition.hint_kissat_def_kitten_mtf,
      Oracle.Arm64.Definition.hint_kissat_def_kitten_backtrack] =
      chunksHints Arm64.Definition.cert.part2.chunks := by
  t_kernel_rfl

private theorem h_Definition_7 :
    [Oracle.Arm64.Definition.hint_kissat_def_kitten_propagate] =
      chunksHints Arm64.Definition.KissatDefKittenPropagate.cert.chunks := by
  t_kernel_rfl

private theorem h_Definition_8 :
    [Oracle.Arm64.Definition.hint_kissat_def_kitten_analyze_clause] =
      chunksHints Arm64.Definition.cert.part3.chunks := by
  t_kernel_rfl

private theorem h_Definition_9 :
    [Oracle.Arm64.Definition.hint_kissat_def_kitten_analyze] =
      chunksHints Arm64.Definition.KissatDefKittenAnalyze.cert.chunks := by
  t_kernel_rfl

private theorem h_Definition_10 :
    [Oracle.Arm64.Definition.hint_kissat_def_kitten_solve] =
      chunksHints Arm64.Definition.KissatDefKittenSolve.cert.chunks := by
  t_kernel_rfl

private theorem h_Definition_11 :
    [Oracle.Arm64.Definition.hint_kissat_def_kitten_core] =
      chunksHints Arm64.Definition.KissatDefKittenCore.cert.chunks := by
  t_kernel_rfl

private theorem h_Definition_12 :
    [Oracle.Arm64.Definition.hint_kissat_def_pick_random] =
      chunksHints Arm64.Definition.cert.part4.chunks := by
  t_kernel_rfl

private theorem h_Definition_13 :
    [Oracle.Arm64.Definition.hint_kissat_def_kitten_shrink_and_shuffle] =
      chunksHints Arm64.Definition.KissatDefKittenShrinkAndShuffle.cert.chunks := by
  t_kernel_rfl

private theorem h_Definition_14 :
    [Oracle.Arm64.Definition.hint_kissat_def_kitten_extract_and_solve] =
      chunksHints Arm64.Definition.KissatDefKittenExtractAndSolve.cert.chunks := by
  t_kernel_rfl

private theorem h_Definition_15 :
    [Oracle.Arm64.Definition.hint_kissat_find_definition_dir,
      Oracle.Arm64.Definition.hint_kissat_find_definition,
      Oracle.Arm64.Definition.hint_kissat_find_gates_dir,
      Oracle.Arm64.Definition.hint_kissat_find_gates] =
      chunksHints Arm64.Definition.cert.part5.chunks := by
  t_kernel_rfl

theorem h_sub_Definition :
    Oracle.Arm64.Definition.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Definition.cert.part0, Arm64.Definition.KissatDefKittenAnalyzeFallback.cert,
        Arm64.Definition.cert.part1, Arm64.Definition.KissatDefKittenCoreFallback.cert,
        Arm64.Definition.KissatDefCertifyUnit.cert,
        Arm64.Definition.KissatFindDefinitionFallback.cert, Arm64.Definition.cert.part2,
        Arm64.Definition.KissatDefKittenPropagate.cert, Arm64.Definition.cert.part3,
        Arm64.Definition.KissatDefKittenAnalyze.cert,
        Arm64.Definition.KissatDefKittenSolve.cert,
        Arm64.Definition.KissatDefKittenCore.cert, Arm64.Definition.cert.part4,
        Arm64.Definition.KissatDefKittenShrinkAndShuffle.cert,
        Arm64.Definition.KissatDefKittenExtractAndSolve.cert, Arm64.Definition.cert.part5]) := by
  change
    [Oracle.Arm64.Definition.hint_kissat_def_kitten_watch_fallback,
      Oracle.Arm64.Definition.hint_kissat_def_kitten_assign_fallback,
      Oracle.Arm64.Definition.hint_kissat_def_kitten_mtf_fallback,
      Oracle.Arm64.Definition.hint_kissat_def_kitten_backtrack_fallback,
      Oracle.Arm64.Definition.hint_kissat_def_kitten_propagate_fallback,
      Oracle.Arm64.Definition.hint_kissat_def_kitten_analyze_clause_fallback] ++
    ([Oracle.Arm64.Definition.hint_kissat_def_kitten_analyze_fallback] ++
    ([Oracle.Arm64.Definition.hint_kissat_def_kitten_solve_fallback] ++
    ([Oracle.Arm64.Definition.hint_kissat_def_kitten_core_fallback] ++
    ([Oracle.Arm64.Definition.hint_kissat_def_certify_unit] ++
    ([Oracle.Arm64.Definition.hint_kissat_find_definition_fallback] ++
    ([Oracle.Arm64.Definition.hint_kissat_find_gates_fallback,
      Oracle.Arm64.Definition.hint_kissat_def_kitten_max_vars,
      Oracle.Arm64.Definition.hint_kissat_def_kitten_add_ticks,
      Oracle.Arm64.Definition.hint_kissat_def_kitten_watch,
      Oracle.Arm64.Definition.hint_kissat_def_kitten_assign,
      Oracle.Arm64.Definition.hint_kissat_def_kitten_mtf,
      Oracle.Arm64.Definition.hint_kissat_def_kitten_backtrack] ++
    ([Oracle.Arm64.Definition.hint_kissat_def_kitten_propagate] ++
    ([Oracle.Arm64.Definition.hint_kissat_def_kitten_analyze_clause] ++
    ([Oracle.Arm64.Definition.hint_kissat_def_kitten_analyze] ++
    ([Oracle.Arm64.Definition.hint_kissat_def_kitten_solve] ++
    ([Oracle.Arm64.Definition.hint_kissat_def_kitten_core] ++
    ([Oracle.Arm64.Definition.hint_kissat_def_pick_random] ++
    ([Oracle.Arm64.Definition.hint_kissat_def_kitten_shrink_and_shuffle] ++
    ([Oracle.Arm64.Definition.hint_kissat_def_kitten_extract_and_solve] ++
    [Oracle.Arm64.Definition.hint_kissat_find_definition_dir,
      Oracle.Arm64.Definition.hint_kissat_find_definition,
      Oracle.Arm64.Definition.hint_kissat_find_gates_dir,
      Oracle.Arm64.Definition.hint_kissat_find_gates]
    )))))))))))))) = _
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Definition_0
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Definition_1
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Definition_2
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Definition_3
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Definition_4
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Definition_5
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Definition_6
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Definition_7
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Definition_8
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Definition_9
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Definition_10
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Definition_11
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Definition_12
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Definition_13
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Definition_14
  exact hints_singleton_eq (T := armTarget) h_Definition_15

end LeanQbe.T.Arm64.KissatFidelityObjS6
