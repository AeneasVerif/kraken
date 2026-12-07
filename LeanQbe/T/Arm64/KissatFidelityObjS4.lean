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
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Kitten.KittenAnalyze
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Kitten.KittenRecordInconsistentCid
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Kitten.KittenComputeFailingCid
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Kitten.KittenSaveCoreToTop
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Kitten.KittenSolve
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Kitten.KittenFlipLiteral
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Sweep
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep.KissatSweepAddCone
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep.KissatSweepRandomizePhases
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep.KissatSweepSimulate
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep.KissatSweepRefinePartitionStack
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep.KissatSweepBackboneUnits
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep.KissatSweepSubstituteArena
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep.KissatSweepSubstituteLiteral
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep.KissatSweepEquivalenceClasses
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep.KissatSweepVariable
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep.KissatSweepCollectCandidates
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Sweep.KissatSweepVariables
import LeanQbe.T.FlatLemmas

/-!
# Kissat Hint-Equality Shard `S4` for `Arm64.KissatFidelityObj`
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.KissatFidelityObjS4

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

private theorem h_Kitten_0 :
    [Oracle.Arm64.Kitten.hint_kitten_max_vars, Oracle.Arm64.Kitten.hint_kitten_add_ticks] =
      chunksHints Arm64.Kitten.cert.part0.chunks := by
  t_kernel_rfl

private theorem h_Kitten_1 :
    [Oracle.Arm64.Kitten.hint_kitten_init] =
      chunksHints Arm64.Kitten.KittenInit.cert.chunks := by
  t_kernel_rfl

private theorem h_Kitten_2 :
    [Oracle.Arm64.Kitten.hint_kitten_watch_clause] =
      chunksHints Arm64.Kitten.cert.part1.chunks := by
  t_kernel_rfl

private theorem h_Kitten_3 :
    [Oracle.Arm64.Kitten.hint_kitten_assign] =
      chunksHints Arm64.Kitten.KittenAssign.cert.chunks := by
  t_kernel_rfl

private theorem h_Kitten_4 :
    [Oracle.Arm64.Kitten.hint_kitten_add_clause] =
      chunksHints Arm64.Kitten.KittenAddClause.cert.chunks := by
  t_kernel_rfl

private theorem h_Kitten_5 :
    [Oracle.Arm64.Kitten.hint_kitten_move_to_front, Oracle.Arm64.Kitten.hint_kitten_backtrack] =
      chunksHints Arm64.Kitten.cert.part2.chunks := by
  t_kernel_rfl

private theorem h_Kitten_6 :
    [Oracle.Arm64.Kitten.hint_kitten_propagate] =
      chunksHints Arm64.Kitten.KittenPropagate.cert.chunks := by
  t_kernel_rfl

private theorem h_Kitten_7 :
    [Oracle.Arm64.Kitten.hint_kitten_analyze_clause] =
      chunksHints Arm64.Kitten.cert.part3.chunks := by
  t_kernel_rfl

private theorem h_Kitten_8 :
    [Oracle.Arm64.Kitten.hint_kitten_analyze] =
      chunksHints Arm64.Kitten.KittenAnalyze.cert.chunks := by
  t_kernel_rfl

private theorem h_Kitten_9 :
    [Oracle.Arm64.Kitten.hint_kitten_record_inconsistent_cid] =
      chunksHints Arm64.Kitten.KittenRecordInconsistentCid.cert.chunks := by
  t_kernel_rfl

private theorem h_Kitten_10 :
    [Oracle.Arm64.Kitten.hint_kitten_compute_failing_cid] =
      chunksHints Arm64.Kitten.KittenComputeFailingCid.cert.chunks := by
  t_kernel_rfl

private theorem h_Kitten_11 :
    [Oracle.Arm64.Kitten.hint_kitten_save_core_to_top] =
      chunksHints Arm64.Kitten.KittenSaveCoreToTop.cert.chunks := by
  t_kernel_rfl

private theorem h_Kitten_12 :
    [Oracle.Arm64.Kitten.hint_kitten_solve] =
      chunksHints Arm64.Kitten.KittenSolve.cert.chunks := by
  t_kernel_rfl

private theorem h_Kitten_13 :
    [Oracle.Arm64.Kitten.hint_kitten_flip_literal] =
      chunksHints Arm64.Kitten.KittenFlipLiteral.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Kitten :
    Oracle.Arm64.Kitten.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Kitten.cert.part0, Arm64.Kitten.KittenInit.cert, Arm64.Kitten.cert.part1,
        Arm64.Kitten.KittenAssign.cert, Arm64.Kitten.KittenAddClause.cert,
        Arm64.Kitten.cert.part2, Arm64.Kitten.KittenPropagate.cert, Arm64.Kitten.cert.part3,
        Arm64.Kitten.KittenAnalyze.cert, Arm64.Kitten.KittenRecordInconsistentCid.cert,
        Arm64.Kitten.KittenComputeFailingCid.cert, Arm64.Kitten.KittenSaveCoreToTop.cert,
        Arm64.Kitten.KittenSolve.cert, Arm64.Kitten.KittenFlipLiteral.cert]) := by
  change
    [Oracle.Arm64.Kitten.hint_kitten_max_vars, Oracle.Arm64.Kitten.hint_kitten_add_ticks] ++
    ([Oracle.Arm64.Kitten.hint_kitten_init] ++
    ([Oracle.Arm64.Kitten.hint_kitten_watch_clause] ++
    ([Oracle.Arm64.Kitten.hint_kitten_assign] ++
    ([Oracle.Arm64.Kitten.hint_kitten_add_clause] ++
    ([Oracle.Arm64.Kitten.hint_kitten_move_to_front,
      Oracle.Arm64.Kitten.hint_kitten_backtrack] ++
    ([Oracle.Arm64.Kitten.hint_kitten_propagate] ++
    ([Oracle.Arm64.Kitten.hint_kitten_analyze_clause] ++
    ([Oracle.Arm64.Kitten.hint_kitten_analyze] ++
    ([Oracle.Arm64.Kitten.hint_kitten_record_inconsistent_cid] ++
    ([Oracle.Arm64.Kitten.hint_kitten_compute_failing_cid] ++
    ([Oracle.Arm64.Kitten.hint_kitten_save_core_to_top] ++
    ([Oracle.Arm64.Kitten.hint_kitten_solve] ++
    [Oracle.Arm64.Kitten.hint_kitten_flip_literal]
    )))))))))))) = _
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Kitten_0
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Kitten_1
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Kitten_2
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Kitten_3
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Kitten_4
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Kitten_5
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Kitten_6
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Kitten_7
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Kitten_8
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Kitten_9
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Kitten_10
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Kitten_11
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Kitten_12
  exact hints_singleton_eq (T := armTarget) h_Kitten_13

private theorem h_Sweep_0 :
    [Oracle.Arm64.Sweep.hint_kissat_sweep_apply_core,
      Oracle.Arm64.Sweep.hint_kissat_sweep_add_imported_clause] =
      chunksHints Arm64.Sweep.cert.part0.chunks := by
  t_kernel_rfl

private theorem h_Sweep_1 :
    [Oracle.Arm64.Sweep.hint_kissat_sweep_add_cone] =
      chunksHints Arm64.Sweep.KissatSweepAddCone.cert.chunks := by
  t_kernel_rfl

private theorem h_Sweep_2 :
    [Oracle.Arm64.Sweep.hint_kissat_sweep_refine_signatures] =
      chunksHints Arm64.Sweep.cert.part1.chunks := by
  t_kernel_rfl

private theorem h_Sweep_3 :
    [Oracle.Arm64.Sweep.hint_kissat_sweep_randomize_phases] =
      chunksHints Arm64.Sweep.KissatSweepRandomizePhases.cert.chunks := by
  t_kernel_rfl

private theorem h_Sweep_4 :
    [Oracle.Arm64.Sweep.hint_kissat_sweep_solve] =
      chunksHints Arm64.Sweep.cert.part2.chunks := by
  t_kernel_rfl

private theorem h_Sweep_5 :
    [Oracle.Arm64.Sweep.hint_kissat_sweep_simulate] =
      chunksHints Arm64.Sweep.KissatSweepSimulate.cert.chunks := by
  t_kernel_rfl

private theorem h_Sweep_6 :
    [Oracle.Arm64.Sweep.hint_kissat_sweep_refine_partition_stack] =
      chunksHints Arm64.Sweep.KissatSweepRefinePartitionStack.cert.chunks := by
  t_kernel_rfl

private theorem h_Sweep_7 :
    [Oracle.Arm64.Sweep.hint_kissat_sweep_backbone_units] =
      chunksHints Arm64.Sweep.KissatSweepBackboneUnits.cert.chunks := by
  t_kernel_rfl

private theorem h_Sweep_8 :
    [Oracle.Arm64.Sweep.hint_kissat_sweep_substitute_arena] =
      chunksHints Arm64.Sweep.KissatSweepSubstituteArena.cert.chunks := by
  t_kernel_rfl

private theorem h_Sweep_9 :
    [Oracle.Arm64.Sweep.hint_kissat_sweep_substitute_literal] =
      chunksHints Arm64.Sweep.KissatSweepSubstituteLiteral.cert.chunks := by
  t_kernel_rfl

private theorem h_Sweep_10 :
    [Oracle.Arm64.Sweep.hint_kissat_sweep_equivalence_classes] =
      chunksHints Arm64.Sweep.KissatSweepEquivalenceClasses.cert.chunks := by
  t_kernel_rfl

private theorem h_Sweep_11 :
    [Oracle.Arm64.Sweep.hint_kissat_sweep_variable] =
      chunksHints Arm64.Sweep.KissatSweepVariable.cert.chunks := by
  t_kernel_rfl

private theorem h_Sweep_12 :
    [Oracle.Arm64.Sweep.hint_kissat_sweep_schedule_inner,
      Oracle.Arm64.Sweep.hint_kissat_sweep_schedule_outer,
      Oracle.Arm64.Sweep.hint_kissat_sweep_next_scheduled] =
      chunksHints Arm64.Sweep.cert.part3.chunks := by
  t_kernel_rfl

private theorem h_Sweep_13 :
    [Oracle.Arm64.Sweep.hint_kissat_sweep_collect_candidates] =
      chunksHints Arm64.Sweep.KissatSweepCollectCandidates.cert.chunks := by
  t_kernel_rfl

private theorem h_Sweep_14 :
    [Oracle.Arm64.Sweep.hint_kissat_sweep_variables] =
      chunksHints Arm64.Sweep.KissatSweepVariables.cert.chunks := by
  t_kernel_rfl

private theorem h_Sweep_15 :
    [Oracle.Arm64.Sweep.hint_kissat_sweep] =
      chunksHints Arm64.Sweep.cert.part4.chunks := by
  t_kernel_rfl

theorem h_sub_Sweep :
    Oracle.Arm64.Sweep.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Sweep.cert.part0, Arm64.Sweep.KissatSweepAddCone.cert, Arm64.Sweep.cert.part1,
        Arm64.Sweep.KissatSweepRandomizePhases.cert, Arm64.Sweep.cert.part2,
        Arm64.Sweep.KissatSweepSimulate.cert,
        Arm64.Sweep.KissatSweepRefinePartitionStack.cert,
        Arm64.Sweep.KissatSweepBackboneUnits.cert,
        Arm64.Sweep.KissatSweepSubstituteArena.cert,
        Arm64.Sweep.KissatSweepSubstituteLiteral.cert,
        Arm64.Sweep.KissatSweepEquivalenceClasses.cert,
        Arm64.Sweep.KissatSweepVariable.cert, Arm64.Sweep.cert.part3,
        Arm64.Sweep.KissatSweepCollectCandidates.cert,
        Arm64.Sweep.KissatSweepVariables.cert, Arm64.Sweep.cert.part4]) := by
  change
    [Oracle.Arm64.Sweep.hint_kissat_sweep_apply_core,
      Oracle.Arm64.Sweep.hint_kissat_sweep_add_imported_clause] ++
    ([Oracle.Arm64.Sweep.hint_kissat_sweep_add_cone] ++
    ([Oracle.Arm64.Sweep.hint_kissat_sweep_refine_signatures] ++
    ([Oracle.Arm64.Sweep.hint_kissat_sweep_randomize_phases] ++
    ([Oracle.Arm64.Sweep.hint_kissat_sweep_solve] ++
    ([Oracle.Arm64.Sweep.hint_kissat_sweep_simulate] ++
    ([Oracle.Arm64.Sweep.hint_kissat_sweep_refine_partition_stack] ++
    ([Oracle.Arm64.Sweep.hint_kissat_sweep_backbone_units] ++
    ([Oracle.Arm64.Sweep.hint_kissat_sweep_substitute_arena] ++
    ([Oracle.Arm64.Sweep.hint_kissat_sweep_substitute_literal] ++
    ([Oracle.Arm64.Sweep.hint_kissat_sweep_equivalence_classes] ++
    ([Oracle.Arm64.Sweep.hint_kissat_sweep_variable] ++
    ([Oracle.Arm64.Sweep.hint_kissat_sweep_schedule_inner,
      Oracle.Arm64.Sweep.hint_kissat_sweep_schedule_outer,
      Oracle.Arm64.Sweep.hint_kissat_sweep_next_scheduled] ++
    ([Oracle.Arm64.Sweep.hint_kissat_sweep_collect_candidates] ++
    ([Oracle.Arm64.Sweep.hint_kissat_sweep_variables] ++
    [Oracle.Arm64.Sweep.hint_kissat_sweep]
    )))))))))))))) = _
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Sweep_0
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Sweep_1
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Sweep_2
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Sweep_3
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Sweep_4
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Sweep_5
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Sweep_6
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Sweep_7
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Sweep_8
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Sweep_9
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Sweep_10
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Sweep_11
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Sweep_12
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Sweep_13
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Sweep_14
  exact hints_singleton_eq (T := armTarget) h_Sweep_15

end LeanQbe.T.Arm64.KissatFidelityObjS4
