/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Forward
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Forward
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Forward.KissatForwardScanLiteral
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Forward.KissatForwardCheckClause
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Forward.KissatForwardCollectAndSort
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Forward.KissatForwardSubsumeDuringElimination
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Gates
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Gates
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Gates.KissatFindEquivalenceGateDir
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Gates.KissatEliminateVariableScore
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Gates.KissatElimHeapPush
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Gates.KissatFindAndGate
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Gates.KissatFindIteGateSide
import LeanQbe.T.FlatLemmas

/-!
# Kissat Hint-Equality Shard `S5` for `Amd64.KissatFidelityObj`
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.KissatFidelityObjS5

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.Kissat.Build
open LeanQbe.T.Examples.Kissat.Build.Amd64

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

private theorem h_Forward_0 :
    [Oracle.Amd64.Forward.hint_kissat_remove_duplicated_binaries,
      Oracle.Amd64.Forward.hint_kissat_forward_flush_large,
      Oracle.Amd64.Forward.hint_kissat_forward_reconnect_irredundant] =
      chunksHints Amd64.Forward.cert.part0.chunks := by
  t_kernel_rfl

private theorem h_Forward_1 :
    [Oracle.Amd64.Forward.hint_kissat_forward_scan_literal] =
      chunksHints Amd64.Forward.KissatForwardScanLiteral.cert.chunks := by
  t_kernel_rfl

private theorem h_Forward_2 :
    [Oracle.Amd64.Forward.hint_kissat_forward_check_clause] =
      chunksHints Amd64.Forward.KissatForwardCheckClause.cert.chunks := by
  t_kernel_rfl

private theorem h_Forward_3 :
    [Oracle.Amd64.Forward.hint_kissat_forward_connect_subsumer] =
      chunksHints Amd64.Forward.cert.part1.chunks := by
  t_kernel_rfl

private theorem h_Forward_4 :
    [Oracle.Amd64.Forward.hint_kissat_forward_collect_and_sort] =
      chunksHints Amd64.Forward.KissatForwardCollectAndSort.cert.chunks := by
  t_kernel_rfl

private theorem h_Forward_5 :
    [Oracle.Amd64.Forward.hint_kissat_forward_subsume_during_elimination] =
      chunksHints Amd64.Forward.KissatForwardSubsumeDuringElimination.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Forward :
    Oracle.Amd64.Forward.hints =
      chunksHints (SegChunks.allChunks
      [Amd64.Forward.cert.part0, Amd64.Forward.KissatForwardScanLiteral.cert,
        Amd64.Forward.KissatForwardCheckClause.cert, Amd64.Forward.cert.part1,
        Amd64.Forward.KissatForwardCollectAndSort.cert,
        Amd64.Forward.KissatForwardSubsumeDuringElimination.cert]) := by
  change
    [Oracle.Amd64.Forward.hint_kissat_remove_duplicated_binaries,
      Oracle.Amd64.Forward.hint_kissat_forward_flush_large,
      Oracle.Amd64.Forward.hint_kissat_forward_reconnect_irredundant] ++
    ([Oracle.Amd64.Forward.hint_kissat_forward_scan_literal] ++
    ([Oracle.Amd64.Forward.hint_kissat_forward_check_clause] ++
    ([Oracle.Amd64.Forward.hint_kissat_forward_connect_subsumer] ++
    ([Oracle.Amd64.Forward.hint_kissat_forward_collect_and_sort] ++
    [Oracle.Amd64.Forward.hint_kissat_forward_subsume_during_elimination]
    )))) = _
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Forward_0
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Forward_1
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Forward_2
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Forward_3
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Forward_4
  exact hints_singleton_eq (T := x64Target) h_Forward_5

private theorem h_Gates_0 :
    [Oracle.Amd64.Gates.hint_kissat_find_equivalence_gate_dir] =
      chunksHints Amd64.Gates.KissatFindEquivalenceGateDir.cert.chunks := by
  t_kernel_rfl

private theorem h_Gates_1 :
    [Oracle.Amd64.Gates.hint_kissat_eliminate_variable_score] =
      chunksHints Amd64.Gates.KissatEliminateVariableScore.cert.chunks := by
  t_kernel_rfl

private theorem h_Gates_2 :
    [Oracle.Amd64.Gates.hint_kissat_elim_heap_up, Oracle.Amd64.Gates.hint_kissat_elim_heap_down] =
      chunksHints Amd64.Gates.cert.part0.chunks := by
  t_kernel_rfl

private theorem h_Gates_3 :
    [Oracle.Amd64.Gates.hint_kissat_elim_heap_push] =
      chunksHints Amd64.Gates.KissatElimHeapPush.cert.chunks := by
  t_kernel_rfl

private theorem h_Gates_4 :
    [Oracle.Amd64.Gates.hint_kissat_bve_elim_clause] =
      chunksHints Amd64.Gates.cert.part1.chunks := by
  t_kernel_rfl

private theorem h_Gates_5 :
    [Oracle.Amd64.Gates.hint_kissat_find_and_gate] =
      chunksHints Amd64.Gates.KissatFindAndGate.cert.chunks := by
  t_kernel_rfl

private theorem h_Gates_6 :
    [Oracle.Amd64.Gates.hint_kissat_bve_get_ternary_clause,
      Oracle.Amd64.Gates.hint_kissat_match_ternary_clause] =
      chunksHints Amd64.Gates.cert.part2.chunks := by
  t_kernel_rfl

private theorem h_Gates_7 :
    [Oracle.Amd64.Gates.hint_kissat_find_ite_gate_side] =
      chunksHints Amd64.Gates.KissatFindIteGateSide.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Gates :
    Oracle.Amd64.Gates.hints =
      chunksHints (SegChunks.allChunks
      [Amd64.Gates.KissatFindEquivalenceGateDir.cert,
        Amd64.Gates.KissatEliminateVariableScore.cert, Amd64.Gates.cert.part0,
        Amd64.Gates.KissatElimHeapPush.cert, Amd64.Gates.cert.part1,
        Amd64.Gates.KissatFindAndGate.cert, Amd64.Gates.cert.part2,
        Amd64.Gates.KissatFindIteGateSide.cert]) := by
  change
    [Oracle.Amd64.Gates.hint_kissat_find_equivalence_gate_dir] ++
    ([Oracle.Amd64.Gates.hint_kissat_eliminate_variable_score] ++
    ([Oracle.Amd64.Gates.hint_kissat_elim_heap_up,
      Oracle.Amd64.Gates.hint_kissat_elim_heap_down] ++
    ([Oracle.Amd64.Gates.hint_kissat_elim_heap_push] ++
    ([Oracle.Amd64.Gates.hint_kissat_bve_elim_clause] ++
    ([Oracle.Amd64.Gates.hint_kissat_find_and_gate] ++
    ([Oracle.Amd64.Gates.hint_kissat_bve_get_ternary_clause,
      Oracle.Amd64.Gates.hint_kissat_match_ternary_clause] ++
    [Oracle.Amd64.Gates.hint_kissat_find_ite_gate_side]
    )))))) = _
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Gates_0
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Gates_1
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Gates_2
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Gates_3
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Gates_4
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Gates_5
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Gates_6
  exact hints_singleton_eq (T := x64Target) h_Gates_7

end LeanQbe.T.Amd64.KissatFidelityObjS5
