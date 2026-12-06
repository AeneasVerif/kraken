/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Forward
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Forward
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Forward.KissatForwardDenseRoundtrip
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Forward.KissatForwardCheckClause
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Forward.KissatForwardCollectAndSort
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Gates
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Gates
import LeanQbe.T.FlatLemmas

/-!
# Kissat Hint-Equality Shard `S5` for `Arm64.KissatFidelityObj`
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.KissatFidelityObjS5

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

private theorem h_Forward_0 :
    [Oracle.Arm64.Forward.hint_kissat_remove_duplicated_binaries,
      Oracle.Arm64.Forward.hint_kissat_forward_flush_large] =
      chunksHints Arm64.Forward.cert.part0.chunks := by
  t_kernel_rfl

private theorem h_Forward_1 :
    [Oracle.Arm64.Forward.hint_kissat_forward_dense_roundtrip] =
      chunksHints Arm64.Forward.KissatForwardDenseRoundtrip.cert.chunks := by
  t_kernel_rfl

private theorem h_Forward_2 :
    [Oracle.Arm64.Forward.hint_kissat_forward_reconnect_irredundant,
      Oracle.Arm64.Forward.hint_kissat_forward_scan_literal] =
      chunksHints Arm64.Forward.cert.part1.chunks := by
  t_kernel_rfl

private theorem h_Forward_3 :
    [Oracle.Arm64.Forward.hint_kissat_forward_check_clause] =
      chunksHints Arm64.Forward.KissatForwardCheckClause.cert.chunks := by
  t_kernel_rfl

private theorem h_Forward_4 :
    [Oracle.Arm64.Forward.hint_kissat_forward_connect_subsumer] =
      chunksHints Arm64.Forward.cert.part2.chunks := by
  t_kernel_rfl

private theorem h_Forward_5 :
    [Oracle.Arm64.Forward.hint_kissat_forward_collect_and_sort] =
      chunksHints Arm64.Forward.KissatForwardCollectAndSort.cert.chunks := by
  t_kernel_rfl

private theorem h_Forward_6 :
    [Oracle.Arm64.Forward.hint_kissat_forward_subsume_during_elimination] =
      chunksHints Arm64.Forward.cert.part3.chunks := by
  t_kernel_rfl

theorem h_sub_Forward :
    Oracle.Arm64.Forward.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Forward.cert.part0, Arm64.Forward.KissatForwardDenseRoundtrip.cert,
        Arm64.Forward.cert.part1, Arm64.Forward.KissatForwardCheckClause.cert,
        Arm64.Forward.cert.part2, Arm64.Forward.KissatForwardCollectAndSort.cert,
        Arm64.Forward.cert.part3]) := by
  change
    [Oracle.Arm64.Forward.hint_kissat_remove_duplicated_binaries,
      Oracle.Arm64.Forward.hint_kissat_forward_flush_large] ++
    ([Oracle.Arm64.Forward.hint_kissat_forward_dense_roundtrip] ++
    ([Oracle.Arm64.Forward.hint_kissat_forward_reconnect_irredundant,
      Oracle.Arm64.Forward.hint_kissat_forward_scan_literal] ++
    ([Oracle.Arm64.Forward.hint_kissat_forward_check_clause] ++
    ([Oracle.Arm64.Forward.hint_kissat_forward_connect_subsumer] ++
    ([Oracle.Arm64.Forward.hint_kissat_forward_collect_and_sort] ++
    [Oracle.Arm64.Forward.hint_kissat_forward_subsume_during_elimination]
    ))))) = _
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Forward_0
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Forward_1
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Forward_2
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Forward_3
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Forward_4
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Forward_5
  exact hints_singleton_eq (T := armTarget) h_Forward_6

theorem h_sub_Gates :
    Oracle.Arm64.Gates.hints =
      chunksHints Arm64.Gates.cert.chunks := by
  t_kernel_rfl

end LeanQbe.T.Arm64.KissatFidelityObjS5
