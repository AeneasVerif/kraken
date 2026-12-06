/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Collect
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Collect
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Compact
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Compact
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Reduce
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Reduce
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Deduce
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Deduce
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Deduce.KissatDeduceFirstUipClause
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Minimize
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Minimize
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Learn
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Learn
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Analyze
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Analyze
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Decide
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Decide
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Restart
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Restart
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Extend
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Extend
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Arm64.Lucky
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Lucky
import LeanQbe.T.FlatLemmas

/-!
# Kissat Hint-Equality Shard `S1` for `Arm64.KissatFidelityObj`
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.KissatFidelityObjS1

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

theorem h_sub_Collect :
    Oracle.Arm64.Collect.hints =
      chunksHints Arm64.Collect.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Compact :
    Oracle.Arm64.Compact.hints =
      chunksHints Arm64.Compact.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Reduce :
    Oracle.Arm64.Reduce.hints =
      chunksHints Arm64.Reduce.cert.chunks := by
  t_kernel_rfl

private theorem h_Deduce_0 :
    [Oracle.Arm64.Deduce.hint_kissat_analyze_literal,
      Oracle.Arm64.Deduce.hint_kissat_analyze_reason,
      Oracle.Arm64.Deduce.hint_kissat_reset_analyzed,
      Oracle.Arm64.Deduce.hint_kissat_large_on_the_fly_strengthen,
      Oracle.Arm64.Deduce.hint_kissat_binary_on_the_fly_strengthen,
      Oracle.Arm64.Deduce.hint_kissat_on_the_fly_subsume] =
      chunksHints Arm64.Deduce.cert.part0.chunks := by
  t_kernel_rfl

private theorem h_Deduce_1 :
    [Oracle.Arm64.Deduce.hint_kissat_deduce_first_uip_clause] =
      chunksHints Arm64.Deduce.KissatDeduceFirstUipClause.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Deduce :
    Oracle.Arm64.Deduce.hints =
      chunksHints (SegChunks.allChunks
      [Arm64.Deduce.cert.part0, Arm64.Deduce.KissatDeduceFirstUipClause.cert]) := by
  change
    [Oracle.Arm64.Deduce.hint_kissat_analyze_literal,
      Oracle.Arm64.Deduce.hint_kissat_analyze_reason,
      Oracle.Arm64.Deduce.hint_kissat_reset_analyzed,
      Oracle.Arm64.Deduce.hint_kissat_large_on_the_fly_strengthen,
      Oracle.Arm64.Deduce.hint_kissat_binary_on_the_fly_strengthen,
      Oracle.Arm64.Deduce.hint_kissat_on_the_fly_subsume] ++
    [Oracle.Arm64.Deduce.hint_kissat_deduce_first_uip_clause] = _
  refine hints_cons_eq (T := armTarget) ?_ ?_
  · exact h_Deduce_0
  exact hints_singleton_eq (T := armTarget) h_Deduce_1

theorem h_sub_Minimize :
    Oracle.Arm64.Minimize.hints =
      chunksHints Arm64.Minimize.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Learn :
    Oracle.Arm64.Learn.hints =
      chunksHints Arm64.Learn.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Analyze :
    Oracle.Arm64.Analyze.hints =
      chunksHints Arm64.Analyze.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Decide :
    Oracle.Arm64.Decide.hints =
      chunksHints Arm64.Decide.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Restart :
    Oracle.Arm64.Restart.hints =
      chunksHints Arm64.Restart.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Extend :
    Oracle.Arm64.Extend.hints =
      chunksHints Arm64.Extend.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Lucky :
    Oracle.Arm64.Lucky.hints =
      chunksHints Arm64.Lucky.cert.chunks := by
  t_kernel_rfl

end LeanQbe.T.Arm64.KissatFidelityObjS1
