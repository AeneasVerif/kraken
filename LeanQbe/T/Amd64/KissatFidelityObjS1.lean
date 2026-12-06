/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Collect
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Collect
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Compact
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Compact
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Reduce
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Reduce
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Deduce
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Deduce
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Deduce.KissatDeduceFirstUipClause
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Minimize
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Minimize
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Learn
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Learn
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Analyze
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Analyze
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Decide
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Decide
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Restart
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Restart
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Extend
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Extend
public import LeanQbe.T.Examples.Kissat.Build.Oracle.Amd64.Lucky
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Lucky
import LeanQbe.T.FlatLemmas

/-!
# Kissat Hint-Equality Shard `S1` for `Amd64.KissatFidelityObj`
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.KissatFidelityObjS1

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

theorem h_sub_Collect :
    Oracle.Amd64.Collect.hints =
      chunksHints Amd64.Collect.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Compact :
    Oracle.Amd64.Compact.hints =
      chunksHints Amd64.Compact.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Reduce :
    Oracle.Amd64.Reduce.hints =
      chunksHints Amd64.Reduce.cert.chunks := by
  t_kernel_rfl

private theorem h_Deduce_0 :
    [Oracle.Amd64.Deduce.hint_kissat_analyze_literal,
      Oracle.Amd64.Deduce.hint_kissat_analyze_reason,
      Oracle.Amd64.Deduce.hint_kissat_reset_analyzed,
      Oracle.Amd64.Deduce.hint_kissat_large_on_the_fly_strengthen,
      Oracle.Amd64.Deduce.hint_kissat_binary_on_the_fly_strengthen,
      Oracle.Amd64.Deduce.hint_kissat_on_the_fly_subsume] =
      chunksHints Amd64.Deduce.cert.part0.chunks := by
  t_kernel_rfl

private theorem h_Deduce_1 :
    [Oracle.Amd64.Deduce.hint_kissat_deduce_first_uip_clause] =
      chunksHints Amd64.Deduce.KissatDeduceFirstUipClause.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Deduce :
    Oracle.Amd64.Deduce.hints =
      chunksHints (SegChunks.allChunks
      [Amd64.Deduce.cert.part0, Amd64.Deduce.KissatDeduceFirstUipClause.cert]) := by
  change
    [Oracle.Amd64.Deduce.hint_kissat_analyze_literal,
      Oracle.Amd64.Deduce.hint_kissat_analyze_reason,
      Oracle.Amd64.Deduce.hint_kissat_reset_analyzed,
      Oracle.Amd64.Deduce.hint_kissat_large_on_the_fly_strengthen,
      Oracle.Amd64.Deduce.hint_kissat_binary_on_the_fly_strengthen,
      Oracle.Amd64.Deduce.hint_kissat_on_the_fly_subsume] ++
    [Oracle.Amd64.Deduce.hint_kissat_deduce_first_uip_clause] = _
  refine hints_cons_eq (T := x64Target) ?_ ?_
  · exact h_Deduce_0
  exact hints_singleton_eq (T := x64Target) h_Deduce_1

theorem h_sub_Minimize :
    Oracle.Amd64.Minimize.hints =
      chunksHints Amd64.Minimize.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Learn :
    Oracle.Amd64.Learn.hints =
      chunksHints Amd64.Learn.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Analyze :
    Oracle.Amd64.Analyze.hints =
      chunksHints Amd64.Analyze.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Decide :
    Oracle.Amd64.Decide.hints =
      chunksHints Amd64.Decide.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Restart :
    Oracle.Amd64.Restart.hints =
      chunksHints Amd64.Restart.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Extend :
    Oracle.Amd64.Extend.hints =
      chunksHints Amd64.Extend.cert.chunks := by
  t_kernel_rfl

theorem h_sub_Lucky :
    Oracle.Amd64.Lucky.hints =
      chunksHints Amd64.Lucky.cert.chunks := by
  t_kernel_rfl

end LeanQbe.T.Amd64.KissatFidelityObjS1
