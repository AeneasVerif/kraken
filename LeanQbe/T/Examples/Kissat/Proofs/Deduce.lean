/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Arena
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_dec_clause_count
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_mark_added_literal
public import LeanQbe.T.Examples.Kissat.Spec.Tiers
public import LeanQbe.T.Examples.Kissat.Spec.Deduce
public import LeanQbe.T.Examples.Kissat.Src.Deduce
public import LeanQbe.T.Examples.Kissat.Proofs.Deduce.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Deduce.kissat_analyze_literal
public import LeanQbe.T.Examples.Kissat.Proofs.Deduce.kissat_analyze_reason
public import LeanQbe.T.Examples.Kissat.Proofs.Deduce.kissat_reset_analyzed
public import LeanQbe.T.Examples.Kissat.Proofs.Deduce.kissat_large_on_the_fly_strengthen
public import LeanQbe.T.Examples.Kissat.Proofs.Deduce.kissat_binary_on_the_fly_strengthen
public import LeanQbe.T.Examples.Kissat.Proofs.Deduce.kissat_on_the_fly_subsume
public import LeanQbe.T.Examples.Kissat.Proofs.Deduce.kissat_deduce_first_uip_clause
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Certificate Hub for `Deduce` (`Proofs.Deduce`)

Assembles `SegCert deps Src.Deduce.fns Spec.Deduce.specs` from all `7` per-function FrameCalc
WP proofs under `LeanQbe.T.Examples.Kissat.Proofs.Deduce.*` (`0` `Proof.*` imports, `0` `FullMem`,
`0` `public section`, `set_option framecalc.check true` on every FrameCalc leaf).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Deduce

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Src.Deduce

/-- Small-footprint upstream specification table covering all `extern` callees of `Src.Deduce`. -/
@[expose] public def deps : List SpecEntry :=
  Spec.Arena.specs ++ Spec.Tiers.specs ++ watchDeps ++
  [ ⟨"kissat_dec_clause_count", [i64, i32], [], decClauseCountSpec, true⟩
  , ⟨"kissat_mark_added_literal", [i64, i32], [], markAddedLiteralSpec, true⟩ ]

public theorem specs_sigs :
    Spec.Deduce.specs.map SpecEntry.sig = Src.Deduce.fns.map Fn.sig := rfl

public theorem cert : SegCert deps Src.Deduce.fns Spec.Deduce.specs := by
  intro Γ hDeps hOwn
  have hAr : Γ.Sat Spec.Arena.specs := fun e he => hDeps e (by
    simp only [deps, List.mem_append]; exact Or.inl (Or.inl (Or.inl he)))
  have hTr : Γ.Sat Spec.Tiers.specs := fun e he => hDeps e (by
    simp only [deps, List.mem_append]; exact Or.inl (Or.inl (Or.inr he)))
  have hWt : Γ.Sat watchDeps := fun e he => hDeps e (by
    simp only [deps, List.mem_append]; exact Or.inl (Or.inr he))
  have hDec : Γ.Has "kissat_dec_clause_count" decClauseCountSpec :=
    hDeps.has (e := ⟨"kissat_dec_clause_count", [i64, i32], [], decClauseCountSpec, true⟩)
      (by simp [deps]) (by xfree)
  have hMark : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec :=
    hDeps.has (e := ⟨"kissat_mark_added_literal", [i64, i32], [], markAddedLiteralSpec, true⟩)
      (by simp [deps]) (by xfree)
  have hNext := Spec.Arena.has_kissat_arena_next hAr
  have hRec := Spec.Tiers.has_kissat_record_glue_used hTr
  have hDefrag := has_kissat_defrag_vectors hWt
  have hPush := has_kissat_push_watch hWt
  have hUnw := has_kissat_unwatch_large hWt
  have hLit := Spec.Deduce.has_kissat_analyze_literal hOwn
  have hRsn := Spec.Deduce.has_kissat_analyze_reason hOwn
  have hClr := Spec.Deduce.has_kissat_reset_analyzed hOwn
  have hLarge := Spec.Deduce.has_kissat_large_on_the_fly_strengthen hOwn
  have hBin := Spec.Deduce.has_kissat_binary_on_the_fly_strengthen hOwn
  have hSub := Spec.Deduce.has_kissat_on_the_fly_subsume hOwn
  unfold Src.Deduce.fns Spec.Deduce.specs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_analyze_literal_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_analyze_reason_wp Γ hLit hRec⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_reset_analyzed_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_large_on_the_fly_strengthen_wp Γ hDefrag hUnw hPush hMark⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_binary_on_the_fly_strengthen_wp Γ hNext hDefrag hUnw hPush hMark hDec⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_on_the_fly_subsume_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_deduce_first_uip_clause_wp Γ hLit hRsn hClr hLarge hBin hSub⟩

end LeanQbe.T.Examples.Kissat.Proofs.Deduce
