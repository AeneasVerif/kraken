/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Deduce.Base
public import LeanQbe.T.Examples.Kissat.Spec.Deduce.kissat_analyze_literal
public import LeanQbe.T.Examples.Kissat.Spec.Deduce.kissat_analyze_reason
public import LeanQbe.T.Examples.Kissat.Spec.Deduce.kissat_reset_analyzed
public import LeanQbe.T.Examples.Kissat.Spec.Deduce.kissat_large_on_the_fly_strengthen
public import LeanQbe.T.Examples.Kissat.Spec.Deduce.kissat_binary_on_the_fly_strengthen
public import LeanQbe.T.Examples.Kissat.Spec.Deduce.kissat_on_the_fly_subsume
public import LeanQbe.T.Examples.Kissat.Spec.Deduce.kissat_deduce_first_uip_clause
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `Deduce` (`Spec.Deduce`)

Re-exports all `7` per-function `Deduce` contracts and defines `specs : List SpecEntry` in exact
1-to-1 row order matching `Src.Deduce.fns` (`0` `Src.*` imports, `0` `Proof.*` imports).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Deduce

open LeanQbe.T

/-- Canonical `7`-row `SpecEntry` table matching `Src.Deduce.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_analyze_literal", [i64, i32, i32], [.bool], analyzeLiteralSpec, true⟩
  , ⟨"kissat_analyze_reason", [i64, i32, i32], [.bool], analyzeReasonSpec, true⟩
  , ⟨"kissat_reset_analyzed", [i64], [], resetAnalyzedSpec, true⟩
  , ⟨"kissat_large_on_the_fly_strengthen", [i64, i32, i32], [.bool], largeOtfsSpec, true⟩
  , ⟨"kissat_binary_on_the_fly_strengthen", [i64, i32, i32], [.bool], binaryOtfsSpec, true⟩
  , ⟨"kissat_on_the_fly_subsume", [i64, i32, i64, i64, .bool], [], otfsSubsumeSpec, true⟩
  , ⟨"kissat_deduce_first_uip_clause", [i64], [i64], deduceFirstUipSpec, true⟩ ]

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

theorem specs_noExit : specs.all SpecEntry.noExit = true := rfl

theorem specs_xfree : ∀ e ∈ specs, e.spec.XFree := by
  intro e he
  simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact analyzeLiteralSpec_xfree
  · exact analyzeReasonSpec_xfree
  · exact resetAnalyzedSpec_xfree
  · exact largeOtfsSpec_xfree
  · exact binaryOtfsSpec_xfree
  · exact otfsSubsumeSpec_xfree
  · exact deduceFirstUipSpec_xfree

theorem has_kissat_analyze_literal {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_analyze_literal" analyzeLiteralSpec :=
  Env.Sat.has h List.mem_cons_self analyzeLiteralSpec_xfree

theorem has_kissat_analyze_reason {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_analyze_reason" analyzeReasonSpec :=
  Env.Sat.has h (.tail _ List.mem_cons_self) analyzeReasonSpec_xfree

theorem has_kissat_reset_analyzed {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_reset_analyzed" resetAnalyzedSpec :=
  Env.Sat.has h (.tail _ (.tail _ List.mem_cons_self)) resetAnalyzedSpec_xfree

theorem has_kissat_large_on_the_fly_strengthen {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_large_on_the_fly_strengthen" largeOtfsSpec :=
  Env.Sat.has h (.tail _ (.tail _ (.tail _ List.mem_cons_self))) largeOtfsSpec_xfree

theorem has_kissat_binary_on_the_fly_strengthen {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_binary_on_the_fly_strengthen" binaryOtfsSpec :=
  Env.Sat.has h (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    binaryOtfsSpec_xfree

theorem has_kissat_on_the_fly_subsume {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_on_the_fly_subsume" otfsSubsumeSpec :=
  Env.Sat.has h (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
    otfsSubsumeSpec_xfree

theorem has_kissat_deduce_first_uip_clause {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_deduce_first_uip_clause" deduceFirstUipSpec :=
  Env.Sat.has h
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))
    deduceFirstUipSpec_xfree

end LeanQbe.T.Examples.Kissat.Spec.Deduce
