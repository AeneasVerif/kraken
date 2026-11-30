/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Analyze.Base
public import LeanQbe.T.Examples.Kissat.Spec.Analyze.kissat_analyze_failed_literal
public import LeanQbe.T.Examples.Kissat.Spec.Analyze.kissat_restore_bump_analyzed_mode
public import LeanQbe.T.Examples.Kissat.Spec.Analyze.kissat_analyze_reason_side_literals
public import LeanQbe.T.Examples.Kissat.Spec.Analyze.kissat_analyze_core
public import LeanQbe.T.Examples.Kissat.Spec.Analyze.kissat_analyze
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `Analyze` (`Spec.Analyze`)

Re-exports all `5` per-function `Analyze` contracts and defines `specs`, `specs_nodup`,
`specs_noExit`, `specs_xfree`, `mem_*`, and `has_*` (`0` `Src.*` imports, `0` `Proof.*` imports,
`0` `: Spec` contracts in hub).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Analyze

open LeanQbe.T

/-- Canonical `5`-row `SpecEntry` table matching `Src.Analyze.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_analyze_failed_literal", [i64], [i64], anaFailedLitSpec, true⟩
  , ⟨"kissat_restore_bump_analyzed_mode", [i64, .bool], [], restoreBumpAnaModeSpec, true⟩
  , ⟨"kissat_analyze_reason_side_literals", [i64], [], analyzeReasonsSpec, true⟩
  , ⟨"kissat_analyze_core", [i64], [i64], analyzeCoreSpec, true⟩
  , ⟨"kissat_analyze", [i64], [i64], analyzeSpec, true⟩ ]

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

theorem specs_noExit : specs.all SpecEntry.noExit = true := rfl

theorem specs_xfree : ∀ e ∈ specs, Spec.XFree e.spec := by
  intro e he
  simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact anaFailedLitSpec_xfree
  · exact restoreBumpAnaModeSpec_xfree
  · exact analyzeReasonsSpec_xfree
  · exact analyzeCoreSpec_xfree
  · exact analyzeSpec_xfree

theorem mem_kissat_analyze_failed_literal :
    ⟨"kissat_analyze_failed_literal", [i64], [i64], anaFailedLitSpec, true⟩ ∈ specs :=
  List.mem_cons_self

theorem mem_kissat_restore_bump_analyzed_mode :
    ⟨"kissat_restore_bump_analyzed_mode", [i64, .bool], [], restoreBumpAnaModeSpec, true⟩ ∈
      specs :=
  .tail _ List.mem_cons_self

theorem mem_kissat_analyze_reason_side_literals :
    ⟨"kissat_analyze_reason_side_literals", [i64], [], analyzeReasonsSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ List.mem_cons_self)

theorem mem_kissat_analyze_core :
    ⟨"kissat_analyze_core", [i64], [i64], analyzeCoreSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ List.mem_cons_self))

theorem mem_kissat_analyze :
    ⟨"kissat_analyze", [i64], [i64], analyzeSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))

theorem has_kissat_analyze_failed_literal {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_analyze_failed_literal" anaFailedLitSpec :=
  Env.Sat.has h mem_kissat_analyze_failed_literal anaFailedLitSpec_xfree

theorem has_kissat_restore_bump_analyzed_mode {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_restore_bump_analyzed_mode" restoreBumpAnaModeSpec :=
  Env.Sat.has h mem_kissat_restore_bump_analyzed_mode restoreBumpAnaModeSpec_xfree

theorem has_kissat_analyze_reason_side_literals {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_analyze_reason_side_literals" analyzeReasonsSpec :=
  Env.Sat.has h mem_kissat_analyze_reason_side_literals analyzeReasonsSpec_xfree

theorem has_kissat_analyze_core {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_analyze_core" analyzeCoreSpec :=
  Env.Sat.has h mem_kissat_analyze_core analyzeCoreSpec_xfree

theorem has_kissat_analyze {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_analyze" analyzeSpec :=
  Env.Sat.has h mem_kissat_analyze analyzeSpec_xfree

end LeanQbe.T.Examples.Kissat.Spec.Analyze
