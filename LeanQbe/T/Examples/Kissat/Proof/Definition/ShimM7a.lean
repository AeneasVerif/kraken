/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Definition
public import LeanQbe.T.Examples.Kissat.Proof.Definition.Spec
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proof.Definition.WpM7Basic
import LeanQbe.T.Examples.Kissat.Proof.Definition.WpM7Prop
import LeanQbe.T.Examples.Kissat.Proof.Definition.WpM7Analyze
import LeanQbe.T.Examples.Kissat.Proof.Definition.WpM7Solve
import LeanQbe.T.Examples.Kissat.Proof.Definition.WpM7Core

/-!
# Definition DM7a Legacy Compatibility Shim (`Proof.Definition.ShimM7a`)

Stubs delegating rows `0–8` (the `9` M7 fallback K6 kitten-clone functions) to legacy `WpM7*`
until `fc-k-def-m7a` swaps each body to canonical `Proofs/Definition/*` + `ShimCommon`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Definition.ShimM7a

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src.Definition
open LeanQbe.T.Examples.Kissat.Proof.Definition
open LeanQbe.T.Examples.Kissat.Proof.Definition.Spec

public theorem kissat_def_kitten_watch_fallback_impl (Γ : Env) :
    ∀ a m Q X, fullK6WatchM7Spec a m Q X →
      Func.wp Γ kissat_def_kitten_watch_fallback_body a m Q X :=
  kissat_def_kitten_watch_fallback_wp Γ

public theorem kissat_def_kitten_assign_fallback_impl (Γ : Env) :
    ∀ a m Q X, fullK6AssignM7Spec a m Q X →
      Func.wp Γ kissat_def_kitten_assign_fallback_body a m Q X :=
  kissat_def_kitten_assign_fallback_wp Γ

public theorem kissat_def_kitten_mtf_fallback_impl (Γ : Env) :
    ∀ a m Q X, fullK6MtfM7Spec a m Q X →
      Func.wp Γ kissat_def_kitten_mtf_fallback_body a m Q X :=
  kissat_def_kitten_mtf_fallback_wp Γ

public theorem kissat_def_kitten_backtrack_fallback_impl (Γ : Env) :
    ∀ a m Q X, fullK6BacktrackM7Spec a m Q X →
      Func.wp Γ kissat_def_kitten_backtrack_fallback_body a m Q X :=
  kissat_def_kitten_backtrack_fallback_wp Γ

public theorem kissat_def_kitten_propagate_fallback_impl (Γ : Env) (hΓ : Γ.Sat Spec.specs) :
    ∀ a m Q X, fullK6PropM7Spec a m Q X →
      Func.wp Γ kissat_def_kitten_propagate_fallback_body a m Q X :=
  kissat_def_kitten_propagate_fallback_wp Γ hΓ

public theorem kissat_def_kitten_analyze_clause_fallback_impl (Γ : Env) :
    ∀ a m Q X, fullK6AnaClM7Spec a m Q X →
      Func.wp Γ kissat_def_kitten_analyze_clause_fallback_body a m Q X :=
  kissat_def_kitten_analyze_clause_fallback_wp Γ

public theorem kissat_def_kitten_analyze_fallback_impl (Γ : Env) (hΓ : Γ.Sat Spec.specs) :
    ∀ a m Q X, fullK6AnalyzeM7Spec a m Q X →
      Func.wp Γ kissat_def_kitten_analyze_fallback_body a m Q X :=
  kissat_def_kitten_analyze_fallback_wp Γ hΓ

public theorem kissat_def_kitten_solve_fallback_impl (Γ : Env) (hΓ : Γ.Sat Spec.specs) :
    ∀ a m Q X, fullK6SolveM7Spec a m Q X →
      Func.wp Γ kissat_def_kitten_solve_fallback_body a m Q X :=
  kissat_def_kitten_solve_fallback_wp Γ hΓ

public theorem kissat_def_kitten_core_fallback_impl (Γ : Env) :
    ∀ a m Q X, fullK6CoreM7Spec a m Q X →
      Func.wp Γ kissat_def_kitten_core_fallback_body a m Q X :=
  kissat_def_kitten_core_fallback_wp Γ

end LeanQbe.T.Examples.Kissat.Proof.Definition.ShimM7a
