/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Definition
public import LeanQbe.T.Examples.Kissat.Proof.Definition.Spec
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proof.Definition.ShimCommon
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_def_kitten_watch_fallback
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_def_kitten_assign_fallback
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_def_kitten_mtf_fallback
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_def_kitten_backtrack_fallback
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_def_kitten_propagate_fallback
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_def_kitten_analyze_clause_fallback
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_def_kitten_analyze_fallback
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_def_kitten_solve_fallback
import LeanQbe.T.Examples.Kissat.Proofs.Definition.kissat_def_kitten_core_fallback

/-!
# Definition DM7a Legacy Compatibility Shim (`Proof.Definition.ShimM7a`)

Certifies rows `0–8` (the `9` M7 fallback K6 kitten-clone functions) against the legacy
`Proof.Definition.Spec` contracts via the canonical FrameCalc proofs in
`Proofs.Definition.kissat_def_kitten_*_fallback` and `ShimCommon`.
Zero witness construction; zero `WpM7*` imports.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Definition.ShimM7a

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src.Definition
open LeanQbe.T.Examples.Kissat.Proof.Definition
open LeanQbe.T.Examples.Kissat.Proof.Definition.Spec
open LeanQbe.T.Examples.Kissat.Proof.Definition.ShimCommon
open LeanQbe.T.Examples.Kissat.Proofs.Definition

public theorem kissat_def_kitten_watch_fallback_impl (Γ : Env) :
    ∀ a m Q X, fullK6WatchM7Spec a m Q X →
      Func.wp Γ kissat_def_kitten_watch_fallback_body a m Q X :=
  fun a m Q X h =>
    kissat_def_kitten_watch_fallback_wp Γ a m Q X (watch_fallback_legacy_le a m Q X h)

public theorem kissat_def_kitten_assign_fallback_impl (Γ : Env) :
    ∀ a m Q X, fullK6AssignM7Spec a m Q X →
      Func.wp Γ kissat_def_kitten_assign_fallback_body a m Q X :=
  fun a m Q X h =>
    kissat_def_kitten_assign_fallback_wp Γ a m Q X (assign_fallback_legacy_le a m Q X h)

public theorem kissat_def_kitten_mtf_fallback_impl (Γ : Env) :
    ∀ a m Q X, fullK6MtfM7Spec a m Q X →
      Func.wp Γ kissat_def_kitten_mtf_fallback_body a m Q X :=
  fun a m Q X h =>
    kissat_def_kitten_mtf_fallback_wp Γ a m Q X (mtf_fallback_legacy_le a m Q X h)

public theorem kissat_def_kitten_backtrack_fallback_impl (Γ : Env) :
    ∀ a m Q X, fullK6BacktrackM7Spec a m Q X →
      Func.wp Γ kissat_def_kitten_backtrack_fallback_body a m Q X :=
  fun a m Q X h =>
    kissat_def_kitten_backtrack_fallback_wp Γ a m Q X (backtrack_fallback_legacy_le a m Q X h)

public theorem kissat_def_kitten_propagate_fallback_impl (Γ : Env) (hΓ : Γ.Sat Spec.specs) :
    ∀ a m Q X, fullK6PropM7Spec a m Q X →
      Func.wp Γ kissat_def_kitten_propagate_fallback_body a m Q X :=
  fun a m Q X h =>
    kissat_def_kitten_propagate_fallback_wp Γ
      (has_kissat_def_kitten_assign_fallback hΓ)
      a m Q X (propagate_fallback_legacy_le a m Q X h)

public theorem kissat_def_kitten_analyze_clause_fallback_impl (Γ : Env) :
    ∀ a m Q X, fullK6AnaClM7Spec a m Q X →
      Func.wp Γ kissat_def_kitten_analyze_clause_fallback_body a m Q X :=
  fun a m Q X h =>
    kissat_def_kitten_analyze_clause_fallback_wp Γ a m Q X
      (analyze_clause_fallback_legacy_le a m Q X h)

public theorem kissat_def_kitten_analyze_fallback_impl (Γ : Env) (hΓ : Γ.Sat Spec.specs) :
    ∀ a m Q X, fullK6AnalyzeM7Spec a m Q X →
      Func.wp Γ kissat_def_kitten_analyze_fallback_body a m Q X :=
  fun a m Q X h =>
    kissat_def_kitten_analyze_fallback_wp Γ
      (has_kissat_def_kitten_analyze_clause_fallback hΓ)
      (has_kissat_def_kitten_backtrack_fallback hΓ)
      (has_kissat_def_kitten_mtf_fallback hΓ)
      (has_kissat_def_kitten_watch_fallback hΓ)
      (has_kissat_def_kitten_assign_fallback hΓ)
      a m Q X (analyze_fallback_legacy_le a m Q X h)

public theorem kissat_def_kitten_solve_fallback_impl (Γ : Env) (hΓ : Γ.Sat Spec.specs) :
    ∀ a m Q X, fullK6SolveM7Spec a m Q X →
      Func.wp Γ kissat_def_kitten_solve_fallback_body a m Q X :=
  fun a m Q X h =>
    kissat_def_kitten_solve_fallback_wp Γ
      (has_kissat_def_kitten_backtrack_fallback hΓ)
      (has_kissat_def_kitten_assign_fallback hΓ)
      (has_kissat_def_kitten_propagate_fallback hΓ)
      (has_kissat_def_kitten_analyze_fallback hΓ)
      a m Q X (solve_fallback_legacy_le a m Q X h)

public theorem kissat_def_kitten_core_fallback_impl (Γ : Env) :
    ∀ a m Q X, fullK6CoreM7Spec a m Q X →
      Func.wp Γ kissat_def_kitten_core_fallback_body a m Q X :=
  fun a m Q X h =>
    kissat_def_kitten_core_fallback_wp Γ a m Q X (core_fallback_legacy_le a m Q X h)

end LeanQbe.T.Examples.Kissat.Proof.Definition.ShimM7a
