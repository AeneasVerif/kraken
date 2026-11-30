/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Definition
public import LeanQbe.T.Examples.Kissat.Proof.Definition.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Gates.Spec
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proof.Definition.WpFidExtract
import LeanQbe.T.Examples.Kissat.Proof.Definition.WpFidGates

/-!
# Definition DFc Legacy Compatibility Shim (`Proof.Definition.ShimFc`)

Stubs delegating rows `23–25` (`kissat_def_kitten_extract_and_solve`, `kissat_find_definition`,
`kissat_find_gates`) to legacy `WpFidExtract` / `WpFidGates` until `fc-k-def-fc` swaps each body
to canonical FrameCalc.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Definition.ShimFc

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src.Definition
open LeanQbe.T.Examples.Kissat.Proof.Gates
open LeanQbe.T.Examples.Kissat.Proof.Definition
open LeanQbe.T.Examples.Kissat.Proof.Definition.Spec

public theorem kissat_def_kitten_extract_and_solve_impl (Γ : Env)
    (hMv : Γ.Has "kissat_def_kitten_max_vars" fidBveK6MvSpec)
    (hWatch : Γ.Has "kissat_def_kitten_watch" fidK6WatchSpec)
    (hSolve : Γ.Has "kissat_def_kitten_solve" fidK6SolveSpec)
    (hCore : Γ.Has "kissat_def_kitten_core" fidK6CoreSpec) :
    ∀ a m Q X, fidK6ExtractSolveSpec a m Q X →
      Func.wp Γ kissat_def_kitten_extract_and_solve_body a m Q X :=
  kissat_def_kitten_extract_and_solve_wp Γ hMv hWatch hSolve hCore

public theorem kissat_find_definition_impl (Γ : Env)
    (hMv : Γ.Has "kissat_def_kitten_max_vars" fidBveK6MvSpec)
    (hExtract : Γ.Has "kissat_def_kitten_extract_and_solve" fidK6ExtractSolveSpec)
    (hCertify : Γ.Has "kissat_def_certify_unit" fidBveCertifyUnitSpec) :
    ∀ a m Q X, m8BveGatesSpec a m Q X →
      Func.wp Γ kissat_find_definition_body a m Q X :=
  kissat_find_definition_wp Γ hMv hExtract hCertify

public theorem kissat_find_gates_impl (Γ : Env)
    (hEquiv : Γ.Has "kissat_find_equivalence_gate" m8BveFindEquivSpec)
    (hAnd : Γ.Has "kissat_find_and_gate" m8BveFindAndSpec)
    (hIte : Γ.Has "kissat_find_if_then_else_gate" m8BveFindIteSpec)
    (hDefK6 : Γ.Has "kissat_find_definition" m8BveGatesSpec) :
    ∀ a m Q X, m8BveGatesSpec a m Q X →
      Func.wp Γ kissat_find_gates_body a m Q X :=
  kissat_find_gates_wp Γ hEquiv hAnd hIte hDefK6

end LeanQbe.T.Examples.Kissat.Proof.Definition.ShimFc
