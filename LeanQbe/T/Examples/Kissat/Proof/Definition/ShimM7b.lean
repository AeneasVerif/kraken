/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Definition
public import LeanQbe.T.Examples.Kissat.Proof.Definition.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Gates.Spec
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proof.Definition.WpM7DefK6
import LeanQbe.T.Examples.Kissat.Proof.Definition.WpM7Gates

/-!
# Definition DM7b Legacy Compatibility Shim (`Proof.Definition.ShimM7b`)

Stubs delegating rows `10–11` (`kissat_find_definition_fallback`, `kissat_find_gates_fallback`)
to legacy `WpM7DefK6` / `WpM7Gates` until `fc-k-def-m7b` swaps each body to canonical FrameCalc.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Definition.ShimM7b

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src.Definition
open LeanQbe.T.Examples.Kissat.Proof.Gates
open LeanQbe.T.Examples.Kissat.Proof.Definition
open LeanQbe.T.Examples.Kissat.Proof.Definition.Spec

public theorem kissat_find_definition_fallback_impl (Γ : Env)
    (h_watch : Γ.Has "kissat_def_kitten_watch_fallback" fullK6WatchM7Spec)
    (h_solve : Γ.Has "kissat_def_kitten_solve_fallback" fullK6SolveM7Spec)
    (h_core : Γ.Has "kissat_def_kitten_core_fallback" fullK6CoreM7Spec)
    (h_cert : Γ.Has "kissat_def_certify_unit" fidBveCertifyUnitSpec) :
    ∀ a m Q X, fullBveGatesM7Spec a m Q X →
      Func.wp Γ kissat_find_definition_fallback_body a m Q X :=
  kissat_find_definition_fallback_wp Γ h_watch h_solve h_core h_cert

public theorem kissat_find_gates_fallback_impl (Γ : Env)
    (h_eq : Γ.Has "kissat_find_equivalence_gate_fallback" fullBveFindEquivM7Spec)
    (h_and : Γ.Has "kissat_find_and_gate_fallback" fullBveFindAndM7Spec)
    (h_ite : Γ.Has "kissat_find_if_then_else_gate_fallback" fullBveFindIteM7Spec)
    (h_xor : Γ.Has "kissat_find_xor_gate" fullBveFindXorM7Spec)
    (h_k6 : Γ.Has "kissat_find_definition_fallback" fullBveGatesM7Spec) :
    ∀ a m Q X, fullBveGatesM7Spec a m Q X →
      Func.wp Γ kissat_find_gates_fallback_body a m Q X :=
  kissat_find_gates_fallback_wp Γ h_eq h_and h_ite h_xor h_k6

end LeanQbe.T.Examples.Kissat.Proof.Definition.ShimM7b
