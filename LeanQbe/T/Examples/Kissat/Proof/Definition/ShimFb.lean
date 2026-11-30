/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Definition
public import LeanQbe.T.Examples.Kissat.Proof.Definition.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Backtrack.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Kitten.Spec
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proof.Definition.WpFidCert

/-!
# Definition DFb Legacy Compatibility Shim (`Proof.Definition.ShimFb`)

Stub delegating row `9` (`kissat_def_certify_unit`) to legacy `WpFidCert` until Wave-2
`fc-k-def-fb` swaps the body to canonical FrameCalc.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Definition.ShimFb

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src.Definition
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.Kitten.Spec
open LeanQbe.T.Examples.Kissat.Proof.Definition
open LeanQbe.T.Examples.Kissat.Proof.Definition.Spec

public theorem kissat_def_certify_unit_impl (Γ : Env)
    (hMaxV : Γ.Has "kitten_max_vars" m6MaxVSpec)
    (hInit : Γ.Has "kitten_init" step13K6InitSpec)
    (hAdd : Γ.Has "kitten_add_clause" step13K6AddClauseSpec)
    (hSolve : Γ.Has "kitten_solve" step13K6SolveSpec)
    (hAssign : Γ.Has "kissat_assign_at_level" fullAssignLvlSpec) :
    ∀ a m Q X, fidBveCertifyUnitSpec a m Q X →
      Func.wp Γ kissat_def_certify_unit_body a m Q X :=
  kissat_def_certify_unit_wp Γ hMaxV hInit hAdd hSolve hAssign

end LeanQbe.T.Examples.Kissat.Proof.Definition.ShimFb
