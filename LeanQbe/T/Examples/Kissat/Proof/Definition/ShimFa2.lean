/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Definition
public import LeanQbe.T.Examples.Kissat.Proof.Definition.Spec
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proof.Definition.WpFidSolve
import LeanQbe.T.Examples.Kissat.Proof.Definition.WpFidCore

/-!
# Definition DFa2 Legacy Compatibility Shim (`Proof.Definition.ShimFa2`)

Stubs delegating rows `21–22` (`kissat_def_kitten_solve`, `kissat_def_kitten_core`) to legacy
`WpFidSolve` / `WpFidCore` until `fc-k-def-fa2` swaps each body to canonical FrameCalc.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Definition.ShimFa2

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src.Definition
open LeanQbe.T.Examples.Kissat.Proof.Definition
open LeanQbe.T.Examples.Kissat.Proof.Definition.Spec

public theorem kissat_def_kitten_solve_impl (Γ : Env)
    (hBt : Γ.Has "kissat_def_kitten_backtrack" fidK6BacktrackSpec)
    (hAssign : Γ.Has "kissat_def_kitten_assign" fidK6AssignSpec)
    (hProp : Γ.Has "kissat_def_kitten_propagate" fidK6PropSpec)
    (hAna : Γ.Has "kissat_def_kitten_analyze" fidK6AnalyzeSpec) :
    ∀ a m Q X, fidK6SolveSpec a m Q X →
      Func.wp Γ kissat_def_kitten_solve_body a m Q X :=
  kissat_def_kitten_solve_wp Γ hBt hAssign hProp hAna

public theorem kissat_def_kitten_core_impl (Γ : Env) :
    ∀ a m Q X, fidK6CoreSpec a m Q X →
      Func.wp Γ kissat_def_kitten_core_body a m Q X :=
  kissat_def_kitten_core_wp Γ

end LeanQbe.T.Examples.Kissat.Proof.Definition.ShimFa2
