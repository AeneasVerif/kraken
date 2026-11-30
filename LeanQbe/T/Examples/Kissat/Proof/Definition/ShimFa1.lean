/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Definition
public import LeanQbe.T.Examples.Kissat.Proof.Definition.Spec
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proof.Definition.WpFidBasic
import LeanQbe.T.Examples.Kissat.Proof.Definition.WpFidProp
import LeanQbe.T.Examples.Kissat.Proof.Definition.WpFidAnalyze

/-!
# Definition DFa1 Legacy Compatibility Shim (`Proof.Definition.ShimFa1`)

Stubs delegating rows `12–20` (`9` fidelity K6 kitten-clone functions) to legacy `WpFid*`
until `fc-k-def-fa1` swaps each body to canonical `Proofs/Definition/*` + `ShimCommon`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Definition.ShimFa1

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src.Definition
open LeanQbe.T.Examples.Kissat.Proof.Definition
open LeanQbe.T.Examples.Kissat.Proof.Definition.Spec

public theorem kissat_def_kitten_max_vars_impl (Γ : Env) :
    ∀ a m Q X, fidBveK6MvSpec a m Q X →
      Func.wp Γ kissat_def_kitten_max_vars_body a m Q X :=
  kissat_def_kitten_max_vars_wp Γ

public theorem kissat_def_kitten_add_ticks_impl (Γ : Env) :
    ∀ a m Q X, fidK6AddTicksSpec a m Q X →
      Func.wp Γ kissat_def_kitten_add_ticks_body a m Q X :=
  kissat_def_kitten_add_ticks_wp Γ

public theorem kissat_def_kitten_watch_impl (Γ : Env) :
    ∀ a m Q X, fidK6WatchSpec a m Q X →
      Func.wp Γ kissat_def_kitten_watch_body a m Q X :=
  kissat_def_kitten_watch_wp Γ

public theorem kissat_def_kitten_assign_impl (Γ : Env) :
    ∀ a m Q X, fidK6AssignSpec a m Q X →
      Func.wp Γ kissat_def_kitten_assign_body a m Q X :=
  kissat_def_kitten_assign_wp Γ

public theorem kissat_def_kitten_mtf_impl (Γ : Env) :
    ∀ a m Q X, fidK6MtfSpec a m Q X →
      Func.wp Γ kissat_def_kitten_mtf_body a m Q X :=
  kissat_def_kitten_mtf_wp Γ

public theorem kissat_def_kitten_backtrack_impl (Γ : Env) :
    ∀ a m Q X, fidK6BacktrackSpec a m Q X →
      Func.wp Γ kissat_def_kitten_backtrack_body a m Q X :=
  kissat_def_kitten_backtrack_wp Γ

public theorem kissat_def_kitten_propagate_impl (Γ : Env)
    (hTicks : Γ.Has "kissat_def_kitten_add_ticks" fidK6AddTicksSpec)
    (hAssign : Γ.Has "kissat_def_kitten_assign" fidK6AssignSpec) :
    ∀ a m Q X, fidK6PropSpec a m Q X →
      Func.wp Γ kissat_def_kitten_propagate_body a m Q X :=
  kissat_def_kitten_propagate_wp Γ hTicks hAssign

public theorem kissat_def_kitten_analyze_clause_impl (Γ : Env) :
    ∀ a m Q X, fidK6AnaClSpec a m Q X →
      Func.wp Γ kissat_def_kitten_analyze_clause_body a m Q X :=
  kissat_def_kitten_analyze_clause_wp Γ

public theorem kissat_def_kitten_analyze_impl (Γ : Env)
    (hAnaCl : Γ.Has "kissat_def_kitten_analyze_clause" fidK6AnaClSpec)
    (hBt : Γ.Has "kissat_def_kitten_backtrack" fidK6BacktrackSpec)
    (hMtf : Γ.Has "kissat_def_kitten_mtf" fidK6MtfSpec)
    (hWatch : Γ.Has "kissat_def_kitten_watch" fidK6WatchSpec)
    (hAssign : Γ.Has "kissat_def_kitten_assign" fidK6AssignSpec) :
    ∀ a m Q X, fidK6AnalyzeSpec a m Q X →
      Func.wp Γ kissat_def_kitten_analyze_body a m Q X :=
  kissat_def_kitten_analyze_wp Γ hAnaCl hBt hMtf hWatch hAssign

end LeanQbe.T.Examples.Kissat.Proof.Definition.ShimFa1
