/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_new_binary_clause
public import LeanQbe.T.Examples.Kissat.Src.Clause
public import LeanQbe.T.Examples.Kissat.Proofs.Clause.Deps
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude

/-!
# FrameCalc WP Proof of `kissat_new_binary_clause` (`Proofs.Clause.kissat_new_binary_clause`)

Certifies `Src.Clause.kissat_new_binary_clause` against canonical small-footprint
`Spec.Clause.addBinTopSpec` (`10` arrays) via `kissat_new_binary_clause_impl`.

Zero `Proof.*` imports, zero `FullMem`, zero `public section`, `framecalc.check = true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Clause

open Std.Internal.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Src.Clause

/-- Framed forwarding WP proof for `kissat_new_binary_clause` against any callee contract `S`
for `kissat_new_binary_clause_impl`. -/
public theorem kissat_new_binary_clause_wp_framed (Γ : Env)
    (S : Spec [i64, i32, i32] [i64])
    (hImpl : Γ.Has "kissat_new_binary_clause_impl" S) :
    ∀ p m Q X, S p m Q X → Func.wp Γ kissat_new_binary_clause_body p m Q X := by
  rintro ⟨hp, a, b, ⟨⟩⟩ m Q X hspec
  unfold Func.wp kissat_new_binary_clause_body
  refine wp_call_of_spec _ _ ?_
  dsimp only [LeanQbe.T.vals, Arg.val]
  apply hImpl
  exact hspec

/-- Canonical soundness proof for `kissat_new_binary_clause` against `Spec.Clause.addBinTopSpec`. -/
public theorem kissat_new_binary_clause_wp (Γ : Env)
    (hImpl : Γ.Has "kissat_new_binary_clause_impl" addBinSpec) :
    ∀ p m Q X, addBinTopSpec p m Q X →
      Func.wp Γ kissat_new_binary_clause_body p m Q X :=
  fun p m Q X hspec =>
    kissat_new_binary_clause_wp_framed Γ addBinSpec hImpl p m Q X hspec

end LeanQbe.T.Examples.Kissat.Proofs.Clause
