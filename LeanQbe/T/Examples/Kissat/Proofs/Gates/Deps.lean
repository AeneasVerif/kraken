/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Backbone
public import LeanQbe.T.Examples.Kissat.Spec.Float64
public import LeanQbe.T.Examples.Kissat.Spec.Gates
public import LeanQbe.T.Examples.Kissat.Spec.Limits
public import LeanQbe.T.Examples.Kissat.Src.Gates
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Specification Dependencies for `Proofs.Gates` (`Proofs.Gates.Deps`)

Bundles all `4` external callee specs (`Float64.f64u_from_u64`, `Float64.f64s_add`,
`Limits.kissat_dec_clause_count`, `Backbone.kissat_count_watches`) into `deps`, verifies
`specs_sigs : Spec.Gates.specs.map SpecEntry.sig = Src.Gates.fns.map Fn.sig`, and extracts
`Γ.Has` projections for each external callee (`0` `FullMem`, `0` `Proof.*`, `0` `sorry`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Gates

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Backbone
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Gates

@[expose] public def deps : List SpecEntry :=
  Spec.Backbone.specs ++ Spec.Float64.specs ++ Spec.Limits.specs

public theorem specs_sigs :
    Spec.Gates.specs.map SpecEntry.sig = Src.Gates.fns.map Fn.sig := by
  decide

public theorem has_f64u_from_u64 {Γ : Env} (h : Γ.Sat deps) :
    Γ.Has "f64u_from_u64" f64uFromU64Spec :=
  Spec.Float64.has_f64u_from_u64 fun e he => h e (by simp [deps, he])

public theorem has_f64s_add {Γ : Env} (h : Γ.Sat deps) :
    Γ.Has "f64s_add" f64sAddSpec :=
  Spec.Float64.has_f64s_add fun e he => h e (by simp [deps, he])

public theorem has_kissat_dec_clause_count {Γ : Env} (h : Γ.Sat deps) :
    Γ.Has "kissat_dec_clause_count" decClauseCountSpec :=
  Env.Sat.has h
    (e := ⟨"kissat_dec_clause_count", [i64, i32], [], decClauseCountSpec, true⟩)
    (by simp [deps, Spec.Limits.specs]) (by xfree)

public theorem has_kissat_count_watches {Γ : Env} (h : Γ.Sat deps) :
    Γ.Has "kissat_count_watches" countWatchesSpec :=
  Env.Sat.has h
    (e := ⟨"kissat_count_watches", [i64, i32], [i64], countWatchesSpec, true⟩)
    (by simp [deps, Spec.Backbone.specs]) (by xfree)

end LeanQbe.T.Examples.Kissat.Proofs.Gates