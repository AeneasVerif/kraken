/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Backbone.kissat_count_watches
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64u_from_u64
public import LeanQbe.T.Examples.Kissat.Spec.Float64.f64s_add
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_dec_clause_count
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Specification Dependencies for `Proofs.Gates` (`Proofs.Gates.Deps`)

Bundles all `4` external callee specs (`Float64.f64u_from_u64`, `Float64.f64s_add`,
`Limits.kissat_dec_clause_count`, `Backbone.kissat_count_watches`) into `deps`, and extracts
`Γ.Has` projections for each external callee (`0` `FullMem`, `0` `Proof.*`, `0` `sorry`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Gates

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Backbone
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Spec.Limits

@[expose] public def deps : List SpecEntry :=
  [ ⟨"kissat_count_watches", [i64, i32], [i64], countWatchesSpec, true⟩
  , ⟨"f64u_from_u64", [i64], [i64], f64uFromU64Spec, true⟩
  , ⟨"f64s_add", [i64, i64], [i64], f64sAddSpec, true⟩
  , ⟨"kissat_dec_clause_count", [i64, i32], [], decClauseCountSpec, true⟩ ]

public theorem deps_nodup : (deps.map SpecEntry.name).Nodup := by decide

public theorem has_f64u_from_u64 {Γ : Env} (h : Γ.Sat deps) :
    Γ.Has "f64u_from_u64" f64uFromU64Spec :=
  Env.Sat.has h
    (e := ⟨"f64u_from_u64", [i64], [i64], f64uFromU64Spec, true⟩)
    (List.mem_of_getElem? (i := 1) rfl) (by xfree)

public theorem has_f64s_add {Γ : Env} (h : Γ.Sat deps) :
    Γ.Has "f64s_add" f64sAddSpec :=
  Env.Sat.has h
    (e := ⟨"f64s_add", [i64, i64], [i64], f64sAddSpec, true⟩)
    (List.mem_of_getElem? (i := 2) rfl) (by xfree)

public theorem has_kissat_dec_clause_count {Γ : Env} (h : Γ.Sat deps) :
    Γ.Has "kissat_dec_clause_count" decClauseCountSpec :=
  Env.Sat.has h
    (e := ⟨"kissat_dec_clause_count", [i64, i32], [], decClauseCountSpec, true⟩)
    (List.mem_of_getElem? (i := 3) rfl) (by xfree)

public theorem has_kissat_count_watches {Γ : Env} (h : Γ.Sat deps) :
    Γ.Has "kissat_count_watches" countWatchesSpec :=
  Env.Sat.has h
    (e := ⟨"kissat_count_watches", [i64, i32], [i64], countWatchesSpec, true⟩)
    (List.mem_of_getElem? (i := 0) rfl) (by xfree)

end LeanQbe.T.Examples.Kissat.Proofs.Gates