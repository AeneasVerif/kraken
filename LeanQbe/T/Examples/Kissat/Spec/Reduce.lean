/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Reduce.Base
public import LeanQbe.T.Examples.Kissat.Spec.Reduce.kissat_reducible_less
public import LeanQbe.T.Examples.Kissat.Spec.Reduce.kissat_reducible_sift
public import LeanQbe.T.Examples.Kissat.Spec.Reduce.kissat_sort_reducibles
public import LeanQbe.T.Examples.Kissat.Spec.Reduce.kissat_reduce
public import LeanQbe.T.Examples.Kissat.Spec.Reduce.kissat_reduce_purge

/-!
# Canonical Upward-Only Specification Hub for `Reduce` (`Spec.Reduce`)

Re-exports all `5` per-function `Reduce` contracts and defines `specs`, `specs_nodup`,
`specs_noExit`, `mem_*`, and `has_*` (small-footprint, upward-only, zero legacy imports).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Reduce

open LeanQbe.T

/-- Canonical `5`-row `SpecEntry` table matching `Src.Reduce.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_reducible_less", [i64, i32, i32], [.bool], reducibleLessSpec, true⟩
  , ⟨"kissat_reducible_sift", [i64, i64, i64, i64], [], reducibleSiftSpec, true⟩
  , ⟨"kissat_sort_reducibles", [i64, i64], [], sortReduciblesSpec, true⟩
  , ⟨"kissat_reduce", [i64, .bool], [i64], reduceSpec, true⟩
  , ⟨"kissat_reduce_purge", [i64], [i64], reducePurgeSpec, true⟩ ]

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

theorem specs_noExit : specs.all SpecEntry.noExit = true := rfl

theorem mem_kissat_reducible_less :
    ⟨"kissat_reducible_less", [i64, i32, i32], [.bool], reducibleLessSpec, true⟩ ∈ specs :=
  List.mem_cons_self

theorem mem_kissat_reducible_sift :
    ⟨"kissat_reducible_sift", [i64, i64, i64, i64], [], reducibleSiftSpec, true⟩ ∈ specs :=
  .tail _ List.mem_cons_self

theorem mem_kissat_sort_reducibles :
    ⟨"kissat_sort_reducibles", [i64, i64], [], sortReduciblesSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ List.mem_cons_self)

theorem mem_kissat_reduce :
    ⟨"kissat_reduce", [i64, .bool], [i64], reduceSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ List.mem_cons_self))

theorem mem_kissat_reduce_purge :
    ⟨"kissat_reduce_purge", [i64], [i64], reducePurgeSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))

theorem has_kissat_reducible_less {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_reducible_less" reducibleLessSpec :=
  Env.Sat.has h mem_kissat_reducible_less reducibleLessSpec_xfree

theorem has_kissat_reducible_sift {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_reducible_sift" reducibleSiftSpec :=
  Env.Sat.has h mem_kissat_reducible_sift reducibleSiftSpec_xfree

theorem has_kissat_sort_reducibles {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_sort_reducibles" sortReduciblesSpec :=
  Env.Sat.has h mem_kissat_sort_reducibles sortReduciblesSpec_xfree

theorem has_kissat_reduce {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_reduce" reduceSpec :=
  Env.Sat.has h mem_kissat_reduce reduceSpec_xfree

theorem has_kissat_reduce_purge {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "kissat_reduce_purge" reducePurgeSpec :=
  Env.Sat.has h mem_kissat_reduce_purge reducePurgeSpec_xfree

end LeanQbe.T.Examples.Kissat.Spec.Reduce
