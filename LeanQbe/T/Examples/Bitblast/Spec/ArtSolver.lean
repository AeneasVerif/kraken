/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.ArtSolver.Base
public import LeanQbe.T.Examples.Bitblast.Spec.ArtSolver.bv_check_miter_root
public import LeanQbe.T.Examples.Bitblast.Spec.ArtSolver.bv_eval_miter_with_retry
public import LeanQbe.T.Examples.Bitblast.Spec.ArtSolver.bv_fill_miter_olit
public import LeanQbe.T.Examples.Bitblast.Spec.ArtSolver.bv_solve_bytes_arisca
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `ArtSolver` (`Spec.ArtSolver`)

Re-exports all `4` per-function `ArtSolver` contracts and defines `specs`, `specs_nodup`,
`specs_noExit`, `specs_xfree`, `mem_*`, and `has_*` matching
`Src.ArtSolver.artSolverFns` 1-to-1.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Spec.ArtSolver

open LeanQbe.T

/-- Canonical `4`-row `SpecEntry` table matching `Src.ArtSolver.artSolverFns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"bv_check_miter_root", [i64], [.bool], bvCheckMiterRootSpec, true⟩
  , ⟨"bv_eval_miter_with_retry", [i64, i64, i64], [i64], bvEvalMiterWithRetrySpec, true⟩
  , ⟨"bv_fill_miter_olit", [i64, i64, i32, i32, i32], [], bvFillMiterOlitSpec, true⟩
  , ⟨"bv_solve_bytes_arisca", [i64, i64, i64, i64, i64, i64], [i64],
      bvSolveBytesAriscaSpec, true⟩ ]

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

theorem specs_noExit : specs.all SpecEntry.noExit = true := rfl

theorem specs_xfree : ∀ e ∈ specs, Spec.XFree e.spec := by
  intro e he
  simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with
    rfl | rfl | rfl | rfl
  · exact bvCheckMiterRootSpec_xfree
  · exact bvEvalMiterWithRetrySpec_xfree
  · exact bvFillMiterOlitSpec_xfree
  · exact bvSolveBytesAriscaSpec_xfree

theorem mem_bv_check_miter_root :
    ⟨"bv_check_miter_root", [i64], [.bool], bvCheckMiterRootSpec, true⟩ ∈ specs :=
  List.mem_cons_self

theorem has_bv_check_miter_root {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_check_miter_root" bvCheckMiterRootSpec :=
  Env.Sat.has h mem_bv_check_miter_root bvCheckMiterRootSpec_xfree

theorem mem_bv_eval_miter_with_retry :
    ⟨"bv_eval_miter_with_retry", [i64, i64, i64], [i64], bvEvalMiterWithRetrySpec, true⟩ ∈ specs :=
  .tail _ List.mem_cons_self

theorem has_bv_eval_miter_with_retry {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_eval_miter_with_retry" bvEvalMiterWithRetrySpec :=
  Env.Sat.has h mem_bv_eval_miter_with_retry bvEvalMiterWithRetrySpec_xfree

theorem mem_bv_fill_miter_olit :
    ⟨"bv_fill_miter_olit", [i64, i64, i32, i32, i32], [], bvFillMiterOlitSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ List.mem_cons_self)

theorem has_bv_fill_miter_olit {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_fill_miter_olit" bvFillMiterOlitSpec :=
  Env.Sat.has h mem_bv_fill_miter_olit bvFillMiterOlitSpec_xfree

theorem mem_bv_solve_bytes_arisca :
    ⟨"bv_solve_bytes_arisca", [i64, i64, i64, i64, i64, i64], [i64],
      bvSolveBytesAriscaSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ List.mem_cons_self))

theorem has_bv_solve_bytes_arisca {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_solve_bytes_arisca" bvSolveBytesAriscaSpec :=
  Env.Sat.has h mem_bv_solve_bytes_arisca bvSolveBytesAriscaSpec_xfree

end LeanQbe.T.Examples.Bitblast.Spec.ArtSolver
