/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Driver.Base
public import LeanQbe.T.Examples.Bitblast.Spec.Driver.bv_eval_ops_core
public import LeanQbe.T.Examples.Bitblast.Spec.Driver.bv_eval_ops_shift_mul
public import LeanQbe.T.Examples.Bitblast.Spec.Driver.bv_eval_ops_div_cpop
public import LeanQbe.T.Examples.Bitblast.Spec.Driver.bv_eval_node
public import LeanQbe.T.Examples.Bitblast.Spec.Driver.bv_eval_program
public import LeanQbe.T.Examples.Bitblast.Spec.Driver.bv_init_workspace
public import LeanQbe.T.Examples.Bitblast.Spec.Driver.bv_solve_bytes
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `Driver` (`Spec.Driver`)

Re-exports all `7` per-function `Driver` contracts and defines `specs`, `specs_nodup`,
`specs_noExit`, `specs_xfree`, `mem_*`, and `has_*` matching
`Src.Driver.fns` 1-to-1.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Spec.Driver

open LeanQbe.T

/-- Canonical `7`-row `SpecEntry` table matching `Src.Driver.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"bv_eval_ops_core", [i64, i32], [.bool], bvEvalOpsCoreSpec, true⟩
  , ⟨"bv_eval_ops_shift_mul", [i64, i32], [.bool], bvEvalOpsShiftMulSpec, true⟩
  , ⟨"bv_eval_ops_div_cpop", [i64, i32], [.bool], bvEvalOpsDivCpopSpec, true⟩
  , ⟨"bv_eval_node", [i64, i32], [.bool], bvEvalNodeSpec, true⟩
  , ⟨"bv_eval_program", [i64], [.bool], bvEvalProgramSpec, true⟩
  , ⟨"bv_init_workspace", [i64, i64, i64, i64], [.bool], bvInitWorkspaceSpec, true⟩
  , ⟨"bv_solve_bytes", [i64, i64, i64, i64, i64], [i64], bvSolveBytesSpec, true⟩ ]

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

theorem specs_noExit : specs.all SpecEntry.noExit = true := rfl

theorem specs_xfree : ∀ e ∈ specs, Spec.XFree e.spec := by
  intro e he
  simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bvEvalOpsCoreSpec_xfree
  · exact bvEvalOpsShiftMulSpec_xfree
  · exact bvEvalOpsDivCpopSpec_xfree
  · exact bvEvalNodeSpec_xfree
  · exact bvEvalProgramSpec_xfree
  · exact bvInitWorkspaceSpec_xfree
  · exact bvSolveBytesSpec_xfree

theorem mem_bv_eval_ops_core :
    ⟨"bv_eval_ops_core", [i64, i32], [.bool], bvEvalOpsCoreSpec, true⟩ ∈ specs :=
  List.mem_cons_self

theorem has_bv_eval_ops_core {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_eval_ops_core" bvEvalOpsCoreSpec :=
  Env.Sat.has h mem_bv_eval_ops_core bvEvalOpsCoreSpec_xfree

theorem mem_bv_eval_ops_shift_mul :
    ⟨"bv_eval_ops_shift_mul", [i64, i32], [.bool], bvEvalOpsShiftMulSpec, true⟩ ∈ specs :=
  .tail _ List.mem_cons_self

theorem has_bv_eval_ops_shift_mul {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_eval_ops_shift_mul" bvEvalOpsShiftMulSpec :=
  Env.Sat.has h mem_bv_eval_ops_shift_mul bvEvalOpsShiftMulSpec_xfree

theorem mem_bv_eval_ops_div_cpop :
    ⟨"bv_eval_ops_div_cpop", [i64, i32], [.bool], bvEvalOpsDivCpopSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ List.mem_cons_self)

theorem has_bv_eval_ops_div_cpop {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_eval_ops_div_cpop" bvEvalOpsDivCpopSpec :=
  Env.Sat.has h mem_bv_eval_ops_div_cpop bvEvalOpsDivCpopSpec_xfree

theorem mem_bv_eval_node :
    ⟨"bv_eval_node", [i64, i32], [.bool], bvEvalNodeSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ List.mem_cons_self))

theorem has_bv_eval_node {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_eval_node" bvEvalNodeSpec :=
  Env.Sat.has h mem_bv_eval_node bvEvalNodeSpec_xfree

theorem mem_bv_eval_program :
    ⟨"bv_eval_program", [i64], [.bool], bvEvalProgramSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))

theorem has_bv_eval_program {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_eval_program" bvEvalProgramSpec :=
  Env.Sat.has h mem_bv_eval_program bvEvalProgramSpec_xfree

theorem mem_bv_init_workspace :
    ⟨"bv_init_workspace", [i64, i64, i64, i64], [.bool], bvInitWorkspaceSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))

theorem has_bv_init_workspace {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_init_workspace" bvInitWorkspaceSpec :=
  Env.Sat.has h mem_bv_init_workspace bvInitWorkspaceSpec_xfree

theorem mem_bv_solve_bytes :
    ⟨"bv_solve_bytes", [i64, i64, i64, i64, i64], [i64], bvSolveBytesSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))

theorem has_bv_solve_bytes {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_solve_bytes" bvSolveBytesSpec :=
  Env.Sat.has h mem_bv_solve_bytes bvSolveBytesSpec_xfree

end LeanQbe.T.Examples.Bitblast.Spec.Driver
