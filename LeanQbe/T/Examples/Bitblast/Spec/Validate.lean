/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Validate.Base
public import LeanQbe.T.Examples.Bitblast.Spec.Validate.bv_read_u32
public import LeanQbe.T.Examples.Bitblast.Spec.Validate.bv_count_atoms
public import LeanQbe.T.Examples.Bitblast.Spec.Validate.bv_validate_node
public import LeanQbe.T.Examples.Bitblast.Spec.Validate.bv_validate
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `Validate` (`Spec.Validate`)

Re-exports all `4` per-function `Validate` contracts and defines `specs`, `specs_nodup`,
`specs_noExit`, `specs_xfree`, `mem_*`, and `has_*` matching
`Src.Validate.fns` 1-to-1.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Spec.Validate

open LeanQbe.T

/-- Canonical `4`-row `SpecEntry` table matching `Src.Validate.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"bv_read_u32", [i64, i64], [i32], bvReadU32Spec, true⟩
  , ⟨"bv_count_atoms", [i64, i32], [i64], bvCountAtomsSpec, true⟩
  , ⟨"bv_validate_node", [i64, i64, i32, i32, i32], [.bool], bvValidateNodeSpec, true⟩
  , ⟨"bv_validate", [i64, i64], [.bool], bvValidateSpec, true⟩ ]

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

theorem specs_noExit : specs.all SpecEntry.noExit = true := rfl

theorem specs_xfree : ∀ e ∈ specs, Spec.XFree e.spec := by
  intro e he
  simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with
    rfl | rfl | rfl | rfl
  · exact bvReadU32Spec_xfree
  · exact bvCountAtomsSpec_xfree
  · exact bvValidateNodeSpec_xfree
  · exact bvValidateSpec_xfree

theorem mem_bv_read_u32 :
    ⟨"bv_read_u32", [i64, i64], [i32], bvReadU32Spec, true⟩ ∈ specs :=
  List.mem_cons_self

theorem has_bv_read_u32 {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_read_u32" bvReadU32Spec :=
  Env.Sat.has h mem_bv_read_u32 bvReadU32Spec_xfree

theorem mem_bv_count_atoms :
    ⟨"bv_count_atoms", [i64, i32], [i64], bvCountAtomsSpec, true⟩ ∈ specs :=
  .tail _ List.mem_cons_self

theorem has_bv_count_atoms {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_count_atoms" bvCountAtomsSpec :=
  Env.Sat.has h mem_bv_count_atoms bvCountAtomsSpec_xfree

theorem mem_bv_validate_node :
    ⟨"bv_validate_node", [i64, i64, i32, i32, i32], [.bool], bvValidateNodeSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ List.mem_cons_self)

theorem has_bv_validate_node {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_validate_node" bvValidateNodeSpec :=
  Env.Sat.has h mem_bv_validate_node bvValidateNodeSpec_xfree

theorem mem_bv_validate :
    ⟨"bv_validate", [i64, i64], [.bool], bvValidateSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ List.mem_cons_self))

theorem has_bv_validate {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_validate" bvValidateSpec :=
  Env.Sat.has h mem_bv_validate bvValidateSpec_xfree

end LeanQbe.T.Examples.Bitblast.Spec.Validate
