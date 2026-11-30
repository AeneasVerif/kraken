/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop.Base
public import LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop.bv_blast_ite_into
public import LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop.bv_blast_ite_slice
public import LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop.bv_blast_sub_with_borrow
public import LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop.bv_blast_udiv_umod
public import LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop.bv_blast_udiv
public import LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop.bv_blast_umod
public import LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop.bv_blast_add_into
public import LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop.bv_blast_cpop_layer
public import LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop.bv_blast_cpop
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `OpsDivCpop` (`Spec.OpsDivCpop`)

Re-exports all `9` per-function `OpsDivCpop` contracts and defines `specs`, `specs_nodup`,
`specs_noExit`, `specs_xfree`, `mem_*`, and `has_*` matching
`Src.OpsDivCpop.opsDivCpopFns` 1-to-1.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop

open LeanQbe.T

/-- Canonical `9`-row `SpecEntry` table matching `Src.OpsDivCpop.opsDivCpopFns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"bv_blast_ite_into", [i64, i32, i32, i32, i32, i32], [.bool], bvBlastIteIntoSpec, true⟩
  , ⟨"bv_blast_ite_slice", [i64, i32, i32, i32, i32], [i32], bvBlastIteSliceSpec, true⟩
  , ⟨"bv_blast_sub_with_borrow", [i64, i32, i32, i32, i32], [i32], bvBlastSubWithBorrowSpec, true⟩
  , ⟨"bv_blast_udiv_umod", [i64, i32, i32, i32, i32], [i32], bvBlastUdivUmodSpec, true⟩
  , ⟨"bv_blast_udiv", [i64, i32, i32, i32], [i32], bvBlastUdivSpec, true⟩
  , ⟨"bv_blast_umod", [i64, i32, i32, i32], [i32], bvBlastUmodSpec, true⟩
  , ⟨"bv_blast_add_into", [i64, i32, i32, i32, i32], [.bool], bvBlastAddIntoSpec, true⟩
  , ⟨"bv_blast_cpop_layer", [i64, i32, i32, i32, i32], [.bool], bvBlastCpopLayerSpec, true⟩
  , ⟨"bv_blast_cpop", [i64, i32, i32], [i32], bvBlastCpopSpec, true⟩ ]

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

theorem specs_noExit : specs.all SpecEntry.noExit = true := rfl

theorem specs_xfree : ∀ e ∈ specs, Spec.XFree e.spec := by
  intro e he
  simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bvBlastIteIntoSpec_xfree
  · exact bvBlastIteSliceSpec_xfree
  · exact bvBlastSubWithBorrowSpec_xfree
  · exact bvBlastUdivUmodSpec_xfree
  · exact bvBlastUdivSpec_xfree
  · exact bvBlastUmodSpec_xfree
  · exact bvBlastAddIntoSpec_xfree
  · exact bvBlastCpopLayerSpec_xfree
  · exact bvBlastCpopSpec_xfree

theorem mem_bv_blast_ite_into :
    ⟨"bv_blast_ite_into", [i64, i32, i32, i32, i32, i32], [.bool],
        bvBlastIteIntoSpec, true⟩ ∈ specs :=
  List.mem_cons_self

theorem has_bv_blast_ite_into {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_blast_ite_into" bvBlastIteIntoSpec :=
  Env.Sat.has h mem_bv_blast_ite_into bvBlastIteIntoSpec_xfree

theorem mem_bv_blast_ite_slice :
    ⟨"bv_blast_ite_slice", [i64, i32, i32, i32, i32], [i32], bvBlastIteSliceSpec, true⟩ ∈ specs :=
  .tail _ List.mem_cons_self

theorem has_bv_blast_ite_slice {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_blast_ite_slice" bvBlastIteSliceSpec :=
  Env.Sat.has h mem_bv_blast_ite_slice bvBlastIteSliceSpec_xfree

theorem mem_bv_blast_sub_with_borrow :
    ⟨"bv_blast_sub_with_borrow", [i64, i32, i32, i32, i32], [i32],
        bvBlastSubWithBorrowSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ List.mem_cons_self)

theorem has_bv_blast_sub_with_borrow {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_blast_sub_with_borrow" bvBlastSubWithBorrowSpec :=
  Env.Sat.has h mem_bv_blast_sub_with_borrow bvBlastSubWithBorrowSpec_xfree

theorem mem_bv_blast_udiv_umod :
    ⟨"bv_blast_udiv_umod", [i64, i32, i32, i32, i32], [i32], bvBlastUdivUmodSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ List.mem_cons_self))

theorem has_bv_blast_udiv_umod {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_blast_udiv_umod" bvBlastUdivUmodSpec :=
  Env.Sat.has h mem_bv_blast_udiv_umod bvBlastUdivUmodSpec_xfree

theorem mem_bv_blast_udiv :
    ⟨"bv_blast_udiv", [i64, i32, i32, i32], [i32], bvBlastUdivSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))

theorem has_bv_blast_udiv {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_blast_udiv" bvBlastUdivSpec :=
  Env.Sat.has h mem_bv_blast_udiv bvBlastUdivSpec_xfree

theorem mem_bv_blast_umod :
    ⟨"bv_blast_umod", [i64, i32, i32, i32], [i32], bvBlastUmodSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))

theorem has_bv_blast_umod {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_blast_umod" bvBlastUmodSpec :=
  Env.Sat.has h mem_bv_blast_umod bvBlastUmodSpec_xfree

theorem mem_bv_blast_add_into :
    ⟨"bv_blast_add_into", [i64, i32, i32, i32, i32], [.bool], bvBlastAddIntoSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))

theorem has_bv_blast_add_into {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_blast_add_into" bvBlastAddIntoSpec :=
  Env.Sat.has h mem_bv_blast_add_into bvBlastAddIntoSpec_xfree

theorem mem_bv_blast_cpop_layer :
    ⟨"bv_blast_cpop_layer", [i64, i32, i32, i32, i32], [.bool],
        bvBlastCpopLayerSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))

theorem has_bv_blast_cpop_layer {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_blast_cpop_layer" bvBlastCpopLayerSpec :=
  Env.Sat.has h mem_bv_blast_cpop_layer bvBlastCpopLayerSpec_xfree

theorem mem_bv_blast_cpop :
    ⟨"bv_blast_cpop", [i64, i32, i32], [i32], bvBlastCpopSpec, true⟩ ∈ specs :=
  by simp only [specs, List.mem_cons, true_or, or_true]

theorem has_bv_blast_cpop {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_blast_cpop" bvBlastCpopSpec :=
  Env.Sat.has h mem_bv_blast_cpop bvBlastCpopSpec_xfree

end LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop
