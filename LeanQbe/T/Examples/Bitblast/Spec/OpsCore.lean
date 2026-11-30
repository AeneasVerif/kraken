/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.Base
public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.bv_slice_ok
public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.bv_blast_extract
public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.bv_blast_append
public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.bv_blast_not
public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.bv_blast_bin_bitwise
public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.bv_blast_and
public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.bv_blast_or
public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.bv_blast_xor
public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.bv_full_adder_carry
public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.bv_blast_add
public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.bv_blast_eq
public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.bv_blast_ult
public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.bv_blast_get_lsb_d
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `OpsCore` (`Spec.OpsCore`)

Re-exports all `13` per-function `OpsCore` contracts and defines `specs`, `specs_nodup`,
`specs_noExit`, `specs_xfree`, `mem_*`, and `has_*` matching
`Src.OpsCore.opsCoreFns` 1-to-1.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Spec.OpsCore

open LeanQbe.T

/-- Canonical `13`-row `SpecEntry` table matching `Src.OpsCore.opsCoreFns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"bv_slice_ok", [i64, i32, i32], [.bool], bvSliceOkSpec, true⟩
  , ⟨"bv_blast_extract", [i64, i32, i32, i32, i32], [i32], bvBlastExtractSpec, true⟩
  , ⟨"bv_blast_append", [i64, i32, i32, i32, i32], [i32], bvBlastAppendSpec, true⟩
  , ⟨"bv_blast_not", [i64, i32, i32], [i32], bvBlastNotSpec, true⟩
  , ⟨"bv_blast_bin_bitwise", [i64, i32, i32, i32, i32], [i32], bvBlastBinBitwiseSpec, true⟩
  , ⟨"bv_blast_and", [i64, i32, i32, i32], [i32], bvBlastAndSpec, true⟩
  , ⟨"bv_blast_or", [i64, i32, i32, i32], [i32], bvBlastOrSpec, true⟩
  , ⟨"bv_blast_xor", [i64, i32, i32, i32], [i32], bvBlastXorSpec, true⟩
  , ⟨"bv_full_adder_carry", [i64, i32, i32, i32], [i32], bvFullAdderCarrySpec, true⟩
  , ⟨"bv_blast_add", [i64, i32, i32, i32], [i32], bvBlastAddSpec, true⟩
  , ⟨"bv_blast_eq", [i64, i32, i32, i32], [i32], bvBlastEqSpec, true⟩
  , ⟨"bv_blast_ult", [i64, i32, i32, i32], [i32], bvBlastUltSpec, true⟩
  , ⟨"bv_blast_get_lsb_d", [i64, i32, i32, i32], [i32], bvBlastGetLsbDSpec, true⟩ ]

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

theorem specs_noExit : specs.all SpecEntry.noExit = true := rfl

theorem specs_xfree : ∀ e ∈ specs, Spec.XFree e.spec := by
  intro e he
  simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bvSliceOkSpec_xfree
  · exact bvBlastExtractSpec_xfree
  · exact bvBlastAppendSpec_xfree
  · exact bvBlastNotSpec_xfree
  · exact bvBlastBinBitwiseSpec_xfree
  · exact bvBlastAndSpec_xfree
  · exact bvBlastOrSpec_xfree
  · exact bvBlastXorSpec_xfree
  · exact bvFullAdderCarrySpec_xfree
  · exact bvBlastAddSpec_xfree
  · exact bvBlastEqSpec_xfree
  · exact bvBlastUltSpec_xfree
  · exact bvBlastGetLsbDSpec_xfree

theorem mem_bv_slice_ok :
    ⟨"bv_slice_ok", [i64, i32, i32], [.bool], bvSliceOkSpec, true⟩ ∈ specs :=
  List.mem_cons_self

theorem has_bv_slice_ok {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_slice_ok" bvSliceOkSpec :=
  Env.Sat.has h mem_bv_slice_ok bvSliceOkSpec_xfree

theorem mem_bv_blast_extract :
    ⟨"bv_blast_extract", [i64, i32, i32, i32, i32], [i32], bvBlastExtractSpec, true⟩ ∈ specs :=
  .tail _ List.mem_cons_self

theorem has_bv_blast_extract {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_blast_extract" bvBlastExtractSpec :=
  Env.Sat.has h mem_bv_blast_extract bvBlastExtractSpec_xfree

theorem mem_bv_blast_append :
    ⟨"bv_blast_append", [i64, i32, i32, i32, i32], [i32], bvBlastAppendSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ List.mem_cons_self)

theorem has_bv_blast_append {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_blast_append" bvBlastAppendSpec :=
  Env.Sat.has h mem_bv_blast_append bvBlastAppendSpec_xfree

theorem mem_bv_blast_not :
    ⟨"bv_blast_not", [i64, i32, i32], [i32], bvBlastNotSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ List.mem_cons_self))

theorem has_bv_blast_not {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_blast_not" bvBlastNotSpec :=
  Env.Sat.has h mem_bv_blast_not bvBlastNotSpec_xfree

theorem mem_bv_blast_bin_bitwise :
    ⟨"bv_blast_bin_bitwise", [i64, i32, i32, i32, i32], [i32],
        bvBlastBinBitwiseSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))

theorem has_bv_blast_bin_bitwise {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_blast_bin_bitwise" bvBlastBinBitwiseSpec :=
  Env.Sat.has h mem_bv_blast_bin_bitwise bvBlastBinBitwiseSpec_xfree

theorem mem_bv_blast_and :
    ⟨"bv_blast_and", [i64, i32, i32, i32], [i32], bvBlastAndSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))

theorem has_bv_blast_and {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_blast_and" bvBlastAndSpec :=
  Env.Sat.has h mem_bv_blast_and bvBlastAndSpec_xfree

theorem mem_bv_blast_or :
    ⟨"bv_blast_or", [i64, i32, i32, i32], [i32], bvBlastOrSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))

theorem has_bv_blast_or {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_blast_or" bvBlastOrSpec :=
  Env.Sat.has h mem_bv_blast_or bvBlastOrSpec_xfree

theorem mem_bv_blast_xor :
    ⟨"bv_blast_xor", [i64, i32, i32, i32], [i32], bvBlastXorSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))

theorem has_bv_blast_xor {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_blast_xor" bvBlastXorSpec :=
  Env.Sat.has h mem_bv_blast_xor bvBlastXorSpec_xfree

theorem mem_bv_full_adder_carry :
    ⟨"bv_full_adder_carry", [i64, i32, i32, i32], [i32], bvFullAdderCarrySpec, true⟩ ∈ specs :=
  by simp only [specs, List.mem_cons, true_or, or_true]

theorem has_bv_full_adder_carry {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_full_adder_carry" bvFullAdderCarrySpec :=
  Env.Sat.has h mem_bv_full_adder_carry bvFullAdderCarrySpec_xfree

theorem mem_bv_blast_add :
    ⟨"bv_blast_add", [i64, i32, i32, i32], [i32], bvBlastAddSpec, true⟩ ∈ specs :=
  by simp only [specs, List.mem_cons, true_or, or_true]

theorem has_bv_blast_add {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_blast_add" bvBlastAddSpec :=
  Env.Sat.has h mem_bv_blast_add bvBlastAddSpec_xfree

theorem mem_bv_blast_eq :
    ⟨"bv_blast_eq", [i64, i32, i32, i32], [i32], bvBlastEqSpec, true⟩ ∈ specs :=
  by simp only [specs, List.mem_cons, true_or, or_true]

theorem has_bv_blast_eq {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_blast_eq" bvBlastEqSpec :=
  Env.Sat.has h mem_bv_blast_eq bvBlastEqSpec_xfree

theorem mem_bv_blast_ult :
    ⟨"bv_blast_ult", [i64, i32, i32, i32], [i32], bvBlastUltSpec, true⟩ ∈ specs :=
  by simp only [specs, List.mem_cons, true_or, or_true]

theorem has_bv_blast_ult {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_blast_ult" bvBlastUltSpec :=
  Env.Sat.has h mem_bv_blast_ult bvBlastUltSpec_xfree

theorem mem_bv_blast_get_lsb_d :
    ⟨"bv_blast_get_lsb_d", [i64, i32, i32, i32], [i32], bvBlastGetLsbDSpec, true⟩ ∈ specs :=
  by simp only [specs, List.mem_cons, true_or, or_true]

theorem has_bv_blast_get_lsb_d {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_blast_get_lsb_d" bvBlastGetLsbDSpec :=
  Env.Sat.has h mem_bv_blast_get_lsb_d bvBlastGetLsbDSpec_xfree

end LeanQbe.T.Examples.Bitblast.Spec.OpsCore
