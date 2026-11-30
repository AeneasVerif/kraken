/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.Base
public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.bv_copy_lits
public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.bv_blast_replicate
public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.bv_blast_rotl
public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.bv_blast_rotr
public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.bv_blast_ashrc
public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.bv_blast_reverse
public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.bv_blast_shift_var
public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.bv_blast_shl
public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.bv_blast_ushr
public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.bv_blast_ashr
public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.bv_blast_mul
public import LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul.bv_blast_clz
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `OpsShiftMul` (`Spec.OpsShiftMul`)

Re-exports all `12` per-function `OpsShiftMul` contracts and defines `specs`, `specs_nodup`,
`specs_noExit`, `specs_xfree`, `mem_*`, and `has_*` matching
`Src.OpsShiftMul.opsShiftMulFns` 1-to-1.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul

open LeanQbe.T

/-- Canonical `12`-row `SpecEntry` table matching `Src.OpsShiftMul.opsShiftMulFns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"bv_copy_lits", [i64, i32, i32, i32], [], bvCopyLitsSpec, true⟩
  , ⟨"bv_blast_replicate", [i64, i32, i32, i32], [i32], bvBlastReplicateSpec, true⟩
  , ⟨"bv_blast_rotl", [i64, i32, i32, i32], [i32], bvBlastRotlSpec, true⟩
  , ⟨"bv_blast_rotr", [i64, i32, i32, i32], [i32], bvBlastRotrSpec, true⟩
  , ⟨"bv_blast_ashrc", [i64, i32, i32, i32], [i32], bvBlastAshrcSpec, true⟩
  , ⟨"bv_blast_reverse", [i64, i32, i32], [i32], bvBlastReverseSpec, true⟩
  , ⟨"bv_blast_shift_var", [i64, i32, i32, i32, i32, i32], [i32], bvBlastShiftVarSpec, true⟩
  , ⟨"bv_blast_shl", [i64, i32, i32, i32, i32], [i32], bvBlastShlSpec, true⟩
  , ⟨"bv_blast_ushr", [i64, i32, i32, i32, i32], [i32], bvBlastUshrSpec, true⟩
  , ⟨"bv_blast_ashr", [i64, i32, i32, i32, i32], [i32], bvBlastAshrSpec, true⟩
  , ⟨"bv_blast_mul", [i64, i32, i32, i32], [i32], bvBlastMulSpec, true⟩
  , ⟨"bv_blast_clz", [i64, i32, i32], [i32], bvBlastClzSpec, true⟩ ]

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

theorem specs_noExit : specs.all SpecEntry.noExit = true := rfl

theorem specs_xfree : ∀ e ∈ specs, Spec.XFree e.spec := by
  intro e he
  simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bvCopyLitsSpec_xfree
  · exact bvBlastReplicateSpec_xfree
  · exact bvBlastRotlSpec_xfree
  · exact bvBlastRotrSpec_xfree
  · exact bvBlastAshrcSpec_xfree
  · exact bvBlastReverseSpec_xfree
  · exact bvBlastShiftVarSpec_xfree
  · exact bvBlastShlSpec_xfree
  · exact bvBlastUshrSpec_xfree
  · exact bvBlastAshrSpec_xfree
  · exact bvBlastMulSpec_xfree
  · exact bvBlastClzSpec_xfree

theorem mem_bv_copy_lits :
    ⟨"bv_copy_lits", [i64, i32, i32, i32], [], bvCopyLitsSpec, true⟩ ∈ specs :=
  List.mem_cons_self

theorem has_bv_copy_lits {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_copy_lits" bvCopyLitsSpec :=
  Env.Sat.has h mem_bv_copy_lits bvCopyLitsSpec_xfree

theorem mem_bv_blast_replicate :
    ⟨"bv_blast_replicate", [i64, i32, i32, i32], [i32], bvBlastReplicateSpec, true⟩ ∈ specs :=
  .tail _ List.mem_cons_self

theorem has_bv_blast_replicate {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_blast_replicate" bvBlastReplicateSpec :=
  Env.Sat.has h mem_bv_blast_replicate bvBlastReplicateSpec_xfree

theorem mem_bv_blast_rotl :
    ⟨"bv_blast_rotl", [i64, i32, i32, i32], [i32], bvBlastRotlSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ List.mem_cons_self)

theorem has_bv_blast_rotl {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_blast_rotl" bvBlastRotlSpec :=
  Env.Sat.has h mem_bv_blast_rotl bvBlastRotlSpec_xfree

theorem mem_bv_blast_rotr :
    ⟨"bv_blast_rotr", [i64, i32, i32, i32], [i32], bvBlastRotrSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ List.mem_cons_self))

theorem has_bv_blast_rotr {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_blast_rotr" bvBlastRotrSpec :=
  Env.Sat.has h mem_bv_blast_rotr bvBlastRotrSpec_xfree

theorem mem_bv_blast_ashrc :
    ⟨"bv_blast_ashrc", [i64, i32, i32, i32], [i32], bvBlastAshrcSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))

theorem has_bv_blast_ashrc {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_blast_ashrc" bvBlastAshrcSpec :=
  Env.Sat.has h mem_bv_blast_ashrc bvBlastAshrcSpec_xfree

theorem mem_bv_blast_reverse :
    ⟨"bv_blast_reverse", [i64, i32, i32], [i32], bvBlastReverseSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))

theorem has_bv_blast_reverse {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_blast_reverse" bvBlastReverseSpec :=
  Env.Sat.has h mem_bv_blast_reverse bvBlastReverseSpec_xfree

theorem mem_bv_blast_shift_var :
    ⟨"bv_blast_shift_var", [i64, i32, i32, i32, i32, i32], [i32],
        bvBlastShiftVarSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))

theorem has_bv_blast_shift_var {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_blast_shift_var" bvBlastShiftVarSpec :=
  Env.Sat.has h mem_bv_blast_shift_var bvBlastShiftVarSpec_xfree

theorem mem_bv_blast_shl :
    ⟨"bv_blast_shl", [i64, i32, i32, i32, i32], [i32], bvBlastShlSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))

theorem has_bv_blast_shl {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_blast_shl" bvBlastShlSpec :=
  Env.Sat.has h mem_bv_blast_shl bvBlastShlSpec_xfree

theorem mem_bv_blast_ushr :
    ⟨"bv_blast_ushr", [i64, i32, i32, i32, i32], [i32], bvBlastUshrSpec, true⟩ ∈ specs :=
  by simp only [specs, List.mem_cons, true_or, or_true]

theorem has_bv_blast_ushr {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_blast_ushr" bvBlastUshrSpec :=
  Env.Sat.has h mem_bv_blast_ushr bvBlastUshrSpec_xfree

theorem mem_bv_blast_ashr :
    ⟨"bv_blast_ashr", [i64, i32, i32, i32, i32], [i32], bvBlastAshrSpec, true⟩ ∈ specs :=
  by simp only [specs, List.mem_cons, true_or, or_true]

theorem has_bv_blast_ashr {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_blast_ashr" bvBlastAshrSpec :=
  Env.Sat.has h mem_bv_blast_ashr bvBlastAshrSpec_xfree

theorem mem_bv_blast_mul :
    ⟨"bv_blast_mul", [i64, i32, i32, i32], [i32], bvBlastMulSpec, true⟩ ∈ specs :=
  by simp only [specs, List.mem_cons, true_or, or_true]

theorem has_bv_blast_mul {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_blast_mul" bvBlastMulSpec :=
  Env.Sat.has h mem_bv_blast_mul bvBlastMulSpec_xfree

theorem mem_bv_blast_clz :
    ⟨"bv_blast_clz", [i64, i32, i32], [i32], bvBlastClzSpec, true⟩ ∈ specs :=
  by simp only [specs, List.mem_cons, true_or, or_true]

theorem has_bv_blast_clz {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_blast_clz" bvBlastClzSpec :=
  Env.Sat.has h mem_bv_blast_clz bvBlastClzSpec_xfree

end LeanQbe.T.Examples.Bitblast.Spec.OpsShiftMul
