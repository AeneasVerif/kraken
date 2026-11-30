/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Aig.Base
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_hash_pair
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_aig_init
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_mk_and
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_aig_not
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_aig_or
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_aig_xor
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_aig_beq
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_aig_ite
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_lits_mark
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_lits_release
public import LeanQbe.T.Examples.Bitblast.Spec.Aig.bv_lits_alloc
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `Aig` (`Spec.Aig`)

Re-exports all `11` per-function `Aig` contracts and defines `specs`, `specs_nodup`,
`specs_noExit`, `specs_xfree`, `mem_*`, and `has_*` matching
`Src.Aig.fns` 1-to-1.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Spec.Aig

open LeanQbe.T

/-- Canonical `11`-row `SpecEntry` table matching `Src.Aig.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"bv_hash_pair", [i32, i32], [i32], bvHashPairSpec, true⟩
  , ⟨"bv_aig_init", [i64, i64, i32, i64, i32, i32], [], bvAigInitSpec, true⟩
  , ⟨"bv_mk_and", [i64, i32, i32], [i32], bvMkAndSpec, true⟩
  , ⟨"bv_aig_not", [i32], [i32], bvAigNotSpec, true⟩
  , ⟨"bv_aig_or", [i64, i32, i32], [i32], bvAigOrSpec, true⟩
  , ⟨"bv_aig_xor", [i64, i32, i32], [i32], bvAigXorSpec, true⟩
  , ⟨"bv_aig_beq", [i64, i32, i32], [i32], bvAigBeqSpec, true⟩
  , ⟨"bv_aig_ite", [i64, i32, i32, i32], [i32], bvAigIteSpec, true⟩
  , ⟨"bv_lits_mark", [i64], [i32], bvLitsMarkSpec, true⟩
  , ⟨"bv_lits_release", [i64, i32], [], bvLitsReleaseSpec, true⟩
  , ⟨"bv_lits_alloc", [i64, i32], [i32], bvLitsAllocSpec, true⟩ ]

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

theorem specs_noExit : specs.all SpecEntry.noExit = true := rfl

theorem specs_xfree : ∀ e ∈ specs, Spec.XFree e.spec := by
  intro e he
  simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bvHashPairSpec_xfree
  · exact bvAigInitSpec_xfree
  · exact bvMkAndSpec_xfree
  · exact bvAigNotSpec_xfree
  · exact bvAigOrSpec_xfree
  · exact bvAigXorSpec_xfree
  · exact bvAigBeqSpec_xfree
  · exact bvAigIteSpec_xfree
  · exact bvLitsMarkSpec_xfree
  · exact bvLitsReleaseSpec_xfree
  · exact bvLitsAllocSpec_xfree

theorem mem_bv_hash_pair :
    ⟨"bv_hash_pair", [i32, i32], [i32], bvHashPairSpec, true⟩ ∈ specs :=
  List.mem_cons_self

theorem has_bv_hash_pair {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_hash_pair" bvHashPairSpec :=
  Env.Sat.has h mem_bv_hash_pair bvHashPairSpec_xfree

theorem mem_bv_aig_init :
    ⟨"bv_aig_init", [i64, i64, i32, i64, i32, i32], [], bvAigInitSpec, true⟩ ∈ specs :=
  .tail _ List.mem_cons_self

theorem has_bv_aig_init {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_aig_init" bvAigInitSpec :=
  Env.Sat.has h mem_bv_aig_init bvAigInitSpec_xfree

theorem mem_bv_mk_and :
    ⟨"bv_mk_and", [i64, i32, i32], [i32], bvMkAndSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ List.mem_cons_self)

theorem has_bv_mk_and {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_mk_and" bvMkAndSpec :=
  Env.Sat.has h mem_bv_mk_and bvMkAndSpec_xfree

theorem mem_bv_aig_not :
    ⟨"bv_aig_not", [i32], [i32], bvAigNotSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ List.mem_cons_self))

theorem has_bv_aig_not {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_aig_not" bvAigNotSpec :=
  Env.Sat.has h mem_bv_aig_not bvAigNotSpec_xfree

theorem mem_bv_aig_or :
    ⟨"bv_aig_or", [i64, i32, i32], [i32], bvAigOrSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))

theorem has_bv_aig_or {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_aig_or" bvAigOrSpec :=
  Env.Sat.has h mem_bv_aig_or bvAigOrSpec_xfree

theorem mem_bv_aig_xor :
    ⟨"bv_aig_xor", [i64, i32, i32], [i32], bvAigXorSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))

theorem has_bv_aig_xor {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_aig_xor" bvAigXorSpec :=
  Env.Sat.has h mem_bv_aig_xor bvAigXorSpec_xfree

theorem mem_bv_aig_beq :
    ⟨"bv_aig_beq", [i64, i32, i32], [i32], bvAigBeqSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))

theorem has_bv_aig_beq {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_aig_beq" bvAigBeqSpec :=
  Env.Sat.has h mem_bv_aig_beq bvAigBeqSpec_xfree

theorem mem_bv_aig_ite :
    ⟨"bv_aig_ite", [i64, i32, i32, i32], [i32], bvAigIteSpec, true⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))

theorem has_bv_aig_ite {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_aig_ite" bvAigIteSpec :=
  Env.Sat.has h mem_bv_aig_ite bvAigIteSpec_xfree

theorem mem_bv_lits_mark :
    ⟨"bv_lits_mark", [i64], [i32], bvLitsMarkSpec, true⟩ ∈ specs :=
  by simp only [specs, List.mem_cons, true_or, or_true]

theorem has_bv_lits_mark {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_lits_mark" bvLitsMarkSpec :=
  Env.Sat.has h mem_bv_lits_mark bvLitsMarkSpec_xfree

theorem mem_bv_lits_release :
    ⟨"bv_lits_release", [i64, i32], [], bvLitsReleaseSpec, true⟩ ∈ specs :=
  by simp only [specs, List.mem_cons, true_or, or_true]

theorem has_bv_lits_release {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_lits_release" bvLitsReleaseSpec :=
  Env.Sat.has h mem_bv_lits_release bvLitsReleaseSpec_xfree

theorem mem_bv_lits_alloc :
    ⟨"bv_lits_alloc", [i64, i32], [i32], bvLitsAllocSpec, true⟩ ∈ specs :=
  by simp only [specs, List.mem_cons, true_or, or_true]

theorem has_bv_lits_alloc {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bv_lits_alloc" bvLitsAllocSpec :=
  Env.Sat.has h mem_bv_lits_alloc bvLitsAllocSpec_xfree

end LeanQbe.T.Examples.Bitblast.Spec.Aig
