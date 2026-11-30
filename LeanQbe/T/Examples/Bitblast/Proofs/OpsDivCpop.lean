/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Src.OpsDivCpop
public import LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop
public import LeanQbe.T.Examples.Bitblast.Proofs.Lib.OpsDivCpopHelpers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop.bv_blast_ite_into
import LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop.bv_blast_ite_slice
import LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop.bv_blast_sub_with_borrow
import LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop.bv_blast_udiv_umod
import LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop.bv_blast_udiv
import LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop.bv_blast_umod
import LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop.bv_blast_add_into
import LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop.bv_blast_cpop_layer
import LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop.bv_blast_cpop

/-!
# Segment Certificate Hub for `Bitblast.Src.OpsDivCpop` (`Proofs.OpsDivCpop`)

Upward-only hub establishing `specs_sigs` and
`SegCert deps Src.OpsDivCpop.fns Spec.OpsDivCpop.specs` from the `9` per-function leaf WP
proofs under `Proofs/OpsDivCpop/*.lean`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop

open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Src.OpsDivCpop
open LeanQbe.T.Examples.Bitblast.Spec.Aig
open LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop
open LeanQbe.T.Examples.Bitblast.Proofs.Lib.OpsDivCpop

/-- Extern dependencies of `Src.OpsDivCpop` (`8` AIG + `2` `OpsCore` rows). -/
public abbrev deps : List SpecEntry := opsDivCpopDeps

/-- Signature list of `Spec.OpsDivCpop.specs` matches `Src.OpsDivCpop.fns` 1-to-1. -/
public theorem specs_sigs :
    Spec.OpsDivCpop.specs.map SpecEntry.sig = Src.OpsDivCpop.fns.map Fn.sig := rfl

/-- Canonical segment certificate for `Bitblast.Src.OpsDivCpop` (`9` functions, `10` externs). -/
public theorem cert :
    SegCert deps Src.OpsDivCpop.fns Spec.OpsDivCpop.specs := fun Γ hDeps hSat => by
  have hMkAnd : Γ.Has "bv_mk_and" bvMkAndSpec :=
    Env.Sat.has hDeps (e := ⟨"bv_mk_and", [i64, i32, i32], [i32], bvMkAndSpec, true⟩)
      (by simp [deps, opsDivCpopDeps]) bvMkAndSpec_xfree
  have hNot : Γ.Has "bv_aig_not" bvAigNotSpec :=
    Env.Sat.has hDeps (e := ⟨"bv_aig_not", [i32], [i32], bvAigNotSpec, true⟩)
      (by simp [deps, opsDivCpopDeps]) bvAigNotSpec_xfree
  have hOr : Γ.Has "bv_aig_or" bvAigOrSpec :=
    Env.Sat.has hDeps (e := ⟨"bv_aig_or", [i64, i32, i32], [i32], bvAigOrSpec, true⟩)
      (by simp [deps, opsDivCpopDeps]) bvAigOrSpec_xfree
  have hXor : Γ.Has "bv_aig_xor" bvAigXorSpec :=
    Env.Sat.has hDeps (e := ⟨"bv_aig_xor", [i64, i32, i32], [i32], bvAigXorSpec, true⟩)
      (by simp [deps, opsDivCpopDeps]) bvAigXorSpec_xfree
  have hIte : Γ.Has "bv_aig_ite" bvAigIteSpec :=
    Env.Sat.has hDeps (e := ⟨"bv_aig_ite", [i64, i32, i32, i32], [i32], bvAigIteSpec, true⟩)
      (by simp [deps, opsDivCpopDeps]) bvAigIteSpec_xfree
  have hMark : Γ.Has "bv_lits_mark" bvLitsMarkSpec :=
    Env.Sat.has hDeps (e := ⟨"bv_lits_mark", [i64], [i32], bvLitsMarkSpec, true⟩)
      (by simp [deps, opsDivCpopDeps]) bvLitsMarkSpec_xfree
  have hRel : Γ.Has "bv_lits_release" bvLitsReleaseSpec :=
    Env.Sat.has hDeps (e := ⟨"bv_lits_release", [i64, i32], [], bvLitsReleaseSpec, true⟩)
      (by simp [deps, opsDivCpopDeps]) bvLitsReleaseSpec_xfree
  have hAlloc : Γ.Has "bv_lits_alloc" bvLitsAllocSpec :=
    Env.Sat.has hDeps (e := ⟨"bv_lits_alloc", [i64, i32], [i32], bvLitsAllocSpec, true⟩)
      (by simp [deps, opsDivCpopDeps]) bvLitsAllocSpec_xfree
  have hSliceOk : Γ.Has "bv_slice_ok" bvSliceOkSpec :=
    Env.Sat.has hDeps (e := ⟨"bv_slice_ok", [i64, i32, i32], [Ty.bool], bvSliceOkSpec, true⟩)
      (by simp [deps, opsDivCpopDeps]) bvSliceOkSpec_xfree
  have hBlastEq : Γ.Has "bv_blast_eq" bvBlastEqSpec :=
    Env.Sat.has hDeps (e := ⟨"bv_blast_eq", [i64, i32, i32, i32], [i32], bvBlastEqSpec, true⟩)
      (by simp [deps, opsDivCpopDeps]) bvBlastEqSpec_xfree
  have hIteInto := Spec.OpsDivCpop.has_bv_blast_ite_into hSat
  have hSub := Spec.OpsDivCpop.has_bv_blast_sub_with_borrow hSat
  have hUdivUmod := Spec.OpsDivCpop.has_bv_blast_udiv_umod hSat
  have hAddInto := Spec.OpsDivCpop.has_bv_blast_add_into hSat
  have hCpopLayer := Spec.OpsDivCpop.has_bv_blast_cpop_layer hSat
  simp only [Src.OpsDivCpop.fns, Src.OpsDivCpop.opsDivCpopFns,
    Src.OpsDivCpop.ops_div_cpop_fns, Spec.OpsDivCpop.specs]
  refine ⟨⟨⟨rfl, rfl, rfl⟩, bv_blast_ite_into_wp Γ hSliceOk hIte⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_blast_ite_slice_wp Γ hSliceOk hMark hRel hAlloc hIteInto⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_blast_sub_with_borrow_wp Γ hSliceOk hNot hMkAnd hOr hXor⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_blast_udiv_umod_wp Γ hSliceOk hMark hAlloc hRel hBlastEq hNot hSub
      hIteInto⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_blast_udiv_wp Γ hUdivUmod⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_blast_umod_wp Γ hUdivUmod⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_blast_add_into_wp Γ hSliceOk hXor hMkAnd hOr⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_blast_cpop_layer_wp Γ hSliceOk hAddInto⟩,
    ⟨⟨rfl, rfl, rfl⟩, bv_blast_cpop_wp Γ hSliceOk hMark hAlloc hRel hCpopLayer⟩, trivial⟩

end LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop
