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

private theorem dep_cons {Γ : Env} {nm : Sym} {as bs : List Ty} {sp : Spec as bs}
    {es : List SpecEntry} (h : Γ.Sat (⟨nm, as, bs, sp, true⟩ :: es)) (hx : sp.XFree) :
    Γ.Has nm sp ∧ Γ.Sat es :=
  ⟨Env.Sat.has h List.mem_cons_self hx, fun x hx' => h x (.tail _ hx')⟩

/-- Canonical segment certificate for `Bitblast.Src.OpsDivCpop` (`9` functions, `10` externs). -/
public theorem cert :
    SegCert deps Src.OpsDivCpop.fns Spec.OpsDivCpop.specs := fun Γ hDeps hSat => by
  dsimp only [deps, opsDivCpopDeps] at hDeps
  obtain ⟨hMkAnd, hDeps⟩ := dep_cons hDeps bvMkAndSpec_xfree
  obtain ⟨hNot, hDeps⟩ := dep_cons hDeps bvAigNotSpec_xfree
  obtain ⟨hOr, hDeps⟩ := dep_cons hDeps bvAigOrSpec_xfree
  obtain ⟨hXor, hDeps⟩ := dep_cons hDeps bvAigXorSpec_xfree
  obtain ⟨hIte, hDeps⟩ := dep_cons hDeps bvAigIteSpec_xfree
  obtain ⟨hMark, hDeps⟩ := dep_cons hDeps bvLitsMarkSpec_xfree
  obtain ⟨hRel, hDeps⟩ := dep_cons hDeps bvLitsReleaseSpec_xfree
  obtain ⟨hAlloc, hDeps⟩ := dep_cons hDeps bvLitsAllocSpec_xfree
  obtain ⟨hSliceOk, hDeps⟩ := dep_cons hDeps bvSliceOkSpec_xfree
  obtain ⟨hBlastEq, _⟩ := dep_cons hDeps bvBlastEqSpec_xfree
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
