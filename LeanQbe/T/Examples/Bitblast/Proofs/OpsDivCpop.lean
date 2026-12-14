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
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.TacticsPrelude

/-!
# Segment Certificate Hub for `Bitblast.Src.OpsDivCpop` (`Proofs.OpsDivCpop`)

Upward-only hub establishing `Spec.OpsDivCpop.{specs_nodup,specs_noExit,specs_xfree}`, `specs_sigs`,
and `SegCert deps Src.OpsDivCpop.fns Spec.OpsDivCpop.specs` from the `9` per-function leaf WP
proofs under `Proofs/OpsDivCpop/*.lean`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop

open LeanQbe.T

public theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

public theorem specs_noExit : specs.all SpecEntry.noExit = true := rfl

public theorem specs_xfree : ∀ e ∈ specs, Spec.XFree e.spec := by
  intro e he
  simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact fun _ _ _ _ _ h => h

public theorem own_has {Γ : Env} (hOwn : Γ.Sat specs) (i : Nat)
    {e : SpecEntry} (he : specs[i]? = some e) : Γ.Has e.name e.spec :=
  Env.Sat.has hOwn (List.mem_of_getElem? he) (specs_xfree e (List.mem_of_getElem? he))

end LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop

namespace LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop

open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Src.OpsDivCpop
open LeanQbe.T.Examples.Bitblast.Spec.Aig
open LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop
open LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Proofs.Lib.OpsDivCpop

/-- Extern dependencies of `Src.OpsDivCpop` (`8` AIG + `2` `OpsCore` rows). -/
public abbrev deps : List SpecEntry := opsDivCpopDeps

/-- Signature list of `Spec.OpsDivCpop.specs` matches `Src.OpsDivCpop.fns` 1-to-1. -/
public theorem specs_sigs :
    Spec.OpsDivCpop.specs.map SpecEntry.sig = Src.OpsDivCpop.fns.map Fn.sig := rfl

/-- Canonical segment certificate for `Bitblast.Src.OpsDivCpop` (`9` functions, `10` externs). -/
public theorem cert :
    SegCert deps Src.OpsDivCpop.fns Spec.OpsDivCpop.specs := fun Γ hDeps hSat => by
  dsimp only [deps, opsDivCpopDeps] at hDeps
  obtain ⟨hMkAnd, hDeps⟩ := dep_cons hDeps (fun _ _ _ _ _ h => h)
  obtain ⟨hNot, hDeps⟩ := dep_cons hDeps (fun _ _ _ _ _ h => h)
  obtain ⟨hOr, hDeps⟩ := dep_cons hDeps (fun _ _ _ _ _ h => h)
  obtain ⟨hXor, hDeps⟩ := dep_cons hDeps (fun _ _ _ _ _ h => h)
  obtain ⟨hIte, hDeps⟩ := dep_cons hDeps (fun _ _ _ _ _ h => h)
  obtain ⟨hMark, hDeps⟩ := dep_cons hDeps (fun _ _ _ _ _ h => h)
  obtain ⟨hRel, hDeps⟩ := dep_cons hDeps (fun _ _ _ _ _ h => h)
  obtain ⟨hAlloc, hDeps⟩ := dep_cons hDeps (fun _ _ _ _ _ h => h)
  obtain ⟨hSliceOk, hDeps⟩ := dep_cons hDeps (fun _ _ _ _ _ h => h)
  obtain ⟨hBlastEq, _⟩ := dep_cons hDeps (fun _ _ _ _ _ h => h)
  have hIteInto := own_has hSat 0 rfl
  have hSub := own_has hSat 2 rfl
  have hUdivUmod := own_has hSat 3 rfl
  have hAddInto := own_has hSat 6 rfl
  have hCpopLayer := own_has hSat 7 rfl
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
