/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Src.ConeSim
public import LeanQbe.T.Examples.Cec.Spec.ConeSim
public import LeanQbe.T.Examples.Cec.Spec.Header.cec_hint_u32
public import LeanQbe.T.Examples.Cec.Spec.Header.cec_subst_lit
public import LeanQbe.T.Examples.Cec.Spec.Header.cec_read_cone
public import LeanQbe.T.Examples.Cec.Spec.ConeSat.cec_clear_local
import LeanQbe.T.Examples.Cec.Proofs.ConeSim.cec_sim_cut_word
import LeanQbe.T.Examples.Cec.Proofs.ConeSim.cec_sim_map_cut_cone
import LeanQbe.T.Examples.Cec.Proofs.ConeSim.cec_sim_chunk
import LeanQbe.T.Examples.Cec.Proofs.ConeSim.cec_check_equiv_sim

/-!
# Upward-Only FrameCalc `SegCert` Hub for `Cec.Proofs.ConeSim`

Exports `specs_sigs`, `deps`, and `cert : SegCert deps cec_sim_fns Spec.ConeSim.specs`
across all `4` C0 functions in `ConeSim` (`0` `pub-section`, `0` legacy `Proof.*` imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Proofs.ConeSim

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Src.ConeSim
open LeanQbe.T.Examples.Cec.Spec.ConeSim
open LeanQbe.T.Examples.Cec.Spec.Header
open LeanQbe.T.Examples.Cec.Spec.ConeSat

/-- External callee contracts consumed by `Cec.Src.ConeSim.cec_sim_fns`. -/
@[expose] public def deps : List SpecEntry :=
  [ ⟨"cec_hint_u32", [i64], [.bool, i32], cecHintU32Spec, true⟩
  , ⟨"cec_subst_lit", [i64, i32], [i32], cecSubstLitSpec, true⟩
  , ⟨"cec_read_cone", [i64, i32], [.bool], cecReadConeSpec, true⟩
  , ⟨"cec_clear_local", [i64, i32], [], cecClearLocalSpec, true⟩ ]

public theorem specs_sigs :
    Spec.ConeSim.specs.map SpecEntry.sig = cec_sim_fns.map Fn.sig := rfl

/-- Full segment certificate for all `4` C0 functions in `Cec.Src.ConeSim`. -/
public theorem cert :
    SegCert deps cec_sim_fns Spec.ConeSim.specs := by
  intro Γ hDeps hSat
  have hClear := hDeps.has (List.mem_of_getElem? (i := 3) rfl) (by xfree)
  exact ⟨⟨⟨rfl, rfl, rfl⟩, cec_sim_cut_word_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩,
      cec_sim_map_cut_cone_wp Γ (hDeps.has (List.mem_of_getElem? (i := 0) rfl) (by xfree))
        (hDeps.has (List.mem_of_getElem? (i := 2) rfl) (by xfree)) hClear⟩,
    ⟨⟨rfl, rfl, rfl⟩,
      cec_sim_chunk_wp Γ (hSat.has (List.mem_of_getElem? (i := 0) rfl) (by xfree))⟩,
    ⟨⟨rfl, rfl, rfl⟩,
      cec_check_equiv_sim_wp Γ (hDeps.has (List.mem_of_getElem? (i := 1) rfl) (by xfree))
        (hSat.has (List.mem_of_getElem? (i := 1) rfl) (by xfree)) hClear
        (hSat.has (List.mem_of_getElem? (i := 2) rfl) (by xfree))⟩,
    trivial⟩

end LeanQbe.T.Examples.Cec.Proofs.ConeSim
