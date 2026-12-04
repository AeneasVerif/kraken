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
  have hHint : Γ.Has "cec_hint_u32" cecHintU32Spec :=
    Env.Sat.has hDeps (e := ⟨"cec_hint_u32", [i64], [.bool, i32], cecHintU32Spec, true⟩)
      (by simp [deps]) (fun _ _ _ _ _ h => h)
  have hSubstLit : Γ.Has "cec_subst_lit" cecSubstLitSpec :=
    Env.Sat.has hDeps (e := ⟨"cec_subst_lit", [i64, i32], [i32], cecSubstLitSpec, true⟩)
      (by simp [deps]) (fun _ _ _ _ _ h => h)
  have hReadCone : Γ.Has "cec_read_cone" cecReadConeSpec :=
    Env.Sat.has hDeps (e := ⟨"cec_read_cone", [i64, i32], [.bool], cecReadConeSpec, true⟩)
      (by simp [deps]) (fun _ _ _ _ _ h => h)
  have hClear : Γ.Has "cec_clear_local" cecClearLocalSpec :=
    Env.Sat.has hDeps (e := ⟨"cec_clear_local", [i64, i32], [], cecClearLocalSpec, true⟩)
      (by simp [deps]) (fun _ _ _ _ _ h => h)
  have hCutWord : Γ.Has "cec_sim_cut_word" cecSimCutWordSpec :=
    Env.Sat.has hSat (e := ⟨"cec_sim_cut_word", [i32, i32], [i64], cecSimCutWordSpec, true⟩)
      (by simp [Spec.ConeSim.specs]) (fun _ _ _ _ _ h => h)
  have hMap : Γ.Has "cec_sim_map_cut_cone" cecSimMapCutConeSpec :=
    Env.Sat.has hSat
      (e := ⟨"cec_sim_map_cut_cone", [i64, i32, i32], [.bool, i32], cecSimMapCutConeSpec, true⟩)
      (by simp [Spec.ConeSim.specs]) (fun _ _ _ _ _ h => h)
  have hChunk : Γ.Has "cec_sim_chunk" cecSimChunkSpec :=
    Env.Sat.has hSat
      (e := ⟨"cec_sim_chunk", [i64, i32, i32, i32, i32, i32], [.bool], cecSimChunkSpec, true⟩)
      (by simp [Spec.ConeSim.specs]) (fun _ _ _ _ _ h => h)
  exact ⟨⟨⟨rfl, rfl, rfl⟩, cec_sim_cut_word_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, cec_sim_map_cut_cone_wp Γ hHint hReadCone hClear⟩,
    ⟨⟨rfl, rfl, rfl⟩, cec_sim_chunk_wp Γ hCutWord⟩,
    ⟨⟨rfl, rfl, rfl⟩, cec_check_equiv_sim_wp Γ hSubstLit hMap hClear hChunk⟩,
    trivial⟩

end LeanQbe.T.Examples.Cec.Proofs.ConeSim
