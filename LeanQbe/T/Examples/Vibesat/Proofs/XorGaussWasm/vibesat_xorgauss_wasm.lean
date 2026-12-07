/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vibesat_xorgauss_wasm
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vibesat_xorgauss_wasm_fuel
public import LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
public import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude

/-!
# FrameCalc WP Soundness Proof for `vibesat_xorgauss_wasm`
(`Proofs.XorGaussWasm.vibesat_xorgauss_wasm`)

Verifies `Part2.vibesat_xorgauss_wasm_body` against `Spec.XorGaussWasm.vibesatXorgaussWasmSpec`
by delegating to `vibesatXorgaussWasmFuelSpec` with default fuel `200000000#64`
(`set_option framecalc.check true`, zero `Proof.*` imports, zero hub imports).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
open LeanQbe.T.Examples.Vibesat.Src

/-- WP soundness proof for `vibesat_xorgauss_wasm` against `vibesatXorgaussWasmSpec`. -/
public theorem vibesat_xorgauss_wasm_wp (Γ : Env)
    (hFuel : Γ.Has "vibesat_xorgauss_wasm_fuel" vibesatXorgaussWasmFuelSpec) :
    ∀ xs m Q X, vibesatXorgaussWasmSpec xs m Q X →
      Func.wp Γ XorGaussWasm.Part2.vibesat_xorgauss_wasm_body xs m Q X := by
  rintro ⟨hp, vmCtx, ⟨⟩⟩ m Q X hPre
  obtain ⟨F0, h, ext, vs, memBase, memLen, memCap, R,
    hvm, hm6, hb, hl, hsp, hcl, hMem, hk⟩ := hPre
  unfold Func.wp XorGaussWasm.Part2.vibesat_xorgauss_wasm_body
  refine wp_call_of_spec _ _ (hFuel (hp, vmCtx, 200000000#64, ()) m Q X
    ⟨F0, h, ext, vs, memBase, memLen, memCap, R,
      hvm, (by decide), hm6, hb, hl, hsp, hcl, hMem, ?_⟩)
  intro r h' ext' vs' memLen' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  sym =>
    fsteps_nogrp
    ftactic => exact hk r h' ext' vs' memLen' m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12

end LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm
