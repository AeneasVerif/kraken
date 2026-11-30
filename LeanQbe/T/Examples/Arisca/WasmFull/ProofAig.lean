/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.Examples.Arisca.WasmFull.ProofCommon
public import LeanQbe.T.Examples.Arisca.Proofs.Module.arisca_full_solve_and_check_aig

/-! # Legacy Compatibility Shell for `Arisca.WasmFull.ProofAig` (Retired in Wave 3) -/
set_option autoImplicit false
public section
namespace LeanQbe.T.Examples.Arisca.WasmFull
open LeanQbe.T LeanQbe.T.Examples.Arisca.Spec.Header LeanQbe.T.Examples.Arisca.Spec.Driver

theorem arisca_full_solve_and_check_aig_wp (Γ : T.Env)
    (hRd32 : Γ.Has "ar_rd32" arRd32Spec)
    (hCheckAig : Γ.Has "arisca_check_aig" ariscaCheckAigSpec)
    (hWasm : Γ.Has "arisca_wasm_solve_aig" wasmSolveAigSpec) :
    ∀ xs m Q X, ariscaFullSolveAndCheckAigSpec xs m Q X →
      Func.wp Γ arisca_full_solve_and_check_aig_body xs m Q X :=
  Proofs.Module.arisca_full_solve_and_check_aig_wp Γ hRd32 hCheckAig hWasm

end LeanQbe.T.Examples.Arisca.WasmFull
end
