/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Lib.WasmGuest
public import LeanQbe.T.Examples.Arisca.Spec.Module.Base
public import LeanQbe.T.Examples.Arisca.Spec.Module.arisca_full_solve_and_check_aig
public import LeanQbe.T.Examples.Arisca.Spec.Module.arisca_full_solve_and_check_bytes
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `Module` (`Arisca.Spec.Module`)

Re-exports all `2` per-function `Module` contracts and defines `specs` and `externSpecs`
(`0` theorems, `0` `Src.*` imports, `0` `Proof.*` imports, `0` `: Spec` contracts in hub).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Spec.Module

open LeanQbe.T
open LeanQbe.T.Examples.Arisca.Spec.Lib

/-- Canonical `2`-row `SpecEntry` table matching `Module` functions 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"arisca_full_solve_and_check_aig", [i64, i64, i64, i64, i64, i64], [i64],
      ariscaFullSolveAndCheckAigSpec, true⟩
  , ⟨"arisca_full_solve_and_check_bytes", [i64, i64, i64, i64, i64], [i64],
      ariscaFullSolveAndCheckBytesSpec, true⟩ ]

/-- External Wasm guest specification row (`arisca_wasm_solve_aig`). -/
@[expose] def externSpecs : List SpecEntry :=
  [ ⟨"arisca_wasm_solve_aig", [i64, i64, i32, i32, i32], [i32, i64, i32],
      wasmSolveAigSpec, true⟩ ]

end LeanQbe.T.Examples.Arisca.Spec.Module

end
