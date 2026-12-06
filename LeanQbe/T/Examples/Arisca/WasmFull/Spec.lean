/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Wasm.Contract
public import LeanQbe.T.Examples.Arisca.Proofs.Full
public import LeanQbe.T.Examples.Arisca.Spec.Module

/-!
# Legacy Compatibility Shell for `Arisca.WasmFull.Spec`

Re-exports `arAigDescMem`, `arBytesDescMem`, `wasmSolveAigSpec`,
`ariscaFullSolveAndCheckAigSpec`, and `ariscaFullSolveAndCheckBytesSpec` from
`Arisca.Spec.Module` / `Arisca.Spec.Lib.WasmGuest`, and retains `fullSpecTable` / `fullEnv`.
Retired in Wave 3 (`A12`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Arisca.WasmFull

open LeanQbe.T LeanQbe.T.Examples.Arisca.Proofs.Full

public section

export LeanQbe.T.Examples.Arisca.Spec.Lib (wasmSolveAigSpec)

export LeanQbe.T.Examples.Arisca.Spec.Module
  (arAigDescMem arBytesDescMem ariscaFullSolveAndCheckAigSpec ariscaFullSolveAndCheckBytesSpec)

/-- Closed `48`-row specification table (`45` ARiSCA fns + `2` Track-1B wrappers + `1` extern). -/
@[expose] def fullSpecTable : List SpecEntry :=
  ariscaSpecTable ++
  [ ⟨"arisca_full_solve_and_check_aig", [i64, i64, i64, i64, i64, i64], [i64],
      ariscaFullSolveAndCheckAigSpec, true⟩
  , ⟨"arisca_full_solve_and_check_bytes", [i64, i64, i64, i64, i64], [i64],
      ariscaFullSolveAndCheckBytesSpec, true⟩
  , ⟨"arisca_wasm_solve_aig", [i64, i64, i32, i32, i32], [i32, i64, i32],
      wasmSolveAigSpec, true⟩ ]

/-- Closed canonical `Env` for `hostAriscaFullMod`. -/
@[expose] def fullEnv : T.Env := T.Env.ofTable fullSpecTable

end

end LeanQbe.T.Examples.Arisca.WasmFull
