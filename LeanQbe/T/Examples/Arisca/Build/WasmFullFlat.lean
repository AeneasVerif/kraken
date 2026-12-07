/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Main
public import LeanQbe.T.Flat
public import LeanQbe.T.Examples.Arisca.WasmFull.Module
meta import Lean
meta import LeanQbe.T.Examples.FlatMatElab
meta import LeanQbe.T.Examples.Arisca.WasmFull.Module

/-!
# Materialized `TFlatFn` Data Leaf for `fullHostFns` (`Arisca.Build.WasmFullFlat`)

Proof-free, arch-free data leaf materializing the `2` Track-1B host wrapper C0 functions
(`arisca_full_solve_and_check_aig`, `arisca_full_solve_and_check_bytes`) of
`LeanQbe.T.Examples.Arisca.WasmFull.fullHostFns` into exposed, noncomputable (`compile := false`)
`TFlatFn` definitions (`wasmFullFlatFns` and `wasmFullFlatMod`) with kernel-checked `rfl` bridges
(`wasmFullFlatMod_fns_flat_eq`, `wasmFullFlatMod_fns_eq`, `wasmFullFlatMod_eq`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Arisca.Build

open LeanQbe.T
open LeanQbe.T.Examples.Arisca.WasmFull

public section

meta section

run_cmd do
  LeanQbe.T.Examples.FlatMatElab.materializeFlatFns
    `wasmFullFlatMod `wasmFullFlatFns fullHostFns
    (Lean.mkConst ``LeanQbe.T.Examples.Arisca.WasmFull.fullHostFns)

end

/-- Whole-module equality between materialized `wasmFullFlatMod` and `{ fns := fullHostFns }`. -/
theorem wasmFullFlatMod_eq : wasmFullFlatMod = ({ fns := fullHostFns } : Module) :=
  congrArg (fun fs => ({ fns := fs, externs := [], exits := [] } : Module))
    wasmFullFlatMod_fns_eq

end

end LeanQbe.T.Examples.Arisca.Build
