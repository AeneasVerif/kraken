/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Main
public import LeanQbe.T.Flat
public import LeanQbe.T.Examples.Bitblast.Src.ArtSolver
meta import Lean
meta import LeanQbe.T.Examples.FlatMatElab
meta import LeanQbe.T.Examples.Bitblast.Src.ArtSolver

/-!
# Materialized `TFlatFn` Data Leaf for `ArtSolver` (`ArtFlat`)

Materializes `bvAriscaModule` (`4` certificate-opaque functions: `bv_check_miter_root`,
`bv_eval_miter_with_retry`, `bv_fill_miter_olit`, `bv_solve_bytes_arisca`) into exposed,
noncomputable `bvAriscaFlatFns` and `bvAriscaFlatMod` with kernel-checked `rfl` bridges
(`bvAriscaFlatMod_fns_flat_eq`, `bvAriscaFlatMod_fns_eq`, `bvAriscaFlatMod_eq`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Build

open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Src.ArtSolver

public section

meta section

run_cmd do
  LeanQbe.T.Examples.FlatMatElab.materializeFlatMod
    `bvAriscaFlatMod `bvAriscaFlatFns ``bvAriscaModule bvAriscaModule
    (some (Lean.mkConst ``bvAriscaExterns))

end

/-- Whole-module equality between materialized `bvAriscaFlatMod` and `bvAriscaModule`. -/
theorem bvAriscaFlatMod_eq : bvAriscaFlatMod = bvAriscaModule :=
  congrArg (fun fs => ({ fns := fs, externs := bvAriscaExterns, exits := [] } : Module))
    bvAriscaFlatMod_fns_eq

end

end LeanQbe.T.Examples.Bitblast.Build
