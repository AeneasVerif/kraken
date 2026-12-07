/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Main
public import LeanQbe.T.Flat
public import LeanQbe.T.Examples.Cec.FrontDoor.Src.Module
meta import Lean
meta import LeanQbe.T.Examples.FlatMatElab
meta import LeanQbe.T.Examples.Cec.FrontDoor.Src.Module

/-!
# Materialized `TFlatFn` Data Leaf for `cecFrontDoorPairModule` (`FrontDoorFlat`)

Materializes the `20` C0 functions of `cecFrontDoorPairModule` (`cecFrontDoorPairFns`) into
exposed, noncomputable `cecFdFlatFns` and `cecFdFlatMod` with kernel-checked `rfl` bridges
(`cecFdFlatMod_fns_flat_eq`, `cecFdFlatMod_fns_eq`, `cecFdFlatMod_eq`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Build

open LeanQbe.T
open LeanQbe.T.Examples.Cec.FrontDoor.Src.Module

public section

meta section

run_cmd do
  LeanQbe.T.Examples.FlatMatElab.materializeFlatMod
    `cecFdFlatMod `cecFdFlatFns ``cecFrontDoorPairModule cecFrontDoorPairModule
    (some (Lean.mkConst ``cecFrontDoorPairExterns))

end

/-- Whole-module equality between materialized `cecFdFlatMod` and `cecFrontDoorPairModule`. -/
theorem cecFdFlatMod_eq : cecFdFlatMod = cecFrontDoorPairModule :=
  congrArg
    (fun fs => ({ fns := fs, externs := cecFrontDoorPairExterns, exits := [] } : Module))
    cecFdFlatMod_fns_eq

end

end LeanQbe.T.Examples.Cec.Build
