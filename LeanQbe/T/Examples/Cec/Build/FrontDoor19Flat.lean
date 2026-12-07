/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Main
public import LeanQbe.T.Flat
public import LeanQbe.T.Examples.Cec.FrontDoor19.Src.Module
meta import Lean
meta import LeanQbe.T.Examples.FlatMatElab
meta import LeanQbe.T.Examples.Cec.FrontDoor19.Src.Module

/-!
# Materialized `TFlatFn` Data Leaf for `cecFd19PairModule` (`FrontDoor19Flat`)

Materializes the `28` C0 functions of `cecFd19PairModule` (`cecFd19PairFns`) into
exposed, noncomputable `cecFd19FlatFns` and `cecFd19FlatMod` with kernel-checked `rfl` bridges
(`cecFd19FlatMod_fns_flat_eq`, `cecFd19FlatMod_fns_eq`, `cecFd19FlatMod_eq`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Build

open LeanQbe.T
open LeanQbe.T.Examples.Cec.FrontDoor19.Src.Module

public section

meta section

run_cmd do
  LeanQbe.T.Examples.FlatMatElab.materializeFlatMod
    `cecFd19FlatMod `cecFd19FlatFns ``cecFd19PairModule cecFd19PairModule
    (some (Lean.mkConst ``cecFd19PairExterns))

end

/-- Whole-module equality between materialized `cecFd19FlatMod` and `cecFd19PairModule`. -/
theorem cecFd19FlatMod_eq : cecFd19FlatMod = cecFd19PairModule :=
  congrArg
    (fun fs => ({ fns := fs, externs := cecFd19PairExterns, exits := [] } : Module))
    cecFd19FlatMod_fns_eq

end

end LeanQbe.T.Examples.Cec.Build
