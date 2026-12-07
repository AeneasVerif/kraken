/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Main
public import LeanQbe.T.Flat
public import LeanQbe.T.Examples.Cec.Bmc.Src.Module
meta import Lean
meta import LeanQbe.T.Examples.FlatMatElab
meta import LeanQbe.T.Examples.Cec.Bmc.Src.Module

/-!
# Materialized `TFlatFn` Data Leaf for `aigBmcModule` (`BmcFlat`)

Materializes the `24` C0 functions of `aigBmcModule` (`aigBmcFns`) into
exposed, noncomputable `aigBmcFlatFns` and `aigBmcFlatMod` with kernel-checked `rfl` bridges
(`aigBmcFlatMod_fns_flat_eq`, `aigBmcFlatMod_fns_eq`, `aigBmcFlatMod_eq`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Build

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Bmc.Src.Module

public section

meta section

run_cmd do
  LeanQbe.T.Examples.FlatMatElab.materializeFlatMod
    `aigBmcFlatMod `aigBmcFlatFns ``aigBmcModule aigBmcModule
    (some (Lean.mkConst ``aigBmcExterns))

end

/-- Whole-module equality between materialized `aigBmcFlatMod` and `aigBmcModule`. -/
theorem aigBmcFlatMod_eq : aigBmcFlatMod = aigBmcModule :=
  congrArg
    (fun fs => ({ fns := fs, externs := aigBmcExterns, exits := [] } : Module))
    aigBmcFlatMod_fns_eq

end

end LeanQbe.T.Examples.Cec.Build
