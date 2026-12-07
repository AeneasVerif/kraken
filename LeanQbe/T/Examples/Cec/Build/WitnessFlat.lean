/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Main
public import LeanQbe.T.Flat
public import LeanQbe.T.Examples.Cec.Witness.Src.Module
meta import Lean
meta import LeanQbe.T.Examples.FlatMatElab
meta import LeanQbe.T.Examples.Cec.Witness.Src.Module

/-!
# Materialized `TFlatFn` Data Leaf for `aigWitnessModule` (`WitnessFlat`)

Materializes the `23` C0 functions of `aigWitnessModule` (`aigWitnessFns`, `externs := []`) into
exposed, noncomputable `aigWitFlatFns` and `aigWitFlatMod` with kernel-checked `rfl` bridges
(`aigWitFlatMod_fns_flat_eq`, `aigWitFlatMod_fns_eq`, `aigWitFlatMod_eq`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Build

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Witness.Src.Module

public section

meta section

run_cmd do
  LeanQbe.T.Examples.FlatMatElab.materializeFlatMod
    `aigWitFlatMod `aigWitFlatFns ``aigWitnessModule aigWitnessModule

end

/-- Whole-module equality between materialized `aigWitFlatMod` and `aigWitnessModule`. -/
theorem aigWitFlatMod_eq : aigWitFlatMod = aigWitnessModule :=
  congrArg
    (fun fs => ({ fns := fs, externs := [], exits := [] } : Module))
    aigWitFlatMod_fns_eq

end

end LeanQbe.T.Examples.Cec.Build
