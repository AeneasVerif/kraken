/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.DetReloc.Check08Base
public import LeanQbe.T.Examples.Kissat.DetReloc.Check08S0
public import LeanQbe.T.Examples.Kissat.DetReloc.Check08S1

/-!
# Kissat Phase Relocation Check Shard 08 (`Kissat.DetReloc.Check08`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.DetReloc

open LeanQbe.T

public theorem shard08_relocChecked :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard08Hints shard08Fns = true :=
  fnsRelocChecked_of_sliceParts 10 (by decide) fun i hi => by
    match i, hi with
    | 0, _ => exact s08_0
    | 1, _ => exact s08_1
    | 2, _ => exact s08_2
    | 3, _ => exact s08_3
    | 4, _ => exact s08_4
    | 5, _ => exact s08_5
    | 6, _ => exact s08_6
    | 7, _ => exact s08_7
    | 8, _ => exact s08_8
    | 9, _ => exact s08_9

end LeanQbe.T.Examples.Kissat.DetReloc
