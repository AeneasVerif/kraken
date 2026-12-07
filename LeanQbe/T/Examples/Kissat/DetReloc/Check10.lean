/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.DetReloc.Check10Base
public import LeanQbe.T.Examples.Kissat.DetReloc.Check10S0
public import LeanQbe.T.Examples.Kissat.DetReloc.Check10S1

/-!
# Kissat Phase Relocation Check Shard 10 (`Kissat.DetReloc.Check10`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.DetReloc

open LeanQbe.T

public theorem shard10_relocChecked :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard10Hints shard10Fns = true :=
  fnsRelocChecked_append
    (fnsRelocChecked_append s10_forward
      (fnsRelocChecked_parts2 s10_gates_0 s10_gates_1))
    (fnsRelocChecked_parts6 s10_def_0 s10_def_1 s10_def_2 s10_def_3 s10_def_4 s10_def_5)

end LeanQbe.T.Examples.Kissat.DetReloc
