/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.DetReloc.Check03Base
public import LeanQbe.T.Examples.Kissat.DetReloc.Check03S0
public import LeanQbe.T.Examples.Kissat.DetReloc.Check03S1

/-!
# Kissat Phase Relocation Check Shard 03 (`Kissat.DetReloc.Check03`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.DetReloc

open LeanQbe.T

public theorem shard03_relocChecked :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard03Hints shard03Fns = true :=
  fnsRelocChecked_append
    (fnsRelocChecked_append
      (fnsRelocChecked_append
        (fnsRelocChecked_append
          (fnsRelocChecked_parts2 s03_prop_0 s03_prop_1) s03_parse)
        (fnsRelocChecked_parts2 s03_collect_0 s03_collect_1))
      (fnsRelocChecked_parts2 s03_compact_0 s03_compact_1))
    s03_reduce

end LeanQbe.T.Examples.Kissat.DetReloc
