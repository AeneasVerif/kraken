/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.DetReloc.Check05Base
public import LeanQbe.T.Examples.Kissat.DetReloc.Check05S0
public import LeanQbe.T.Examples.Kissat.DetReloc.Check05S1

/-!
# Kissat Phase Relocation Check Shard 05 (`Kissat.DetReloc.Check05`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.DetReloc

open LeanQbe.T

public theorem shard05_relocChecked :
    fnsRelocChecked kissatRelocCfg kissatPhaseTbl shard05Hints shard05Fns = true :=
  fnsRelocChecked_append
    (fnsRelocChecked_append
      (fnsRelocChecked_append
        (fnsRelocChecked_append
          (fnsRelocChecked_append s05_extend s05_lucky)
          (fnsRelocChecked_parts4 s05_vivify_0 s05_vivify_1 s05_vivify_2 s05_vivify_3))
        s05_backbone)
      s05_transitive)
    s05_substitute

end LeanQbe.T.Examples.Kissat.DetReloc
