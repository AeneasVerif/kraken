/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_init_state_impl

/-!
# Specification of `kissat_init_state` (`Spec.Internal.kissat_init_state`)

Thin wrapper contract delegating to `kissatInitStateImplSpec` (`0` `Proof.*` imports,
`0` theorems).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Internal

open LeanQbe.T

/-- Small-footprint contract for `kissat_init_state(cnf_ptr, cend, hdr_addr, avail, fuel)`. -/
abbrev kissatInitStateSpec : Spec [i64, i64, i64, i64, i64] [.bool] :=
  kissatInitStateImplSpec

end LeanQbe.T.Examples.Kissat.Spec.Internal
