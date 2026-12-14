/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Core
public import LeanQbe.T.Examples.Arisca.Spec.Header

/-!
# Compatibility Re-Export Shim for `Arisca.Spec.Sem`

Re-exports `Arisca.Spec.Core` (`ArCtx`, AIG/polynomial invariants, and aligned workspace slab
predicates) and `Arisca.Spec.Header` for downstream `Claims`, `Cec`, `Quartz`, `CircuitLib`,
and `FastInterp` consumers (`0` `SlabChain` import, `0` theorems, `P-Spec = 0`).
-/
