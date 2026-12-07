/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.FastInterp.IrPrepass.Core
import LeanQbeTest.T.FastInterp.IrPrepass.BigNum
import LeanQbeTest.T.FastInterp.IrPrepass.KissatPrefetch
import LeanQbeTest.T.FastInterp.IrPrepass.Axioms

/-!
# FastInterp Native IR Pre-Pass Test & Axiom Audit (`FastInterpIrPrepassTest`)

Thin aggregator importing the parallel-compiling shards under
`LeanQbeTest.T.FastInterp.IrPrepass.*`.
-/

set_option autoImplicit false
