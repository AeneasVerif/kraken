/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.FastInterp.SlotAlloc.Core
import LeanQbeTest.T.FastInterp.SlotAlloc.Kissat
import LeanQbeTest.T.FastInterp.SlotAlloc.Axioms

/-!
# FastInterp Bytecode Slot Allocation Test & Axiom Audit (`FastInterpSlotAllocTest`)

Thin aggregator importing the parallel-compiling shards under
`LeanQbeTest.T.FastInterp.SlotAlloc.*`.
-/

set_option autoImplicit false
