/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.IselPairLemmas3
public import LeanQbe.T.Arm64.IselNarrowLemmas

/-!
# Arm64 Pairing Purity Compatibility Re-Export (`IselPairLemmas4`)

Thin compatibility barrel: `armLeaArith*`, `armCmpMem*`, and `armOp*` `PureIns`/`PureB` proofs
now live in `IselLemmas{2,30,31,3}`, `IselNarrowLemmas`, and `IselLemmas4`.
-/

set_option autoImplicit false
