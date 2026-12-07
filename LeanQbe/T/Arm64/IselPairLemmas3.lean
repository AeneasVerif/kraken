/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.IselPairLemmas
public import LeanQbe.T.Arm64.IselPure
public import LeanQbe.T.Arm64.IselCorePure
public import LeanQbe.T.Arm64.FrameLemmas
public import LeanQbe.T.Arm64.IselShiftLemmas
public import LeanQbe.T.Arm64.IselCcmpLemmas
public import LeanQbe.T.Arm64.IselFlagHooksLemmas
public import LeanQbe.T.Arm64.IselLemmas4

/-!
# Arm64 Pairing Purity Compatibility Re-Export (`IselPairLemmas3`)

Thin compatibility barrel: `PureIns`/`PureB`/`NonPair` live in `Arm64.IselPure`, and each
subsystem's `PureB`/`NonPair` proofs are co-located in its own `*Lemmas.lean`.
-/

set_option autoImplicit false
