/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.Core

/-!
# Shared Predicates for `Cec.Spec.Header` (`Spec.Header.Base`)

Stream advancement helpers and cone-reading postconditions shared across
`Cec.Spec.Header.*` (`0` `: Spec` contracts, `0` theorems, `P-Spec = 0`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.Header

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Spec

/-- Pure stream read from `(pos, endPtr)` backing buffer `bs` starting at `bufBase`. -/
@[expose] public def StreamReadable (bufBase pos endPtr : BitVec 64) (bs : List UInt8) : Prop :=
  bufBase.toNat ≤ pos.toNat ∧
  pos.toNat ≤ endPtr.toNat ∧
  endPtr.toNat = bufBase.toNat + bs.length

/-- Read cone indices `cone[0 .. nCone - 1]` purely from `hints` bytes at offset `off`. -/
@[expose] public def readConeOk (bs : List UInt8) (off nPi newLen nCone : Nat)
    (cone : List (BitVec 32)) : Prop :=
  nCone ≤ newLen ∧
  off + 4 * nCone ≤ bs.length ∧
  ConeBufValid nPi newLen nCone cone ∧
  ∀ i, i < nCone → cone[i]? = some (rd32At bs (off + 4 * i)).toBitVec

end LeanQbe.T.Examples.Cec.Spec.Header
