/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Ctx
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Shared Header Pure Definitions (`Arisca.Spec.Header.Base`)

Pure word-decoding and `128`-bit modular coefficient definitions (`u32LE`, `wordAt`, `maskVal64`,
`MasksOk`, `coeff128`) shared across `Spec.Header.*` and `Spec.Sem`.
Zero `: Spec` contracts, zero `Src.*` imports, zero `Proof.*` imports.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Spec.Header

/-- Little-endian 32-bit unsigned value of `4` bytes. -/
@[expose] def u32LE (b0 b1 b2 b3 : UInt8) : Nat :=
  b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat

/-- Little-endian `u32` word `idx` of byte list `bs`. -/
@[expose] def wordAt (bs : List UInt8) (idx : Nat) : Nat :=
  u32LE (bs.getD (4 * idx) 0) (bs.getD (4 * idx + 1) 0)
    (bs.getD (4 * idx + 2) 0) (bs.getD (4 * idx + 3) 0)

/-- Low `k` bits set in a `64`-bit word (`min k 64` ones). -/
@[expose] def maskVal64 (k : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (2 ^ min k 64 - 1)

/-- Canonical `mlo`/`mhi` bitmasks matching `1 ≤ n_out ≤ 128`. -/
@[expose] def MasksOk (n_out : Nat) (mlo mhi : BitVec 64) : Prop :=
  1 ≤ n_out ∧ n_out ≤ 128 ∧ mlo = maskVal64 n_out ∧ mhi = maskVal64 (n_out - 64)

/-- `(lo, hi)` interpreted modulo `2 ^ n_out` as `BitVec n_out`. -/
@[expose] def coeff128 (n_out : Nat) (lo hi : BitVec 64) : BitVec n_out :=
  BitVec.ofNat n_out (lo.toNat + 2 ^ 64 * hi.toNat)

end LeanQbe.T.Examples.Arisca.Spec.Header

end
