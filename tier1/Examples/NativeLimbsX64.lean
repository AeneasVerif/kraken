module

public import Tier1.Host.X64
public import Examples.NativeLimbs
public meta import Lean
public meta import Tier1.Host.X64
public meta import Examples.NativeLimbs

/-! Native x86-64 Curve25519 limb arithmetic showcase (`Tier1.Host.X64` + `Examples.NativeLimbs`). -/

set_option autoImplicit false

namespace Examples.NativeLimbsX64

open LeanQbe.T.Examples.Bignum LeanQbe.T.Examples.Native.Curve25519Limbs LimbsDemo

set_option maxHeartbeats 400000 in
emit_native_limbs_demo

end Examples.NativeLimbsX64
