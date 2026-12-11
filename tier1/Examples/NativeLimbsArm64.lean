module

public import Tier1.Host.Arm64
public import Examples.NativeLimbs
public meta import Lean
public meta import Tier1.Host.Arm64
public meta import Examples.NativeLimbs

/-! Native AArch64 Curve25519 limb arithmetic showcase (`Tier1.Host.Arm64` + `Examples.NativeLimbs`). -/

set_option autoImplicit false

namespace Examples.NativeLimbsArm64

open LeanQbe.T.Examples.Bignum LeanQbe.T.Examples.Native.Curve25519Limbs LimbsDemo

emit_native_limbs_demo

end Examples.NativeLimbsArm64
