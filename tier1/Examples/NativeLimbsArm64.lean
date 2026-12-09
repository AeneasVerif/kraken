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

public section

public theorem curve25519_mul4x4_255_193_attested :
    (2 ^ 255 - 19) * (2 ^ 192 + 2) =
      (2 ^ 255 - 19) * 2 ^ 192 + 2 * (2 ^ 255 - 19) := by
  native_mul4x4

public theorem curve25519_mul4x4_255_65_attested :
    (2 ^ 255 - 19) * (2 ^ 64 + 3) =
  1067993517960455041371198986940750350436708738691358246753425780909570708949156162885950256447431
    := by
  native_mul4x4

public theorem curve25519_addMod25519_wrap_attested :
    addMod25519Op (p25519 - 1) 20 = 19 := by
  native_add25519

public theorem curve25519_subMod25519_borrow_attested :
    subMod25519Op 5 25 =
      57896044618658097711785492504343953926634992332820282019728792003956564819929 := by
  native_sub25519

public theorem curve25519_mul4x4_scalar_attested :
    (2 ^ 62 - 1) * 2 = 9223372036854775806 := by
  native_mul4x4

public theorem curve25519_wrong_mul_rejected : True := by
  fail_if_success
    have : (2 ^ 255 - 19) * 3 = 1 := by
      native_mul4x4
  trivial

public theorem curve25519_noncanonical_rejected : True := by
  fail_if_success
    have : addMod25519Op p25519 1 = 1 := by
      native_add25519
  trivial

end

run_meta do
  auditLimbsDemo
    [``curve25519_mul4x4_255_193_attested, ``curve25519_mul4x4_255_65_attested,
     ``curve25519_addMod25519_wrap_attested, ``curve25519_subMod25519_borrow_attested,
     ``curve25519_mul4x4_scalar_attested]
    [``curve25519_wrong_mul_rejected, ``curve25519_noncanonical_rejected]

#print axioms curve25519_mul4x4_255_193_attested
#print axioms curve25519_mul4x4_255_65_attested
#print axioms curve25519_addMod25519_wrap_attested
#print axioms curve25519_subMod25519_borrow_attested
#print axioms curve25519_mul4x4_scalar_attested
#print axioms curve25519_wrong_mul_rejected
#print axioms curve25519_noncanonical_rejected

end Examples.NativeLimbsArm64
