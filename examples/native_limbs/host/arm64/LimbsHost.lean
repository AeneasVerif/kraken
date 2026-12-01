module

public import LeanQbe.T.Arm64.Examples.NativeCurve25519Limbs
meta import LeanQbe.T.Arm64.Examples.NativeCurve25519Limbs

set_option autoImplicit false

namespace LimbsDemo

/-- Host-architecture closed realization of `curve25519Unit` (AArch64). -/
@[expose] public noncomputable def hostCurve25519Real :
    LeanQbe.T.Native.Realization LeanQbe.T.Arm64.Native.pinnedSem
      LeanQbe.T.Examples.Native.Curve25519Limbs.curve25519Unit :=
  LeanQbe.T.Arm64.Examples.NativeCurve25519Limbs.curve25519Real

end LimbsDemo
