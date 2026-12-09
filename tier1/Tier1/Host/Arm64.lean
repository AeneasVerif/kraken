module

public import Tier1.Host
public import LeanQbe.T.Arm64.Examples.NativeCollatz
public import LeanQbe.T.Arm64.Examples.NativeCurve25519Limbs
public import LeanQbe.T.Arm64.Examples.NativeLratBytes
public import LeanQbe.T.Arm64.Examples.NativeSundanceCheck
public meta import Tier1.Host
public meta import LeanQbe.T.Arm64.Examples.NativeCollatz
public meta import LeanQbe.T.Arm64.Examples.NativeCurve25519Limbs
public meta import LeanQbe.T.Arm64.Examples.NativeLratBytes
public meta import LeanQbe.T.Arm64.Examples.NativeSundanceCheck

/-! Static AArch64 live-hint `@[native_realization]` bundle for Tier-1 consumers.
Precomputed-oracle realizations (`Cec`, `CecFd`, `AriscaCheck`) live in dedicated
`Tier1.Host.{Cec,CecFd,AriscaCheck}Arm64` modules. -/

set_option autoImplicit false
