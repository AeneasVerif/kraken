module

public import Tier1.Host
public import LeanQbe.T.Amd64.Examples.NativeCollatz
public import LeanQbe.T.Amd64.Examples.NativeCurve25519Limbs
public import LeanQbe.T.Amd64.Examples.NativeElabAig
public import LeanQbe.T.Amd64.Examples.NativeGrindLinarith
public import LeanQbe.T.Amd64.Examples.NativeHmacHkdf
public import LeanQbe.T.Amd64.Examples.NativeLratBytes
public import LeanQbe.T.Amd64.Examples.NativeMulCut
public import LeanQbe.T.Amd64.Examples.NativeShardCover
public import LeanQbe.T.Amd64.Examples.NativeSundanceCheck
public import LeanQbe.T.Amd64.Examples.NativeWordAig
public meta import Tier1.Host
public meta import LeanQbe.T.Amd64.Examples.NativeCollatz
public meta import LeanQbe.T.Amd64.Examples.NativeCurve25519Limbs
public meta import LeanQbe.T.Amd64.Examples.NativeElabAig
public meta import LeanQbe.T.Amd64.Examples.NativeGrindLinarith
public meta import LeanQbe.T.Amd64.Examples.NativeHmacHkdf
public meta import LeanQbe.T.Amd64.Examples.NativeLratBytes
public meta import LeanQbe.T.Amd64.Examples.NativeMulCut
public meta import LeanQbe.T.Amd64.Examples.NativeShardCover
public meta import LeanQbe.T.Amd64.Examples.NativeSundanceCheck
public meta import LeanQbe.T.Amd64.Examples.NativeWordAig

/-! Static x86-64 live-hint `@[native_realization]` bundle for Tier-1 consumers.
Precomputed-oracle realizations (`Cec`, `CecFd`, `AriscaCheck`, `AriscaWasm`) live in
dedicated `Tier1.Host.{Cec,CecFd,AriscaCheck,AriscaWasm}X64` modules. -/

set_option autoImplicit false
