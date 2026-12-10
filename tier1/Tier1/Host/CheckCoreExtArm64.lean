module

public import Tier1.Host
public import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt
public meta import Tier1.Host
public meta import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt

/-! AArch64 `@[native_realization]` shim for the `CheckCoreExt` checker used by `by sundance`
(`checkCoreExtRealArm64`). Importing it makes `sundance.checker auto`/`native` run the checker as
native code on AArch64 hosts. -/

set_option autoImplicit false
