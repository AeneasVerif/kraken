module

public import Tier1.Host
public import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt
public meta import Tier1.Host
public meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt

/-! x86-64 `@[native_realization]` shim for the `CheckCoreExt` checker used by `by sundance`
(`checkCoreExtRealX64`). Importing it makes `sundance.checker auto`/`native` run the checker as
native code on x86-64 hosts. -/

set_option autoImplicit false
