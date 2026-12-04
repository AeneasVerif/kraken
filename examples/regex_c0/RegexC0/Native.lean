module

public import RegexC0.Proc
public import QbeCompiler
public meta import Lean
public meta import RegexC0.Proc
public meta import LeanQbe.T.Native.Portable
public meta import LeanQbe.T.Native.ExecConfig
public meta import QbeCompiler

/-!
# `RegexC0.Native`: native realization of the membership checker

`qbe_realize rxUnit exports ["rx_match"]` lowers `rxm_module` through the verified backend,
checks the image and registers a native `Realization` (a no-op on non-native hosts), so that
`LeanQbe.Attest.runExec` runs `rx_match` as native code under the default policy.

Every function takes at most 6 arguments (one `RxCtx` pointer plus scalars), within the
backend's register-only calling convention (x86-64: 6, AArch64: 8).
-/

set_option autoImplicit false

namespace RegexC0

qbe_realize rxUnit exports ["rx_match"]

end RegexC0
