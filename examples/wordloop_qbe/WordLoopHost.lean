module

public import WordLoopQbeCollatz
public import QbeCompiler
public meta import Lean
public meta import WordLoopQbeCollatz
public meta import LeanQbe.T.Native.Portable
public meta import LeanQbe.T.Native.ExecConfig
public meta import QbeCompiler

/-! Compile the translated Collatz module for the build host via `QbeCompiler` (`qbe_realize`
registers the native realization on Linux x86-64/AArch64 and is a no-op on `host/none`). -/

set_option autoImplicit false

@[expose] public section

namespace WordLoop.Collatz

qbe_realize collatzUnitT exports ["collatz_check"]

end WordLoop.Collatz
