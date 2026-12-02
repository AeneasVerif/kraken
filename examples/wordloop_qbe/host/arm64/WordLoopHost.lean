module

public import WordLoopQbeCollatz
public import LeanQbe.T.Arm64.Native.RealizeElab
public meta import Lean
public meta import LeanQbeNative
public meta import LeanQbe.T.Arm64.Native.RealizeElab
public meta import LeanQbe.T.Native.ExecConfig
public meta import WordLoopQbeCollatz

/-! AArch64 host: compile the translated Collatz module with the verified compiler and register the
result as its native realization. -/

@[expose] public section

namespace WordLoop.Collatz

qbe_realize collatzUnitT exports ["collatz_check"]

end WordLoop.Collatz
