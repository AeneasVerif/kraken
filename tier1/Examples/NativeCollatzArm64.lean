module

public import Tier1.Host.Arm64
public import Examples.NativeCollatz
public meta import Lean
public meta import Tier1.Host.Arm64
public meta import Examples.NativeCollatz

/-! Native AArch64 Collatz showcase (`Tier1.Host.Arm64` + `Examples.NativeCollatz`). -/

set_option autoImplicit false

namespace Examples.NativeCollatzArm64

open LeanQbe.T.Examples.Native CollatzDemo

emit_native_collatz_demo

end Examples.NativeCollatzArm64
