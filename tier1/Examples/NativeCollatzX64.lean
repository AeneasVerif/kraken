module

public import Tier1.Host.X64
public import Examples.NativeCollatz
public meta import Lean
public meta import Tier1.Host.X64
public meta import Examples.NativeCollatz

/-! Native x86-64 Collatz showcase (`Tier1.Host.X64` + `Examples.NativeCollatz`). -/

set_option autoImplicit false

namespace Examples.NativeCollatzX64

open LeanQbe.T.Examples.Native CollatzDemo

set_option maxHeartbeats 400000 in
emit_native_collatz_demo

end Examples.NativeCollatzX64
