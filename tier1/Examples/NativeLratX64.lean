module

public import Tier1.Host.X64
public import Examples.NativeLrat
public meta import Lean
public meta import Tier1.Host.X64
public meta import Examples.NativeLrat

/-! Native x86-64 Binary LRAT showcase (`Tier1.Host.X64` + `Examples.NativeLrat`). -/

set_option autoImplicit false

namespace Examples.NativeLratX64

open Std.Internal.Sat LeanQbe.T.Examples.LratBytes LeanQbe.T.Examples.Native.LratBytes LratDemo

set_option maxHeartbeats 400000 in
emit_native_lrat_demo

end Examples.NativeLratX64
