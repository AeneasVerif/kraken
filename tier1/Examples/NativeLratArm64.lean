module

public import Tier1.Host.Arm64
public import Examples.NativeLrat
public meta import Lean
public meta import Tier1.Host.Arm64
public meta import Examples.NativeLrat

/-! Native AArch64 Binary LRAT showcase (`Tier1.Host.Arm64` + `Examples.NativeLrat`). -/

set_option autoImplicit false

namespace Examples.NativeLratArm64

open Std.Internal.Sat LeanQbe.T.Examples.LratBytes LeanQbe.T.Examples.Native.LratBytes LratDemo

emit_native_lrat_demo

end Examples.NativeLratArm64
