module

public import Tier1.Host
public import Tier1.Host.BvSolveArm64
public import Tier1.Host.CecArm64
public import Tier1.Host.AriscaCheckArm64
public meta import Tier1.Host
public meta import Tier1.Host.BvSolveArm64
public meta import Tier1.Host.CecArm64
public meta import Tier1.Host.AriscaCheckArm64

/-! Static Linux AArch64 `@[native_realization]` bundle for `bv_decide_qbe` (`BvSolve`, `Cec`,
`AriscaCheck`), activated when `WITH_ORACLE=1` / `BVDQ_WITH_ORACLE=1`. -/

set_option autoImplicit false
