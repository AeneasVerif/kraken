module

public import Tier1.Host
public import Tier1.Host.BvSolveX64
public import Tier1.Host.CecX64
public import Tier1.Host.AriscaCheckX64
public import Tier1.Host.AriscaWasmX64
public meta import Tier1.Host
public meta import Tier1.Host.BvSolveX64
public meta import Tier1.Host.CecX64
public meta import Tier1.Host.AriscaCheckX64
public meta import Tier1.Host.AriscaWasmX64

/-! Static Linux x86-64 `@[native_realization]` bundle for `bv_decide_qbe` (`BvSolve`, `Cec`,
`AriscaCheck`, `AriscaWasm`), activated when `WITH_ORACLE=1` / `BVDQ_WITH_ORACLE=1`. -/

set_option autoImplicit false
