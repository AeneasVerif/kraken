module

public import Tier1.Host
public import Tier1.Host.BvSolveArm64
public meta import Tier1.Host
public meta import Tier1.Host.BvSolveArm64

/-! Static Linux AArch64 `@[native_realization]` shim for default `bv_decide_qbe`
(`NativeBvSolve`, `bv_solve_bytes_buf`). -/

set_option autoImplicit false
