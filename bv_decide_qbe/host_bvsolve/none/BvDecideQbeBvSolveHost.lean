module

public import Tier1.Host.None
public meta import Tier1.Host.None

/-! Zero-ISA host realization shim for default `bv_decide_qbe` (`.auto` falls back cleanly to
verified `.interp` via `BvDecideQbe.BvSolveInterp`). -/

set_option autoImplicit false
