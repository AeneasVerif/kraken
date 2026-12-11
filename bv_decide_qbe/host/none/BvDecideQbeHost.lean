module

public import Tier1.Host.None
public meta import Tier1.Host.None

/-! Zero-ISA host realization shim for `bv_decide_qbe` (`.auto` falls back cleanly to
`.interp` via `LeanQbe.Attest.runExec`). -/

set_option autoImplicit false
