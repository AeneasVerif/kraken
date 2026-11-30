/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Proof.Poly0Base
public import LeanQbe.T.Examples.Arisca.Proofs.Poly.Basic
public import LeanQbe.T.Examples.Arisca.Proofs.Poly.ar_munion
public import LeanQbe.T.Examples.Arisca.Proofs.Poly.ar_compact

/-! ## Arisca Poly0 Compatibility Shell -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Arisca.Proof

public section

export LeanQbe.T.Examples.Arisca.Proofs.Poly
  (u32PadTail arrayPad_u32_unfold bv32_lt2_cases tMem_focus_eq ar_munion_wp ar_compact_wp)

end

end LeanQbe.T.Examples.Arisca.Proof
