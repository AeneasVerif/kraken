/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Proof.Poly2ApplyPhases
public import LeanQbe.T.Examples.Arisca.Proofs.Poly.ApplyVq

/-!
# Legacy Compatibility Shell for `Arisca.Proof.Poly2ApplyVq`

Re-exports `apply_vq_loop_wp` from `Arisca.Proofs.Poly.ApplyVq`. Retired in Wave 3.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Proof

export LeanQbe.T.Examples.Arisca.Proofs.Poly (apply_vq_loop_wp)

end LeanQbe.T.Examples.Arisca.Proof

end
