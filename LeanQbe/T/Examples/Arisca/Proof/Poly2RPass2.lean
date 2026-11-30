/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Proof.Poly2RBase
public import LeanQbe.T.Examples.Arisca.Proofs.Poly.RPass2

/-!
# Legacy Compatibility Shell for `Arisca.Proof.Poly2RPass2`

Re-exports `Arisca.Proofs.Poly.RPass2`. Retired in Wave 3.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Proof

export LeanQbe.T.Examples.Arisca.Proofs.Poly (buildR_pass2_wp)

end LeanQbe.T.Examples.Arisca.Proof

end
