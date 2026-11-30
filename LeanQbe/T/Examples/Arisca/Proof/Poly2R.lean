/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Proof.Poly2RSort
public import LeanQbe.T.Examples.Arisca.Proofs.Poly.ar_build_R

/-!
# Legacy Compatibility Shell for `Arisca.Proof.Poly2R`

Re-exports `Arisca.Proofs.Poly.ar_build_R`. Retired in Wave 3.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Proof

export LeanQbe.T.Examples.Arisca.Proofs.Poly (buildR_pass1_wp ar_build_R_wp)

end LeanQbe.T.Examples.Arisca.Proof

end
