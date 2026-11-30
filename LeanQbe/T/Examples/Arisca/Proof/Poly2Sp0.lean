/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Proof.Poly2Sp0Base
public import LeanQbe.T.Examples.Arisca.Proofs.Poly.ar_build_sp0

/-!
# Legacy Compatibility Shell (`Arisca.Proof.Poly2Sp0`)

Re-exports FrameCalc WP proof `ar_build_sp0_wp` from `Arisca.Proofs.Poly.ar_build_sp0`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Proof

export LeanQbe.T.Examples.Arisca.Proofs.Poly (ar_build_sp0_wp)

end LeanQbe.T.Examples.Arisca.Proof

end
