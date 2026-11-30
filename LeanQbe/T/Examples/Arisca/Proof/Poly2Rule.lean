/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Proof.Poly2Base
public import LeanQbe.T.Examples.Arisca.Proofs.Poly.ar_store_rule

/-!
# Legacy Compatibility Shell (`Arisca.Proof.Poly2Rule`)

Re-exports FrameCalc WP proof `ar_store_rule_wp` from `Arisca.Proofs.Poly.ar_store_rule`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Proof

export LeanQbe.T.Examples.Arisca.Proofs.Poly (ar_store_rule_wp)

end LeanQbe.T.Examples.Arisca.Proof

end
