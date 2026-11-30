/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Src.Poly
public import LeanQbe.T.Examples.Arisca.Proof.Poly0
public import LeanQbe.T.Examples.Arisca.Proof.Poly1Base
public import LeanQbe.T.Examples.Arisca.Spec.Poly
public import LeanQbe.T.Examples.Arisca.Proofs.Lib.Poly

/-!
# Legacy Compatibility Shell for `Arisca.Proof.Poly2Spec`

Re-exports `Poly2` specifications from `Arisca.Spec.Poly` and `arMvanish_forall_of_spec` from
`Arisca.Proofs.Lib.Poly`. Retired in Wave 3 (`A12`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Proof

export LeanQbe.T.Examples.Arisca.Spec.Poly
  (addQSyms arAddQSpec arBuildSp0Spec arLoadRuleSpec arStoreRuleSpec arApplySpec arBuildRSpec)

export LeanQbe.T.Examples.Arisca.Proofs.Lib (arMvanish_forall_of_spec)

end LeanQbe.T.Examples.Arisca.Proof

end
