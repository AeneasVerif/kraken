/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Proof.ParseBase
public import LeanQbe.T.Examples.Arisca.Proofs.Parse.ar_parse_aig

/-!
# Legacy Compatibility Shell for `Arisca.Proof.ParseMid`

Re-exports `ar_parse_aig_wp` from `Arisca.Proofs.Parse.ar_parse_aig`. Retired in Wave 3.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Proof

export LeanQbe.T.Examples.Arisca.Proofs.Parse (ar_parse_aig_wp)

end LeanQbe.T.Examples.Arisca.Proof

end
