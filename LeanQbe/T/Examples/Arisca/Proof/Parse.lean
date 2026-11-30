/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Proof.ParseBase
public import LeanQbe.T.Examples.Arisca.Proof.ParseMid
public import LeanQbe.T.Examples.Arisca.Proofs.Parse.ar_parse_art_header_and_tables

/-!
# Legacy Compatibility Shell for `Arisca.Proof.Parse`

Re-exports `ar_parse_art_header_and_tables_wp` from
`Arisca.Proofs.Parse.ar_parse_art_header_and_tables`. Retired in Wave 3.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Proof

export LeanQbe.T.Examples.Arisca.Proofs.Parse (ar_parse_art_header_and_tables_wp)

end LeanQbe.T.Examples.Arisca.Proof

end
