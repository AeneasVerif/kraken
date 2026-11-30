/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Proof.Driver0Base
public import LeanQbe.T.Examples.Arisca.Proofs.Driver.ar_dcanon
public import LeanQbe.T.Examples.Arisca.Proofs.Driver.ar_ttsim

/-!
# Backwards-Compatible Re-Export Shell (`Arisca.Proof.Driver0`)

Re-exports `Driver0Base` and the remaining `2` `Proofs.Driver` WP soundness theorems
(`ar_dcanon_wp`, `ar_ttsim_wp`).
-/

public section

namespace LeanQbe.T.Examples.Arisca.Proof

export LeanQbe.T.Examples.Arisca.Proofs.Driver (ar_dcanon_wp ar_ttsim_wp)

end LeanQbe.T.Examples.Arisca.Proof

end
