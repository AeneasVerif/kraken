/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Proof.Driver2Main
public import LeanQbe.T.Examples.Arisca.Proofs.Driver.arisca_check_aig
public import LeanQbe.T.Examples.Arisca.Proofs.Driver.ar_check_main
public import LeanQbe.T.Examples.Arisca.Proofs.Driver.arisca_check_bytes

/-!
# Backwards-Compatible Re-Export Shell (`Arisca.Proof.Driver2`)
-/

public section

namespace LeanQbe.T.Examples.Arisca.Proof

export LeanQbe.T.Examples.Arisca.Proofs.Driver (
  arisca_check_aig_wp ar_check_main_wp arisca_check_bytes_wp
)

end LeanQbe.T.Examples.Arisca.Proof

end