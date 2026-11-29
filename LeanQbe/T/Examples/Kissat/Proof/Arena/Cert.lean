/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Arena.Spec
public import LeanQbe.T.Examples.Kissat.Src.Arena
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Arena

/-!
# Segment Certificate for `Kissat.Src.Arena` (`Proof.Arena.Cert`)

Establishes `SegCert [] Src.Arena.fns Arena.Spec.specs` by delegating to `Proofs.Arena.cert`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Proof.Arena

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src.Arena

/-- Canonical segment certificate for `Kissat.Src.Arena` (`2` functions, `deps = []`). -/
theorem cert : SegCert ([] : List SpecEntry) Src.Arena.fns Spec.specs :=
  LeanQbe.T.Examples.Kissat.Proofs.Arena.cert

end LeanQbe.T.Examples.Kissat.Proof.Arena
