/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Arena.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Backtrack.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Clause.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Collect.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Dense.Spec
public import LeanQbe.T.Examples.Kissat.Proof.PropSearch.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Watch.Spec
public import LeanQbe.T.Examples.Kissat.Src.Dense
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proof.Dense.Shim

/-!
# Stage-2a Segment Certificate Shell for `Kissat.Src.Dense` (`Proof.Dense.Cert`)

Establishes `cert : SegCert Spec.deps Src.Dense.fns Spec.specs` on `CanonicalEnv`
by delegating all `10` functions in `Src.Dense.fns` to `Proofs.Dense.*` via `Proof.Dense.Shim`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Dense

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src.Dense

public section

/-- Canonical segment certificate for `Kissat.Src.Dense` (`10` functions). -/
theorem cert : SegCert Spec.deps Src.Dense.fns Spec.specs :=
  Shim.dense_cert

end

end LeanQbe.T.Examples.Kissat.Proof.Dense
