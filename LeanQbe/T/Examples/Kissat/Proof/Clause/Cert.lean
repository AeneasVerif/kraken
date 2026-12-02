/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Arena.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Backtrack.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Watch.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Clause.Spec
import LeanQbe.T.Examples.Kissat.Proof.Clause.Shim
public import LeanQbe.T.Examples.Kissat.Src.Clause
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Segment Certificate for `Kissat.Src.Clause` (`Proof.Clause.Cert`)

Establishes `SegCert Clause.Spec.deps Src.Clause.fns Clause.Spec.specs` by delegating to
the FrameCalc-backed bridge in `Proof.Clause.Shim`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Proof.Clause

open LeanQbe.T

/-- Canonical segment certificate for `Kissat.Src.Clause` (`4` functions,
`deps = Arena ++ Backtrack ++ Watch`). -/
theorem cert : SegCert Spec.deps Src.Clause.fns Spec.specs := Shim.cert

end LeanQbe.T.Examples.Kissat.Proof.Clause
