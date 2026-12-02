/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Backtrack.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Heap.Spec
public import LeanQbe.T.Examples.Kissat.Src.Backtrack
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proof.Backtrack.Shim

/-!
# Segment Certificate for `Kissat.Src.Backtrack` (`Proof.Backtrack.Cert`)

Establishes `SegCert Heap.Spec.specs Src.Backtrack.fns Backtrack.Spec.specs` using `CanonicalEnv`,
delegating to the FrameCalc-backed bridge in `Proof.Backtrack.Shim`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Proof.Backtrack

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src.Backtrack

/-- Canonical segment certificate for `Kissat.Src.Backtrack` (`6` functions, `deps = Heap`). -/
theorem cert : SegCert Spec.deps Src.Backtrack.fns Spec.specs :=
  Shim.cert

end LeanQbe.T.Examples.Kissat.Proof.Backtrack
