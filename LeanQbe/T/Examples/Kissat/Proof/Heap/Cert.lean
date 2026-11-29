/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Heap.Spec
public import LeanQbe.T.Examples.Kissat.Src.Heap
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Heap

/-!
# Segment Certificate for `Kissat.Src.Heap` (`Proof.Heap.Cert`)

Establishes `SegCert [] Src.Heap.fns Heap.Spec.specs` from `Proofs.Heap.cert`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Proof.Heap

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src.Heap

/-- Canonical segment certificate for `Kissat.Src.Heap` (`4` functions, `deps = []`). -/
theorem cert : SegCert ([] : List SpecEntry) Src.Heap.fns Spec.specs :=
  Examples.Kissat.Proofs.Heap.cert

end LeanQbe.T.Examples.Kissat.Proof.Heap
