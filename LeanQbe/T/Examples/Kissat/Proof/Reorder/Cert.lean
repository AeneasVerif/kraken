/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Arena.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Bump.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Float64.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Heap.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Reorder.Spec
public import LeanQbe.T.Examples.Kissat.Src.Reorder
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proof.Reorder.Shim

/-!
# Canonical Segment Certificate for `Kissat.Src.Reorder` (`Proof.Reorder.Cert`)

Defines `deps`, `specs_sigs`, `specs_nodup`, `specs_noExit`, and assembles
`Proof.Reorder.cert : SegCert deps Src.Reorder.fns Spec.specs` by delegating to the
FrameCalc-backed bridge in `Proof.Reorder.Shim`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Proof.Reorder

open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Proof

/-- External specifications required by `Kissat.Src.Reorder`. -/
@[expose] def deps : List SpecEntry :=
  Float64.Spec.specs ++ Arena.Spec.specs ++ Bump.Spec.specs ++ Heap.Spec.specs

theorem specs_sigs : Spec.specs.map SpecEntry.sig = Src.Reorder.fns.map Fn.sig := rfl

theorem specs_nodup : (Spec.specs.map SpecEntry.name).Nodup := by decide

theorem specs_noExit : Spec.specs.all SpecEntry.noExit = true := rfl

/-- Canonical segment certificate for `LeanQbe.T.Examples.Kissat.Src.Reorder.fns`. -/
theorem cert : SegCert deps Src.Reorder.fns Spec.specs :=
  Shim.cert

end LeanQbe.T.Examples.Kissat.Proof.Reorder
