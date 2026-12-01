/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Bump.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Float64.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Heap.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Tiers.Spec
public import LeanQbe.T.Examples.Kissat.Src.Bump
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proof.Bump.Shim

/-!
# Segment Certificate for `Kissat.Src.Bump` (`Proof.Bump.Cert`)

Defines `deps`, `specs_sigs`, `specs_nodup`, `specs_noExit`, and assembles
`Bump.cert : SegCert deps Src.Bump.fns Spec.specs` by delegating to `Proof.Bump.Shim.bump_cert`
(`0` legacy `Wp*` proofs, `0` SAT model proofs).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Proof.Bump

open LeanQbe.T
open LeanQbe.T.Examples.Kissat

/-- Canonical upstream specification dependencies for `Src.Bump.fns`. -/
@[expose] def deps : List SpecEntry :=
  Float64.Spec.specs ++ Heap.Spec.specs ++ Tiers.Spec.specs

theorem specs_sigs : Spec.specs.map SpecEntry.sig = Src.Bump.fns.map Fn.sig := rfl

theorem specs_nodup : (Spec.specs.map SpecEntry.name).Nodup := by decide

theorem specs_noExit : Spec.specs.all SpecEntry.noExit = true := rfl

/-- Canonical segment certificate for `LeanQbe.T.Examples.Kissat.Src.Bump.fns`. -/
theorem cert : SegCert deps Src.Bump.fns Spec.specs :=
  Shim.bump_cert

end LeanQbe.T.Examples.Kissat.Proof.Bump