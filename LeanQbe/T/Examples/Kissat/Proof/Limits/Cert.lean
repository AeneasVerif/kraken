/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Float64.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Limits.Spec
public import LeanQbe.T.Examples.Kissat.Src.Limits
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proof.Limits.Shim

/-!
# Canonical Segment Certificate for `Kissat.Src.Limits` (`Kissat.Proof.Limits.Cert`)

Proves `cert : SegCert Float64.Spec.specs Src.Limits.fns Spec.specs` via
`Proof.Limits.Shim.cert` backed by the FrameCalc WP proofs in `Proofs.Limits.*`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Proof.Limits

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src.Limits
open LeanQbe.T.Examples.Kissat.Proof.Float64.Spec
open LeanQbe.T.Examples.Kissat.Proof.Limits.Spec

theorem cert : SegCert Float64.Spec.specs Src.Limits.fns Spec.specs :=
  Shim.cert

end LeanQbe.T.Examples.Kissat.Proof.Limits
