/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Probe.Spec
public import LeanQbe.T.Examples.Kissat.Src.Probe
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proof.Probe.Shim

/-!
# Canonical Segment Certificate for `Kissat.Src.Probe` (`Proof.Probe.Cert`)

Proves `cert : SegCert Spec.deps Src.Probe.fns Spec.specs` cleanly over upstream
`Spec.specs` via `Proof.Probe.Shim.probe_cert` with zero legacy `Wp*` imports.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Proof.Probe

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src.Probe
open LeanQbe.T.Examples.Kissat.Proof.Probe.Spec

theorem cert : SegCert Spec.deps Src.Probe.fns Spec.specs :=
  Shim.probe_cert

end LeanQbe.T.Examples.Kissat.Proof.Probe
