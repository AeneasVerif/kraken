/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Substitute.Spec
public import LeanQbe.T.Examples.Kissat.Src.Substitute
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proof.Substitute.Shim

/-!
# Canonical `SegCert` Assembly for `Kissat.Src.Substitute` (`6` Functions)

Proves `SegCert Spec.deps Src.Substitute.fns Spec.specs` cleanly over upstream
`Spec.specs` via `Proof.Substitute.Shim.substitute_cert` with zero legacy `Wp*` imports.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Substitute

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src.Substitute

public theorem cert : SegCert Spec.deps Src.Substitute.fns Spec.specs :=
  Shim.substitute_cert

end LeanQbe.T.Examples.Kissat.Proof.Substitute
