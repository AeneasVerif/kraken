/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Backbone.Spec
public import LeanQbe.T.Examples.Kissat.Src.Backbone
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proof.Backbone.Shim

/-!
# Segment Certificate for `Kissat.Src.Backbone` (`Proof.Backbone.Cert`)

Establishes `SegCert Spec.deps Src.Backbone.fns Spec.specs` by delegating to
`Proof.Backbone.Shim.backbone_cert`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Proof.Backbone

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src.Backbone

/-- Canonical segment certificate for `Kissat.Src.Backbone` (`7` functions, `deps = Spec.deps`). -/
theorem cert : SegCert Spec.deps Src.Backbone.fns Spec.specs :=
  Shim.backbone_cert

end LeanQbe.T.Examples.Kissat.Proof.Backbone
