/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Extend.Spec
public import LeanQbe.T.Examples.Kissat.Src.Extend
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Extend

/-!
# Canonical `SegCert` Assembly for `Kissat.Src.Extend` (`5` Functions)

Proves `SegCert [] Src.Extend.fns Spec.specs` via Wave 2 `Proofs.Extend.cert`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Extend

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src.Extend

public section

theorem cert : SegCert [] Src.Extend.fns Spec.specs :=
  Proofs.Extend.cert

end

end LeanQbe.T.Examples.Kissat.Proof.Extend
