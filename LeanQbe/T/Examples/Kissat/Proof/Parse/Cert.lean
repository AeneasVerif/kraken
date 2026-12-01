/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Parse.Spec
public import LeanQbe.T.Examples.Kissat.Src.Parse
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proof.Parse.Shim

/-!
# DIMACS Parsing & Tumble Ingestion Certificate (`Proof.Parse.Cert`)

Bundles the flat `SegCert` for `Src.Parse.fns` against `Proof.Parse.Spec.specs` via
`Proof.Parse.Shim.parse_cert`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Parse

open LeanQbe.T

/-- Legacy segment certificate for `Kissat.Src.Parse` (`5` functions, backed by `Proofs.Parse`).
-/
public theorem cert : SegCert Spec.deps Src.Parse.fns Spec.specs :=
  Shim.parse_cert

end LeanQbe.T.Examples.Kissat.Proof.Parse
