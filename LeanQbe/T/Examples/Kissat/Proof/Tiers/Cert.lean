module

public import LeanQbe.T.Examples.Kissat.Proof.Float64.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Tiers.Spec
public import LeanQbe.T.Examples.Kissat.Src.Tiers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proof.Tiers.Shim

namespace LeanQbe.T.Examples.Kissat.Proof.Tiers

open LeanQbe.T

public theorem cert : SegCert Proof.Float64.Spec.specs Src.Tiers.fns Proof.Tiers.Spec.specs :=
  Shim.cert

end LeanQbe.T.Examples.Kissat.Proof.Tiers
