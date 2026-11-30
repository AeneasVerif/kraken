/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Proof.Driver1
public import LeanQbe.T.Examples.Arisca.Spec.Driver
public import LeanQbe.T.Examples.Arisca.Proof.Driver2Base
public import LeanQbe.T.Examples.Arisca.Proof.Parse
public import LeanQbe.T.Examples.Arisca.Proofs.Driver.D2Arena
public import LeanQbe.T.Examples.Arisca.Proofs.Driver.D2Loop

/-!
# Backwards-Compatible Re-Export Shell (`Arisca.Proof.Driver2Loop`)
-/

public section

namespace LeanQbe.T.Examples.Arisca.Proof

export LeanQbe.T.Examples.Arisca.Spec (zeroArCtxState)

export LeanQbe.T.Examples.Arisca.Spec.Driver (
  ariscaCheckAigSpec arCheckMainSpec ariscaCheckBytesSpec
)

export LeanQbe.T.Examples.Arisca.Proofs.Driver (
  CmTabArrs CmDynArrs CmBase cmArenaMem cmStep64 cmStep32 cmStepB cmLoad32 cmJnzF cmGrpHere
  cmAig1 cmGatesExpr cmConesExpr cmSp0Expr cmMainExpr array_zero776_to_arCtxMem
  region776_to_array_u8 collapse_dyn_and_tables bv32_add1_lt tgeom_rw main_gates_loop_wp
  main_cones_loop_wp
)

namespace CmTabArrs
export LeanQbe.T.Examples.Arisca.Proofs.Driver.CmTabArrs (LenOk)
end CmTabArrs

namespace CmDynArrs
export LeanQbe.T.Examples.Arisca.Proofs.Driver.CmDynArrs (LenOk)
end CmDynArrs

end LeanQbe.T.Examples.Arisca.Proof

end