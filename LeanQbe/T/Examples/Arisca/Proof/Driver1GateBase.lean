/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Proof.Driver1Base
public import LeanQbe.T.Examples.Arisca.Proofs.Driver.GateBase
public import LeanQbe.T.Examples.Arisca.Proofs.Driver.GateEval
public import LeanQbe.T.Examples.Arisca.Proofs.Driver.GateDense

/-!
# Backwards-Compatible Re-Export Shell (`Arisca.Proof.Driver1GateBase`)

Re-exports `Driver1Base` plus `GateBase` extractors, `GateSame`, `GateRowOk`, and
`ar_do_gate_dense_wp`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Proof

export LeanQbe.T.Examples.Arisca.Proofs.Driver (
  fastIgn fastToGrp fastToJnz GateStep runFast gateDenseExpr GateSame GateRowOk
  ar_do_gate_dense_wp gate_nw_step gate_same_mem_eq
)

end LeanQbe.T.Examples.Arisca.Proof

end
