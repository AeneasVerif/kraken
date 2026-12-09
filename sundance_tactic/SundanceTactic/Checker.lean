/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Proofs.CheckCert
import LeanQbe.T.FlatLemmas
public meta import Lean
public meta import LeanQbe.T.Examples.Sundance.Proofs.CheckCert

/-!
# Pre-encoded interpreter realization of the Sundance checker (`SundanceTactic/Checker.lean`)

`sundanceInterpReal` (`Proofs/CheckCert.lean`) is `InterpRealization.ofUnit`, whose `flatNat` is
`encodeModuleToNat sundanceUnit.mod`: `runExec` reduces it with the kernel on every call (≈ 20 s).
`sundanceInterpRealLit` stores that number as a literal, checked once here by the kernel;
being registered later, it is the realization `runExec` picks for `sundanceUnit`.
-/

set_option autoImplicit false

namespace SundanceTactic

open LeanQbe.T.Native LeanQbe.T.Examples.Sundance.Proofs

/-- The literal `encodeModuleToNat sundanceUnit.mod`, computed by compiled code. -/
elab "sundance_flat_nat%" : term => return Lean.mkRawNatLit (encodeModuleToNat sundanceUnit.mod)

-- `addDecl` passes `maxRecDepth` to the kernel, and reducing `encodeModuleToNat` recurses deeper
-- than the default (it fails at 8000, and per-function `encodeFnSliceChunk` shards still exceed
-- the default for 15 of the 145 functions); approved override, see the module docstring.
set_option maxRecDepth 100000 in
/-- The literal is the encoding of the checker module (checked by the kernel, ≈ 25 s). -/
public theorem sundanceFlatNat_eq : sundance_flat_nat% = encodeModuleToNat sundanceUnit.mod := by
  t_kernel_rfl

/-- `sundanceInterpReal` with a pre-reduced `flatNat`. -/
@[expose, interp_realization] public def sundanceInterpRealLit : InterpRealization sundanceUnit :=
  .ofEncodedNat sundanceUnit sundance_flat_nat% rfl sundanceFlatNat_eq

end SundanceTactic
