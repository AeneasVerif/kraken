/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.AcCrpLia
import LeanQbe.T.FlatLemmas
public meta import Lean
public meta import LeanQbe.T.Native.InterpCodec
public meta import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia

/-!
# Pre-encoded interpreter realization of the CheckCoreExt checker (`SundanceTactic/Checker.lean`)

`checkCoreExtInterpReal` (`CheckCore/Proofs/Sub/AcCrpLia.lean`) is `InterpRealization.ofUnit`,
whose `flatNat` is `encodeModuleToNat checkCoreExtUnit.mod`: `runExec` would otherwise reduce it
with the kernel on every call. `checkCoreExtInterpRealLit` stores that number as a literal,
checked once here by the kernel; being registered later, it is the realization `runExec` picks for
`checkCoreExtUnit`.
-/

set_option autoImplicit false

namespace SundanceTactic

open LeanQbe.T.Native LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
open LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia

/-- The literal `encodeModuleToNat checkCoreExtUnit.mod`, computed by compiled code. -/
elab "checkCoreExt_flat_nat%" : term =>
  return Lean.mkRawNatLit (encodeModuleToNat checkCoreExtMod)

-- `addDecl` passes `maxRecDepth` to the kernel, and reducing `encodeModuleToNat` recurses deeper
-- than the default; approved override, see the module docstring.
set_option maxRecDepth 200000 in
/-- The literal is the encoding of the unified 292-fn checker module (checked by the kernel). -/
public theorem checkCoreExtFlatNat_eq :
    checkCoreExt_flat_nat% = encodeModuleToNat checkCoreExtUnit.mod := by
  t_kernel_rfl

/-- `checkCoreExtInterpReal` with a pre-reduced `flatNat`. -/
@[expose, interp_realization] public noncomputable def checkCoreExtInterpRealLit :
    InterpRealization checkCoreExtUnit :=
  .ofEncodedNat checkCoreExtUnit checkCoreExt_flat_nat% checkCoreExtMod_externs
    checkCoreExtFlatNat_eq

end SundanceTactic
