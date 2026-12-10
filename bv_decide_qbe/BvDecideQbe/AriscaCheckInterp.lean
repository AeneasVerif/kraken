/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Native.AriscaCheck
import LeanQbe.T.FlatLemmas
public meta import Lean
public meta import BvDecideQbe.InterpFast
public meta import LeanQbe.T.Native.InterpCodec
public meta import LeanQbe.T.Examples.Arisca.Src.Module

/-!
# Pre-Materialized `InterpRealization` for `ariscaUnit` (`BvDecideQbe.AriscaCheckInterp`)

`ariscaInterpReal` (`Native/AriscaCheck.lean`) is `InterpRealization.ofUnit`, whose `flatNat` is
`encodeModuleToNat ariscaUnit.mod`. `ariscaInterpRealLit` stores that number as a kernel-checked
`Nat` literal (`45` C0 functions) so `LeanQbe.Attest.runExec` reads it in `O(1)` without kernel
`whnf` re-reduction on every call.
-/

set_option autoImplicit false

namespace BvDecideQbe.AriscaCheckInterp

open LeanQbe.T.Native
open LeanQbe.T.Examples.Arisca.Src.Module
open LeanQbe.T.Examples.Native.AriscaCheck

/-- The literal `encodeModuleToNat ariscaModule`, computed in compiled code. -/
elab "arisca_check_flat_nat%" : term =>
  return Lean.mkRawNatLit (encodeModuleToNat ariscaModule)

set_option maxRecDepth 65536 in
/-- Kernel-checked equality against `encodeModuleToNat ariscaUnit.mod`. -/
public theorem ariscaCheckFlatNat_eq :
    arisca_check_flat_nat% = encodeModuleToNat ariscaUnit.mod := by
  t_kernel_rfl

/-- Pre-encoded `@[interp_realization]` for the `45`-function `ariscaUnit`. -/
@[expose, interp_realization] public noncomputable def ariscaInterpRealLit :
    InterpRealization ariscaUnit :=
  .ofEncodedNat ariscaUnit arisca_check_flat_nat% rfl ariscaCheckFlatNat_eq

end BvDecideQbe.AriscaCheckInterp
