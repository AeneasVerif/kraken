/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheckElab
public import LeanQbe.T.Amd64.Native.AbiClean
public import LeanQbe.T.Amd64.Native.ByteSemDecode
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG2
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc22
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG2
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc22
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit

/-! # Pass-3 Kernel Validation Shard 22/40 for Amd64 `NativeAriscaWasm` -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheck

x64_check_shard_local chk83 := ds83 with enc83
  on shippedAriscaImg using shippedAriscaMeta at 83
public theorem abiClean_ds83 : abiClean ds83 = true := by t_kernel_rfl
public theorem noBareRel_ds83 : noBareRelLabelProg ds83 = true := by
  t_kernel_rfl

x64_check_shard_local chk84 := ds84 with enc84
  on shippedAriscaImg using shippedAriscaMeta at 84
public theorem abiClean_ds84 : abiClean ds84 = true := by t_kernel_rfl
public theorem noBareRel_ds84 : noBareRelLabelProg ds84 = true := by
  t_kernel_rfl

x64_check_shard_local chk85 := ds85 with enc85
  on shippedAriscaImg using shippedAriscaMeta at 85
public theorem abiClean_ds85 : abiClean ds85 = true := by t_kernel_rfl
public theorem noBareRel_ds85 : noBareRelLabelProg ds85 = true := by
  t_kernel_rfl

x64_check_shard_local chk86 := ds86 with enc86
  on shippedAriscaImg using shippedAriscaMeta at 86
public theorem abiClean_ds86 : abiClean ds86 = true := by t_kernel_rfl
public theorem noBareRel_ds86 : noBareRelLabelProg ds86 = true := by
  t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
