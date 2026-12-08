/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheckElab
public import LeanQbe.T.Amd64.Native.AbiClean
public import LeanQbe.T.Amd64.Native.ByteSemDecode
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG3
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc31
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG3
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc31
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit

/-! # Pass-3 Kernel Validation Shard 31/40 for Amd64 `NativeAriscaWasm` -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheck

x64_check_shard_local chk118 := ds118 with enc118
  on shippedAriscaImg using shippedAriscaMeta at 118
public theorem abiClean_ds118 : abiClean ds118 = true := by t_kernel_rfl
public theorem noBareRel_ds118 : noBareRelLabelProg ds118 = true := by
  t_kernel_rfl

x64_check_shard_local chk119 := ds119 with enc119
  on shippedAriscaImg using shippedAriscaMeta at 119
public theorem abiClean_ds119 : abiClean ds119 = true := by t_kernel_rfl
public theorem noBareRel_ds119 : noBareRelLabelProg ds119 = true := by
  t_kernel_rfl

x64_check_shard_local chk120 := ds120 with enc120
  on shippedAriscaImg using shippedAriscaMeta at 120
public theorem abiClean_ds120 : abiClean ds120 = true := by t_kernel_rfl
public theorem noBareRel_ds120 : noBareRelLabelProg ds120 = true := by
  t_kernel_rfl

x64_check_shard_local chk121 := ds121 with enc121
  on shippedAriscaImg using shippedAriscaMeta at 121
public theorem abiClean_ds121 : abiClean ds121 = true := by t_kernel_rfl
public theorem noBareRel_ds121 : noBareRelLabelProg ds121 = true := by
  t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
