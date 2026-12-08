/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheckElab
public import LeanQbe.T.Amd64.Native.AbiClean
public import LeanQbe.T.Amd64.Native.ByteSemDecode
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG1
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc17
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG1
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc17
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit

/-! # Pass-3 Kernel Validation Shard 17/40 for Amd64 `NativeAriscaWasm` -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheck

x64_check_shard_local chk65 := ds65 with enc65
  on shippedAriscaImg using shippedAriscaMeta at 65
public theorem abiClean_ds65 : abiClean ds65 = true := by t_kernel_rfl
public theorem noBareRel_ds65 : noBareRelLabelProg ds65 = true := by
  t_kernel_rfl

x64_check_shard_local chk66 := ds66 with enc66
  on shippedAriscaImg using shippedAriscaMeta at 66
public theorem abiClean_ds66 : abiClean ds66 = true := by t_kernel_rfl
public theorem noBareRel_ds66 : noBareRelLabelProg ds66 = true := by
  t_kernel_rfl

x64_check_shard_local chk67 := ds67 with enc67
  on shippedAriscaImg using shippedAriscaMeta at 67
public theorem abiClean_ds67 : abiClean ds67 = true := by t_kernel_rfl
public theorem noBareRel_ds67 : noBareRelLabelProg ds67 = true := by
  t_kernel_rfl

x64_check_shard_local chk68 := ds68 with enc68
  on shippedAriscaImg using shippedAriscaMeta at 68
public theorem abiClean_ds68 : abiClean ds68 = true := by t_kernel_rfl
public theorem noBareRel_ds68 : noBareRelLabelProg ds68 = true := by
  t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
