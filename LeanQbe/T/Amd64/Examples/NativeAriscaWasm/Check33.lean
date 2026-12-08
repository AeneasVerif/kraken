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
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc33
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG3
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc33
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit

/-! # Pass-3 Kernel Validation Shard 33/40 for Amd64 `NativeAriscaWasm` -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheck

x64_check_shard_local chk126 := ds126 with enc126
  on shippedAriscaImg using shippedAriscaMeta at 126
public theorem abiClean_ds126 : abiClean ds126 = true := by t_kernel_rfl
public theorem noBareRel_ds126 : noBareRelLabelProg ds126 = true := by
  t_kernel_rfl

x64_check_shard_local chk127 := ds127 with enc127
  on shippedAriscaImg using shippedAriscaMeta at 127
public theorem abiClean_ds127 : abiClean ds127 = true := by t_kernel_rfl
public theorem noBareRel_ds127 : noBareRelLabelProg ds127 = true := by
  t_kernel_rfl

x64_check_shard_local chk128 := ds128 with enc128
  on shippedAriscaImg using shippedAriscaMeta at 128
public theorem abiClean_ds128 : abiClean ds128 = true := by t_kernel_rfl
public theorem noBareRel_ds128 : noBareRelLabelProg ds128 = true := by
  t_kernel_rfl

x64_check_shard_local chk129 := ds129 with enc129
  on shippedAriscaImg using shippedAriscaMeta at 129
public theorem abiClean_ds129 : abiClean ds129 = true := by t_kernel_rfl
public theorem noBareRel_ds129 : noBareRelLabelProg ds129 = true := by
  t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
