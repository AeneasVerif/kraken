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
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc36
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG3
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc36
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit

/-! # Pass-3 Kernel Validation Shard 36/40 for Amd64 `NativeAriscaWasm` -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheck

x64_check_shard_local chk138 := ds138 with enc138
  on shippedAriscaImg using shippedAriscaMeta at 138
public theorem abiClean_ds138 : abiClean ds138 = true := by t_kernel_rfl
public theorem noBareRel_ds138 : noBareRelLabelProg ds138 = true := by
  t_kernel_rfl

x64_check_shard_local chk139 := ds139 with enc139
  on shippedAriscaImg using shippedAriscaMeta at 139
public theorem abiClean_ds139 : abiClean ds139 = true := by t_kernel_rfl
public theorem noBareRel_ds139 : noBareRelLabelProg ds139 = true := by
  t_kernel_rfl

x64_check_shard_local chk140 := ds140 with enc140
  on shippedAriscaImg using shippedAriscaMeta at 140
public theorem abiClean_ds140 : abiClean ds140 = true := by t_kernel_rfl
public theorem noBareRel_ds140 : noBareRelLabelProg ds140 = true := by
  t_kernel_rfl

x64_check_shard_local chk141 := ds141 with enc141
  on shippedAriscaImg using shippedAriscaMeta at 141
public theorem abiClean_ds141 : abiClean ds141 = true := by t_kernel_rfl
public theorem noBareRel_ds141 : noBareRelLabelProg ds141 = true := by
  t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
