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
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc35
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG3
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc35
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit

/-! # Pass-3 Kernel Validation Shard 35/40 for Amd64 `NativeAriscaWasm` -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheck

x64_check_shard_local chk134 := ds134 with enc134
  on shippedAriscaImg using shippedAriscaMeta at 134
public theorem abiClean_ds134 : abiClean ds134 = true := by t_kernel_rfl
public theorem noBareRel_ds134 : noBareRelLabelProg ds134 = true := by
  t_kernel_rfl

x64_check_shard_local chk135 := ds135 with enc135
  on shippedAriscaImg using shippedAriscaMeta at 135
public theorem abiClean_ds135 : abiClean ds135 = true := by t_kernel_rfl
public theorem noBareRel_ds135 : noBareRelLabelProg ds135 = true := by
  t_kernel_rfl

x64_check_shard_local chk136 := ds136 with enc136
  on shippedAriscaImg using shippedAriscaMeta at 136
public theorem abiClean_ds136 : abiClean ds136 = true := by t_kernel_rfl
public theorem noBareRel_ds136 : noBareRelLabelProg ds136 = true := by
  t_kernel_rfl

x64_check_shard_local chk137 := ds137 with enc137
  on shippedAriscaImg using shippedAriscaMeta at 137
public theorem abiClean_ds137 : abiClean ds137 = true := by t_kernel_rfl
public theorem noBareRel_ds137 : noBareRelLabelProg ds137 = true := by
  t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
