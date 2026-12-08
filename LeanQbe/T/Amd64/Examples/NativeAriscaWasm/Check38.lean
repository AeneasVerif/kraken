/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheckElab
public import LeanQbe.T.Amd64.Native.AbiClean
public import LeanQbe.T.Amd64.Native.ByteSemDecode
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksH
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc38
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksH
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc38
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit

/-! # Pass-3 Kernel Validation Shard 38/40 for Amd64 `NativeAriscaWasm` -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheck

x64_check_shard_local chk144 := ds144 with enc144
  on shippedAriscaImg using shippedAriscaMeta at 144
public theorem abiClean_ds144 : abiClean ds144 = true := by t_kernel_rfl
public theorem noBareRel_ds144 : noBareRelLabelProg ds144 = true := by
  t_kernel_rfl

x64_check_shard_local chk145 := ds145 with enc145
  on shippedAriscaImg using shippedAriscaMeta at 145
public theorem abiClean_ds145 : abiClean ds145 = true := by t_kernel_rfl
public theorem noBareRel_ds145 : noBareRelLabelProg ds145 = true := by
  t_kernel_rfl

x64_check_shard_local chk146 := ds146 with enc146
  on shippedAriscaImg using shippedAriscaMeta at 146
public theorem abiClean_ds146 : abiClean ds146 = true := by t_kernel_rfl
public theorem noBareRel_ds146 : noBareRelLabelProg ds146 = true := by
  t_kernel_rfl

x64_check_shard_local chk147 := ds147 with enc147
  on shippedAriscaImg using shippedAriscaMeta at 147
public theorem abiClean_ds147 : abiClean ds147 = true := by t_kernel_rfl
public theorem noBareRel_ds147 : noBareRelLabelProg ds147 = true := by
  t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
