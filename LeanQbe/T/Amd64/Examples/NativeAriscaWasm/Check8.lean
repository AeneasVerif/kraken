/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheckElab
public import LeanQbe.T.Amd64.Native.AbiClean
public import LeanQbe.T.Amd64.Native.ByteSemDecode
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG0
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc8
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG0
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc8
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit

/-! # Pass-3 Kernel Validation Shard 8/40 for Amd64 `NativeAriscaWasm` -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheck

x64_check_shard_local chk32 := ds32 with enc32
  on shippedAriscaImg using shippedAriscaMeta at 32
public theorem abiClean_ds32 : abiClean ds32 = true := by t_kernel_rfl
public theorem noBareRel_ds32 : noBareRelLabelProg ds32 = true := by
  t_kernel_rfl

x64_check_shard_local chk33 := ds33 with enc33
  on shippedAriscaImg using shippedAriscaMeta at 33
public theorem abiClean_ds33 : abiClean ds33 = true := by t_kernel_rfl
public theorem noBareRel_ds33 : noBareRelLabelProg ds33 = true := by
  t_kernel_rfl

x64_check_shard_local chk34 := ds34 with enc34
  on shippedAriscaImg using shippedAriscaMeta at 34
public theorem abiClean_ds34 : abiClean ds34 = true := by t_kernel_rfl
public theorem noBareRel_ds34 : noBareRelLabelProg ds34 = true := by
  t_kernel_rfl

x64_check_shard_local chk35 := ds35 with enc35
  on shippedAriscaImg using shippedAriscaMeta at 35
public theorem abiClean_ds35 : abiClean ds35 = true := by t_kernel_rfl
public theorem noBareRel_ds35 : noBareRelLabelProg ds35 = true := by
  t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
