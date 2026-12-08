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
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc16
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG1
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc16
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit

/-! # Pass-3 Kernel Validation Shard 16/40 for Amd64 `NativeAriscaWasm` -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheck

x64_check_shard_local chk61 := ds61 with enc61
  on shippedAriscaImg using shippedAriscaMeta at 61
public theorem abiClean_ds61 : abiClean ds61 = true := by t_kernel_rfl
public theorem noBareRel_ds61 : noBareRelLabelProg ds61 = true := by
  t_kernel_rfl

x64_check_shard_local chk62 := ds62 with enc62
  on shippedAriscaImg using shippedAriscaMeta at 62
public theorem abiClean_ds62 : abiClean ds62 = true := by t_kernel_rfl
public theorem noBareRel_ds62 : noBareRelLabelProg ds62 = true := by
  t_kernel_rfl

x64_check_shard_local chk63 := ds63 with enc63
  on shippedAriscaImg using shippedAriscaMeta at 63
public theorem abiClean_ds63 : abiClean ds63 = true := by t_kernel_rfl
public theorem noBareRel_ds63 : noBareRelLabelProg ds63 = true := by
  t_kernel_rfl

x64_check_shard_local chk64 := ds64 with enc64
  on shippedAriscaImg using shippedAriscaMeta at 64
public theorem abiClean_ds64 : abiClean ds64 = true := by t_kernel_rfl
public theorem noBareRel_ds64 : noBareRelLabelProg ds64 = true := by
  t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
