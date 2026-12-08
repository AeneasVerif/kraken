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
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc32
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG3
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc32
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit

/-! # Pass-3 Kernel Validation Shard 32/40 for Amd64 `NativeAriscaWasm` -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheck

x64_check_shard_local chk122 := ds122 with enc122
  on shippedAriscaImg using shippedAriscaMeta at 122
public theorem abiClean_ds122 : abiClean ds122 = true := by t_kernel_rfl
public theorem noBareRel_ds122 : noBareRelLabelProg ds122 = true := by
  t_kernel_rfl

x64_check_shard_local chk123 := ds123 with enc123
  on shippedAriscaImg using shippedAriscaMeta at 123
public theorem abiClean_ds123 : abiClean ds123 = true := by t_kernel_rfl
public theorem noBareRel_ds123 : noBareRelLabelProg ds123 = true := by
  t_kernel_rfl

x64_check_shard_local chk124 := ds124 with enc124
  on shippedAriscaImg using shippedAriscaMeta at 124
public theorem abiClean_ds124 : abiClean ds124 = true := by t_kernel_rfl
public theorem noBareRel_ds124 : noBareRelLabelProg ds124 = true := by
  t_kernel_rfl

x64_check_shard_local chk125 := ds125 with enc125
  on shippedAriscaImg using shippedAriscaMeta at 125
public theorem abiClean_ds125 : abiClean ds125 = true := by t_kernel_rfl
public theorem noBareRel_ds125 : noBareRelLabelProg ds125 = true := by
  t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
