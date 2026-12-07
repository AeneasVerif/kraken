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
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc30
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG3
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc30
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit

/-! # Pass-3 Kernel Validation Shard 30/40 for Amd64 `NativeAriscaWasm` -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheck

x64_check_shard_local chk114 := ds114 with enc114
  on shippedAriscaImg using shippedAriscaMeta at 114
public theorem abiClean_ds114 : abiClean ds114 = true := by t_kernel_rfl
public theorem noBareRel_ds114 : noBareRelLabelProg ds114 = true := by
  t_kernel_rfl

x64_check_shard_local chk115 := ds115 with enc115
  on shippedAriscaImg using shippedAriscaMeta at 115
public theorem abiClean_ds115 : abiClean ds115 = true := by t_kernel_rfl
public theorem noBareRel_ds115 : noBareRelLabelProg ds115 = true := by
  t_kernel_rfl

x64_check_shard_local chk116 := ds116 with enc116
  on shippedAriscaImg using shippedAriscaMeta at 116
public theorem abiClean_ds116 : abiClean ds116 = true := by t_kernel_rfl
public theorem noBareRel_ds116 : noBareRelLabelProg ds116 = true := by
  t_kernel_rfl

x64_check_shard_local chk117 := ds117 with enc117
  on shippedAriscaImg using shippedAriscaMeta at 117
public theorem abiClean_ds117 : abiClean ds117 = true := by t_kernel_rfl
public theorem noBareRel_ds117 : noBareRelLabelProg ds117 = true := by
  t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
