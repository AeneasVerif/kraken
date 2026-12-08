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
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc29
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG3
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc29
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit

/-! # Pass-3 Kernel Validation Shard 29/40 for Amd64 `NativeAriscaWasm` -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheck

x64_check_shard_local chk110 := ds110 with enc110
  on shippedAriscaImg using shippedAriscaMeta at 110
public theorem abiClean_ds110 : abiClean ds110 = true := by t_kernel_rfl
public theorem noBareRel_ds110 : noBareRelLabelProg ds110 = true := by
  t_kernel_rfl

x64_check_shard_local chk111 := ds111 with enc111
  on shippedAriscaImg using shippedAriscaMeta at 111
public theorem abiClean_ds111 : abiClean ds111 = true := by t_kernel_rfl
public theorem noBareRel_ds111 : noBareRelLabelProg ds111 = true := by
  t_kernel_rfl

x64_check_shard_local chk112 := ds112 with enc112
  on shippedAriscaImg using shippedAriscaMeta at 112
public theorem abiClean_ds112 : abiClean ds112 = true := by t_kernel_rfl
public theorem noBareRel_ds112 : noBareRelLabelProg ds112 = true := by
  t_kernel_rfl

x64_check_shard_local chk113 := ds113 with enc113
  on shippedAriscaImg using shippedAriscaMeta at 113
public theorem abiClean_ds113 : abiClean ds113 = true := by t_kernel_rfl
public theorem noBareRel_ds113 : noBareRelLabelProg ds113 = true := by
  t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
