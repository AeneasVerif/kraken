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
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc39
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksH
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc39
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit

/-! # Pass-3 Kernel Validation Shard 39/40 for Amd64 `NativeAriscaWasm` -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheck

x64_check_shard_local chk148 := ds148 with enc148
  on shippedAriscaImg using shippedAriscaMeta at 148
public theorem abiClean_ds148 : abiClean ds148 = true := by t_kernel_rfl
public theorem noBareRel_ds148 : noBareRelLabelProg ds148 = true := by
  t_kernel_rfl

x64_check_shard_local chk149 := ds149 with enc149
  on shippedAriscaImg using shippedAriscaMeta at 149
public theorem abiClean_ds149 : abiClean ds149 = true := by t_kernel_rfl
public theorem noBareRel_ds149 : noBareRelLabelProg ds149 = true := by
  t_kernel_rfl

x64_check_shard_local chk150 := ds150 with enc150
  on shippedAriscaImg using shippedAriscaMeta at 150
public theorem abiClean_ds150 : abiClean ds150 = true := by t_kernel_rfl
public theorem noBareRel_ds150 : noBareRelLabelProg ds150 = true := by
  t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
