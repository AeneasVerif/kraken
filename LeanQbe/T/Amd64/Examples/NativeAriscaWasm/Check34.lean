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
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc34
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG3
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc34
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit

/-! # Pass-3 Kernel Validation Shard 34/40 for Amd64 `NativeAriscaWasm` -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheck

x64_check_shard_local chk130 := ds130 with enc130
  on shippedAriscaImg using shippedAriscaMeta at 130
public theorem abiClean_ds130 : abiClean ds130 = true := by t_kernel_rfl
public theorem noBareRel_ds130 : noBareRelLabelProg ds130 = true := by
  t_kernel_rfl

x64_check_shard_local chk131 := ds131 with enc131
  on shippedAriscaImg using shippedAriscaMeta at 131
public theorem abiClean_ds131 : abiClean ds131 = true := by t_kernel_rfl
public theorem noBareRel_ds131 : noBareRelLabelProg ds131 = true := by
  t_kernel_rfl

x64_check_shard_local chk132 := ds132 with enc132
  on shippedAriscaImg using shippedAriscaMeta at 132
public theorem abiClean_ds132 : abiClean ds132 = true := by t_kernel_rfl
public theorem noBareRel_ds132 : noBareRelLabelProg ds132 = true := by
  t_kernel_rfl

x64_check_shard_local chk133 := ds133 with enc133
  on shippedAriscaImg using shippedAriscaMeta at 133
public theorem abiClean_ds133 : abiClean ds133 = true := by t_kernel_rfl
public theorem noBareRel_ds133 : noBareRelLabelProg ds133 = true := by
  t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
