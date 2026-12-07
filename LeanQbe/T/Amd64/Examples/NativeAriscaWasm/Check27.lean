/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheckElab
public import LeanQbe.T.Amd64.Native.AbiClean
public import LeanQbe.T.Amd64.Native.ByteSemDecode
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG2
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc27
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG2
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc27
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit

/-! # Pass-3 Kernel Validation Shard 27/40 for Amd64 `NativeAriscaWasm` -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheck

x64_check_shard_local chk103 := ds103 with enc103
  on shippedAriscaImg using shippedAriscaMeta at 103
public theorem abiClean_ds103 : abiClean ds103 = true := by t_kernel_rfl
public theorem noBareRel_ds103 : noBareRelLabelProg ds103 = true := by
  t_kernel_rfl

x64_check_shard_local chk104 := ds104 with enc104
  on shippedAriscaImg using shippedAriscaMeta at 104
public theorem abiClean_ds104 : abiClean ds104 = true := by t_kernel_rfl
public theorem noBareRel_ds104 : noBareRelLabelProg ds104 = true := by
  t_kernel_rfl

x64_check_shard_local chk105 := ds105 with enc105
  on shippedAriscaImg using shippedAriscaMeta at 105
public theorem abiClean_ds105 : abiClean ds105 = true := by t_kernel_rfl
public theorem noBareRel_ds105 : noBareRelLabelProg ds105 = true := by
  t_kernel_rfl

x64_check_shard_local chk106 := ds106 with enc106
  on shippedAriscaImg using shippedAriscaMeta at 106
public theorem abiClean_ds106 : abiClean ds106 = true := by t_kernel_rfl
public theorem noBareRel_ds106 : noBareRelLabelProg ds106 = true := by
  t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
