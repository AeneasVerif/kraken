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
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc20
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG2
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc20
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit

/-! # Pass-3 Kernel Validation Shard 20/40 for Amd64 `NativeAriscaWasm` -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheck

x64_check_shard_local chk75 := ds75 with enc75
  on shippedAriscaImg using shippedAriscaMeta at 75
public theorem abiClean_ds75 : abiClean ds75 = true := by t_kernel_rfl
public theorem noBareRel_ds75 : noBareRelLabelProg ds75 = true := by
  t_kernel_rfl

x64_check_shard_local chk76 := ds76 with enc76
  on shippedAriscaImg using shippedAriscaMeta at 76
public theorem abiClean_ds76 : abiClean ds76 = true := by t_kernel_rfl
public theorem noBareRel_ds76 : noBareRelLabelProg ds76 = true := by
  t_kernel_rfl

x64_check_shard_local chk77 := ds77 with enc77
  on shippedAriscaImg using shippedAriscaMeta at 77
public theorem abiClean_ds77 : abiClean ds77 = true := by t_kernel_rfl
public theorem noBareRel_ds77 : noBareRelLabelProg ds77 = true := by
  t_kernel_rfl

x64_check_shard_local chk78 := ds78 with enc78
  on shippedAriscaImg using shippedAriscaMeta at 78
public theorem abiClean_ds78 : abiClean ds78 = true := by t_kernel_rfl
public theorem noBareRel_ds78 : noBareRelLabelProg ds78 = true := by
  t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
