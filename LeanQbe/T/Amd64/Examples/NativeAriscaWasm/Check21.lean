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
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc21
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG2
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc21
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit

/-! # Pass-3 Kernel Validation Shard 21/40 for Amd64 `NativeAriscaWasm` -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheck

x64_check_shard_local chk79 := ds79 with enc79
  on shippedAriscaImg using shippedAriscaMeta at 79
public theorem abiClean_ds79 : abiClean ds79 = true := by t_kernel_rfl
public theorem noBareRel_ds79 : noBareRelLabelProg ds79 = true := by
  t_kernel_rfl

x64_check_shard_local chk80 := ds80 with enc80
  on shippedAriscaImg using shippedAriscaMeta at 80
public theorem abiClean_ds80 : abiClean ds80 = true := by t_kernel_rfl
public theorem noBareRel_ds80 : noBareRelLabelProg ds80 = true := by
  t_kernel_rfl

x64_check_shard_local chk81 := ds81 with enc81
  on shippedAriscaImg using shippedAriscaMeta at 81
public theorem abiClean_ds81 : abiClean ds81 = true := by t_kernel_rfl
public theorem noBareRel_ds81 : noBareRelLabelProg ds81 = true := by
  t_kernel_rfl

x64_check_shard_local chk82 := ds82 with enc82
  on shippedAriscaImg using shippedAriscaMeta at 82
public theorem abiClean_ds82 : abiClean ds82 = true := by t_kernel_rfl
public theorem noBareRel_ds82 : noBareRelLabelProg ds82 = true := by
  t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
