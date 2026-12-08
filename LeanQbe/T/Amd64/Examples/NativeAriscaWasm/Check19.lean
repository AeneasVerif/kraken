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
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc19
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG2
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc19
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit

/-! # Pass-3 Kernel Validation Shard 19/40 for Amd64 `NativeAriscaWasm` -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheck

x64_check_shard_local chk71 := ds71 with enc71
  on shippedAriscaImg using shippedAriscaMeta at 71
public theorem abiClean_ds71 : abiClean ds71 = true := by t_kernel_rfl
public theorem noBareRel_ds71 : noBareRelLabelProg ds71 = true := by
  t_kernel_rfl

x64_check_shard_local chk72 := ds72 with enc72
  on shippedAriscaImg using shippedAriscaMeta at 72
public theorem abiClean_ds72 : abiClean ds72 = true := by t_kernel_rfl
public theorem noBareRel_ds72 : noBareRelLabelProg ds72 = true := by
  t_kernel_rfl

x64_check_shard_local chk73 := ds73 with enc73
  on shippedAriscaImg using shippedAriscaMeta at 73
public theorem abiClean_ds73 : abiClean ds73 = true := by t_kernel_rfl
public theorem noBareRel_ds73 : noBareRelLabelProg ds73 = true := by
  t_kernel_rfl

x64_check_shard_local chk74 := ds74 with enc74
  on shippedAriscaImg using shippedAriscaMeta at 74
public theorem abiClean_ds74 : abiClean ds74 = true := by t_kernel_rfl
public theorem noBareRel_ds74 : noBareRelLabelProg ds74 = true := by
  t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
