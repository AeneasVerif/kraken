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
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc10
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG1
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc10
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit

/-! # Pass-3 Kernel Validation Shard 10/40 for Amd64 `NativeAriscaWasm` -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheck

x64_check_shard_local chk37 := ds37 with enc37
  on shippedAriscaImg using shippedAriscaMeta at 37
public theorem abiClean_ds37 : abiClean ds37 = true := by t_kernel_rfl
public theorem noBareRel_ds37 : noBareRelLabelProg ds37 = true := by
  t_kernel_rfl

x64_check_shard_local chk38 := ds38 with enc38
  on shippedAriscaImg using shippedAriscaMeta at 38
public theorem abiClean_ds38 : abiClean ds38 = true := by t_kernel_rfl
public theorem noBareRel_ds38 : noBareRelLabelProg ds38 = true := by
  t_kernel_rfl

x64_check_shard_local chk39 := ds39 with enc39
  on shippedAriscaImg using shippedAriscaMeta at 39
public theorem abiClean_ds39 : abiClean ds39 = true := by t_kernel_rfl
public theorem noBareRel_ds39 : noBareRelLabelProg ds39 = true := by
  t_kernel_rfl

x64_check_shard_local chk40 := ds40 with enc40
  on shippedAriscaImg using shippedAriscaMeta at 40
public theorem abiClean_ds40 : abiClean ds40 = true := by t_kernel_rfl
public theorem noBareRel_ds40 : noBareRelLabelProg ds40 = true := by
  t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
