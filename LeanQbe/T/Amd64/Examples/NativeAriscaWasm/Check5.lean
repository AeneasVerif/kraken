/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheckElab
public import LeanQbe.T.Amd64.Native.AbiClean
public import LeanQbe.T.Amd64.Native.ByteSemDecode
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG0
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc5
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG0
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc5
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit

/-! # Pass-3 Kernel Validation Shard 5/40 for Amd64 `NativeAriscaWasm` -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheck

x64_check_shard_local chk20 := ds20 with enc20
  on shippedAriscaImg using shippedAriscaMeta at 20
public theorem abiClean_ds20 : abiClean ds20 = true := by t_kernel_rfl
public theorem noBareRel_ds20 : noBareRelLabelProg ds20 = true := by
  t_kernel_rfl

x64_check_shard_local chk21 := ds21 with enc21
  on shippedAriscaImg using shippedAriscaMeta at 21
public theorem abiClean_ds21 : abiClean ds21 = true := by t_kernel_rfl
public theorem noBareRel_ds21 : noBareRelLabelProg ds21 = true := by
  t_kernel_rfl

x64_check_shard_local chk22 := ds22 with enc22
  on shippedAriscaImg using shippedAriscaMeta at 22
public theorem abiClean_ds22 : abiClean ds22 = true := by t_kernel_rfl
public theorem noBareRel_ds22 : noBareRelLabelProg ds22 = true := by
  t_kernel_rfl

x64_check_shard_local chk23 := ds23 with enc23
  on shippedAriscaImg using shippedAriscaMeta at 23
public theorem abiClean_ds23 : abiClean ds23 = true := by t_kernel_rfl
public theorem noBareRel_ds23 : noBareRelLabelProg ds23 = true := by
  t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
