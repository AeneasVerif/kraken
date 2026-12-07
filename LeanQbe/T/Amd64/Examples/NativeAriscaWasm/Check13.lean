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
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc13
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG1
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc13
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit

/-! # Pass-3 Kernel Validation Shard 13/40 for Amd64 `NativeAriscaWasm` -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheck

x64_check_shard_local chk49 := ds49 with enc49
  on shippedAriscaImg using shippedAriscaMeta at 49
public theorem abiClean_ds49 : abiClean ds49 = true := by t_kernel_rfl
public theorem noBareRel_ds49 : noBareRelLabelProg ds49 = true := by
  t_kernel_rfl

x64_check_shard_local chk50 := ds50 with enc50
  on shippedAriscaImg using shippedAriscaMeta at 50
public theorem abiClean_ds50 : abiClean ds50 = true := by t_kernel_rfl
public theorem noBareRel_ds50 : noBareRelLabelProg ds50 = true := by
  t_kernel_rfl

x64_check_shard_local chk51 := ds51 with enc51
  on shippedAriscaImg using shippedAriscaMeta at 51
public theorem abiClean_ds51 : abiClean ds51 = true := by t_kernel_rfl
public theorem noBareRel_ds51 : noBareRelLabelProg ds51 = true := by
  t_kernel_rfl

x64_check_shard_local chk52 := ds52 with enc52
  on shippedAriscaImg using shippedAriscaMeta at 52
public theorem abiClean_ds52 : abiClean ds52 = true := by t_kernel_rfl
public theorem noBareRel_ds52 : noBareRelLabelProg ds52 = true := by
  t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
