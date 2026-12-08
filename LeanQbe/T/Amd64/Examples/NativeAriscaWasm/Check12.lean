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
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc12
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG1
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc12
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit

/-! # Pass-3 Kernel Validation Shard 12/40 for Amd64 `NativeAriscaWasm` -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheck

x64_check_shard_local chk45 := ds45 with enc45
  on shippedAriscaImg using shippedAriscaMeta at 45
public theorem abiClean_ds45 : abiClean ds45 = true := by t_kernel_rfl
public theorem noBareRel_ds45 : noBareRelLabelProg ds45 = true := by
  t_kernel_rfl

x64_check_shard_local chk46 := ds46 with enc46
  on shippedAriscaImg using shippedAriscaMeta at 46
public theorem abiClean_ds46 : abiClean ds46 = true := by t_kernel_rfl
public theorem noBareRel_ds46 : noBareRelLabelProg ds46 = true := by
  t_kernel_rfl

x64_check_shard_local chk47 := ds47 with enc47
  on shippedAriscaImg using shippedAriscaMeta at 47
public theorem abiClean_ds47 : abiClean ds47 = true := by t_kernel_rfl
public theorem noBareRel_ds47 : noBareRelLabelProg ds47 = true := by
  t_kernel_rfl

x64_check_shard_local chk48 := ds48 with enc48
  on shippedAriscaImg using shippedAriscaMeta at 48
public theorem abiClean_ds48 : abiClean ds48 = true := by t_kernel_rfl
public theorem noBareRel_ds48 : noBareRelLabelProg ds48 = true := by
  t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
