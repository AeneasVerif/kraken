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
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc14
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG1
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc14
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit

/-! # Pass-3 Kernel Validation Shard 14/40 for Amd64 `NativeAriscaWasm` -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheck

x64_check_shard_local chk53 := ds53 with enc53
  on shippedAriscaImg using shippedAriscaMeta at 53
public theorem abiClean_ds53 : abiClean ds53 = true := by t_kernel_rfl
public theorem noBareRel_ds53 : noBareRelLabelProg ds53 = true := by
  t_kernel_rfl

x64_check_shard_local chk54 := ds54 with enc54
  on shippedAriscaImg using shippedAriscaMeta at 54
public theorem abiClean_ds54 : abiClean ds54 = true := by t_kernel_rfl
public theorem noBareRel_ds54 : noBareRelLabelProg ds54 = true := by
  t_kernel_rfl

x64_check_shard_local chk55 := ds55 with enc55
  on shippedAriscaImg using shippedAriscaMeta at 55
public theorem abiClean_ds55 : abiClean ds55 = true := by t_kernel_rfl
public theorem noBareRel_ds55 : noBareRelLabelProg ds55 = true := by
  t_kernel_rfl

x64_check_shard_local chk56 := ds56 with enc56
  on shippedAriscaImg using shippedAriscaMeta at 56
public theorem abiClean_ds56 : abiClean ds56 = true := by t_kernel_rfl
public theorem noBareRel_ds56 : noBareRelLabelProg ds56 = true := by
  t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
