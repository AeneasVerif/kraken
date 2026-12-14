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
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc3
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG1
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc3
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit

/-! # Pass-3 Kernel Validation Shard 3/8 for Amd64 `NativeAriscaWasm` (`ds54..ds70`) -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheck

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

x64_check_shard_local chk57 := ds57 with enc57
  on shippedAriscaImg using shippedAriscaMeta at 57
public theorem abiClean_ds57 : abiClean ds57 = true := by t_kernel_rfl
public theorem noBareRel_ds57 : noBareRelLabelProg ds57 = true := by
  t_kernel_rfl

x64_check_shard_local chk58 := ds58 with enc58
  on shippedAriscaImg using shippedAriscaMeta at 58
public theorem abiClean_ds58 : abiClean ds58 = true := by t_kernel_rfl
public theorem noBareRel_ds58 : noBareRelLabelProg ds58 = true := by
  t_kernel_rfl

x64_check_shard_local chk59 := ds59 with enc59
  on shippedAriscaImg using shippedAriscaMeta at 59
public theorem abiClean_ds59 : abiClean ds59 = true := by t_kernel_rfl
public theorem noBareRel_ds59 : noBareRelLabelProg ds59 = true := by
  t_kernel_rfl

x64_check_shard_local chk60 := ds60 with enc60
  on shippedAriscaImg using shippedAriscaMeta at 60
public theorem abiClean_ds60 : abiClean ds60 = true := by t_kernel_rfl
public theorem noBareRel_ds60 : noBareRelLabelProg ds60 = true := by
  t_kernel_rfl

x64_check_shard_local chk61 := ds61 with enc61
  on shippedAriscaImg using shippedAriscaMeta at 61
public theorem abiClean_ds61 : abiClean ds61 = true := by t_kernel_rfl
public theorem noBareRel_ds61 : noBareRelLabelProg ds61 = true := by
  t_kernel_rfl

x64_check_shard_local chk62 := ds62 with enc62
  on shippedAriscaImg using shippedAriscaMeta at 62
public theorem abiClean_ds62 : abiClean ds62 = true := by t_kernel_rfl
public theorem noBareRel_ds62 : noBareRelLabelProg ds62 = true := by
  t_kernel_rfl

x64_check_shard_local chk63 := ds63 with enc63
  on shippedAriscaImg using shippedAriscaMeta at 63
public theorem abiClean_ds63 : abiClean ds63 = true := by t_kernel_rfl
public theorem noBareRel_ds63 : noBareRelLabelProg ds63 = true := by
  t_kernel_rfl

x64_check_shard_local chk64 := ds64 with enc64
  on shippedAriscaImg using shippedAriscaMeta at 64
public theorem abiClean_ds64 : abiClean ds64 = true := by t_kernel_rfl
public theorem noBareRel_ds64 : noBareRelLabelProg ds64 = true := by
  t_kernel_rfl

x64_check_shard_local chk65 := ds65 with enc65
  on shippedAriscaImg using shippedAriscaMeta at 65
public theorem abiClean_ds65 : abiClean ds65 = true := by t_kernel_rfl
public theorem noBareRel_ds65 : noBareRelLabelProg ds65 = true := by
  t_kernel_rfl

x64_check_shard_local chk66 := ds66 with enc66
  on shippedAriscaImg using shippedAriscaMeta at 66
public theorem abiClean_ds66 : abiClean ds66 = true := by t_kernel_rfl
public theorem noBareRel_ds66 : noBareRelLabelProg ds66 = true := by
  t_kernel_rfl

x64_check_shard_local chk67 := ds67 with enc67
  on shippedAriscaImg using shippedAriscaMeta at 67
public theorem abiClean_ds67 : abiClean ds67 = true := by t_kernel_rfl
public theorem noBareRel_ds67 : noBareRelLabelProg ds67 = true := by
  t_kernel_rfl

x64_check_shard_local chk68 := ds68 with enc68
  on shippedAriscaImg using shippedAriscaMeta at 68
public theorem abiClean_ds68 : abiClean ds68 = true := by t_kernel_rfl
public theorem noBareRel_ds68 : noBareRelLabelProg ds68 = true := by
  t_kernel_rfl

x64_check_shard_local chk69 := ds69 with enc69
  on shippedAriscaImg using shippedAriscaMeta at 69
public theorem abiClean_ds69 : abiClean ds69 = true := by t_kernel_rfl
public theorem noBareRel_ds69 : noBareRelLabelProg ds69 = true := by
  t_kernel_rfl

x64_check_shard_local chk70 := ds70 with enc70
  on shippedAriscaImg using shippedAriscaMeta at 70
public theorem abiClean_ds70 : abiClean ds70 = true := by t_kernel_rfl
public theorem noBareRel_ds70 : noBareRelLabelProg ds70 = true := by
  t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
