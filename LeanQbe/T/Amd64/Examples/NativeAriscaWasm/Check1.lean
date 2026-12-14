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
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc1
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG0
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc1
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit

/-! # Pass-3 Kernel Validation Shard 1/8 for Amd64 `NativeAriscaWasm` (`ds19..ds36`) -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheck

x64_check_shard_local chk19 := ds19 with enc19
  on shippedAriscaImg using shippedAriscaMeta at 19
public theorem abiClean_ds19 : abiClean ds19 = true := by t_kernel_rfl
public theorem noBareRel_ds19 : noBareRelLabelProg ds19 = true := by
  t_kernel_rfl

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

x64_check_shard_local chk24 := ds24 with enc24
  on shippedAriscaImg using shippedAriscaMeta at 24
public theorem abiClean_ds24 : abiClean ds24 = true := by t_kernel_rfl
public theorem noBareRel_ds24 : noBareRelLabelProg ds24 = true := by
  t_kernel_rfl

x64_check_shard_local chk25 := ds25 with enc25
  on shippedAriscaImg using shippedAriscaMeta at 25
public theorem abiClean_ds25 : abiClean ds25 = true := by t_kernel_rfl
public theorem noBareRel_ds25 : noBareRelLabelProg ds25 = true := by
  t_kernel_rfl

x64_check_shard_local chk26 := ds26 with enc26
  on shippedAriscaImg using shippedAriscaMeta at 26
public theorem abiClean_ds26 : abiClean ds26 = true := by t_kernel_rfl
public theorem noBareRel_ds26 : noBareRelLabelProg ds26 = true := by
  t_kernel_rfl

x64_check_shard_local chk27 := ds27 with enc27
  on shippedAriscaImg using shippedAriscaMeta at 27
public theorem abiClean_ds27 : abiClean ds27 = true := by t_kernel_rfl
public theorem noBareRel_ds27 : noBareRelLabelProg ds27 = true := by
  t_kernel_rfl

x64_check_shard_local chk28 := ds28 with enc28
  on shippedAriscaImg using shippedAriscaMeta at 28
public theorem abiClean_ds28 : abiClean ds28 = true := by t_kernel_rfl
public theorem noBareRel_ds28 : noBareRelLabelProg ds28 = true := by
  t_kernel_rfl

x64_check_shard_local chk29 := ds29 with enc29
  on shippedAriscaImg using shippedAriscaMeta at 29
public theorem abiClean_ds29 : abiClean ds29 = true := by t_kernel_rfl
public theorem noBareRel_ds29 : noBareRelLabelProg ds29 = true := by
  t_kernel_rfl

x64_check_shard_local chk30 := ds30 with enc30
  on shippedAriscaImg using shippedAriscaMeta at 30
public theorem abiClean_ds30 : abiClean ds30 = true := by t_kernel_rfl
public theorem noBareRel_ds30 : noBareRelLabelProg ds30 = true := by
  t_kernel_rfl

x64_check_shard_local chk31 := ds31 with enc31
  on shippedAriscaImg using shippedAriscaMeta at 31
public theorem abiClean_ds31 : abiClean ds31 = true := by t_kernel_rfl
public theorem noBareRel_ds31 : noBareRelLabelProg ds31 = true := by
  t_kernel_rfl

x64_check_shard_local chk32 := ds32 with enc32
  on shippedAriscaImg using shippedAriscaMeta at 32
public theorem abiClean_ds32 : abiClean ds32 = true := by t_kernel_rfl
public theorem noBareRel_ds32 : noBareRelLabelProg ds32 = true := by
  t_kernel_rfl

x64_check_shard_local chk33 := ds33 with enc33
  on shippedAriscaImg using shippedAriscaMeta at 33
public theorem abiClean_ds33 : abiClean ds33 = true := by t_kernel_rfl
public theorem noBareRel_ds33 : noBareRelLabelProg ds33 = true := by
  t_kernel_rfl

x64_check_shard_local chk34 := ds34 with enc34
  on shippedAriscaImg using shippedAriscaMeta at 34
public theorem abiClean_ds34 : abiClean ds34 = true := by t_kernel_rfl
public theorem noBareRel_ds34 : noBareRelLabelProg ds34 = true := by
  t_kernel_rfl

x64_check_shard_local chk35 := ds35 with enc35
  on shippedAriscaImg using shippedAriscaMeta at 35
public theorem abiClean_ds35 : abiClean ds35 = true := by t_kernel_rfl
public theorem noBareRel_ds35 : noBareRelLabelProg ds35 = true := by
  t_kernel_rfl

x64_check_shard_local chk36 := ds36 with enc36
  on shippedAriscaImg using shippedAriscaMeta at 36
public theorem abiClean_ds36 : abiClean ds36 = true := by t_kernel_rfl
public theorem noBareRel_ds36 : noBareRelLabelProg ds36 = true := by
  t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
