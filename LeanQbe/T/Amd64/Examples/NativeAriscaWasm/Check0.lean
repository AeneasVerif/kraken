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
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc0
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG0
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc0
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit

/-! # Pass-3 Kernel Validation Shard 0/8 for Amd64 `NativeAriscaWasm` (`ds0..ds18`) -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheck

x64_check_shard_local chk0 := ds0 with enc0
  on shippedAriscaImg using shippedAriscaMeta at 0
public theorem abiClean_ds0 : abiClean ds0 = true := by t_kernel_rfl
public theorem noBareRel_ds0 : noBareRelLabelProg ds0 = true := by
  t_kernel_rfl

x64_check_shard_local chk1 := ds1 with enc1
  on shippedAriscaImg using shippedAriscaMeta at 1
public theorem abiClean_ds1 : abiClean ds1 = true := by t_kernel_rfl
public theorem noBareRel_ds1 : noBareRelLabelProg ds1 = true := by
  t_kernel_rfl

x64_check_shard_local chk2 := ds2 with enc2
  on shippedAriscaImg using shippedAriscaMeta at 2
public theorem abiClean_ds2 : abiClean ds2 = true := by t_kernel_rfl
public theorem noBareRel_ds2 : noBareRelLabelProg ds2 = true := by
  t_kernel_rfl

x64_check_shard_local chk3 := ds3 with enc3
  on shippedAriscaImg using shippedAriscaMeta at 3
public theorem abiClean_ds3 : abiClean ds3 = true := by t_kernel_rfl
public theorem noBareRel_ds3 : noBareRelLabelProg ds3 = true := by
  t_kernel_rfl

x64_check_shard_local chk4 := ds4 with enc4
  on shippedAriscaImg using shippedAriscaMeta at 4
public theorem abiClean_ds4 : abiClean ds4 = true := by t_kernel_rfl
public theorem noBareRel_ds4 : noBareRelLabelProg ds4 = true := by
  t_kernel_rfl

x64_check_shard_local chk5 := ds5 with enc5
  on shippedAriscaImg using shippedAriscaMeta at 5
public theorem abiClean_ds5 : abiClean ds5 = true := by t_kernel_rfl
public theorem noBareRel_ds5 : noBareRelLabelProg ds5 = true := by
  t_kernel_rfl

x64_check_shard_local chk6 := ds6 with enc6
  on shippedAriscaImg using shippedAriscaMeta at 6
public theorem abiClean_ds6 : abiClean ds6 = true := by t_kernel_rfl
public theorem noBareRel_ds6 : noBareRelLabelProg ds6 = true := by
  t_kernel_rfl

x64_check_shard_local chk7 := ds7 with enc7
  on shippedAriscaImg using shippedAriscaMeta at 7
public theorem abiClean_ds7 : abiClean ds7 = true := by t_kernel_rfl
public theorem noBareRel_ds7 : noBareRelLabelProg ds7 = true := by
  t_kernel_rfl

x64_check_shard_local chk8 := ds8 with enc8
  on shippedAriscaImg using shippedAriscaMeta at 8
public theorem abiClean_ds8 : abiClean ds8 = true := by t_kernel_rfl
public theorem noBareRel_ds8 : noBareRelLabelProg ds8 = true := by
  t_kernel_rfl

x64_check_shard_local chk9 := ds9 with enc9
  on shippedAriscaImg using shippedAriscaMeta at 9
public theorem abiClean_ds9 : abiClean ds9 = true := by t_kernel_rfl
public theorem noBareRel_ds9 : noBareRelLabelProg ds9 = true := by
  t_kernel_rfl

x64_check_shard_local chk10 := ds10 with enc10
  on shippedAriscaImg using shippedAriscaMeta at 10
public theorem abiClean_ds10 : abiClean ds10 = true := by t_kernel_rfl
public theorem noBareRel_ds10 : noBareRelLabelProg ds10 = true := by
  t_kernel_rfl

x64_check_shard_local chk11 := ds11 with enc11
  on shippedAriscaImg using shippedAriscaMeta at 11
public theorem abiClean_ds11 : abiClean ds11 = true := by t_kernel_rfl
public theorem noBareRel_ds11 : noBareRelLabelProg ds11 = true := by
  t_kernel_rfl

x64_check_shard_local chk12 := ds12 with enc12
  on shippedAriscaImg using shippedAriscaMeta at 12
public theorem abiClean_ds12 : abiClean ds12 = true := by t_kernel_rfl
public theorem noBareRel_ds12 : noBareRelLabelProg ds12 = true := by
  t_kernel_rfl

x64_check_shard_local chk13 := ds13 with enc13
  on shippedAriscaImg using shippedAriscaMeta at 13
public theorem abiClean_ds13 : abiClean ds13 = true := by t_kernel_rfl
public theorem noBareRel_ds13 : noBareRelLabelProg ds13 = true := by
  t_kernel_rfl

x64_check_shard_local chk14 := ds14 with enc14
  on shippedAriscaImg using shippedAriscaMeta at 14
public theorem abiClean_ds14 : abiClean ds14 = true := by t_kernel_rfl
public theorem noBareRel_ds14 : noBareRelLabelProg ds14 = true := by
  t_kernel_rfl

x64_check_shard_local chk15 := ds15 with enc15
  on shippedAriscaImg using shippedAriscaMeta at 15
public theorem abiClean_ds15 : abiClean ds15 = true := by t_kernel_rfl
public theorem noBareRel_ds15 : noBareRelLabelProg ds15 = true := by
  t_kernel_rfl

x64_check_shard_local chk16 := ds16 with enc16
  on shippedAriscaImg using shippedAriscaMeta at 16
public theorem abiClean_ds16 : abiClean ds16 = true := by t_kernel_rfl
public theorem noBareRel_ds16 : noBareRelLabelProg ds16 = true := by
  t_kernel_rfl

x64_check_shard_local chk17 := ds17 with enc17
  on shippedAriscaImg using shippedAriscaMeta at 17
public theorem abiClean_ds17 : abiClean ds17 = true := by t_kernel_rfl
public theorem noBareRel_ds17 : noBareRelLabelProg ds17 = true := by
  t_kernel_rfl

x64_check_shard_local chk18 := ds18 with enc18
  on shippedAriscaImg using shippedAriscaMeta at 18
public theorem abiClean_ds18 : abiClean ds18 = true := by t_kernel_rfl
public theorem noBareRel_ds18 : noBareRelLabelProg ds18 = true := by
  t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
