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
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc4
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG2
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc4
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit

/-! # Pass-3 Kernel Validation Shard 4/8 for Amd64 `NativeAriscaWasm` (`ds71..ds89`) -/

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

x64_check_shard_local chk75 := ds75 with enc75
  on shippedAriscaImg using shippedAriscaMeta at 75
public theorem abiClean_ds75 : abiClean ds75 = true := by t_kernel_rfl
public theorem noBareRel_ds75 : noBareRelLabelProg ds75 = true := by
  t_kernel_rfl

x64_check_shard_local chk76 := ds76 with enc76
  on shippedAriscaImg using shippedAriscaMeta at 76
public theorem abiClean_ds76 : abiClean ds76 = true := by t_kernel_rfl
public theorem noBareRel_ds76 : noBareRelLabelProg ds76 = true := by
  t_kernel_rfl

x64_check_shard_local chk77 := ds77 with enc77
  on shippedAriscaImg using shippedAriscaMeta at 77
public theorem abiClean_ds77 : abiClean ds77 = true := by t_kernel_rfl
public theorem noBareRel_ds77 : noBareRelLabelProg ds77 = true := by
  t_kernel_rfl

x64_check_shard_local chk78 := ds78 with enc78
  on shippedAriscaImg using shippedAriscaMeta at 78
public theorem abiClean_ds78 : abiClean ds78 = true := by t_kernel_rfl
public theorem noBareRel_ds78 : noBareRelLabelProg ds78 = true := by
  t_kernel_rfl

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

x64_check_shard_local chk83 := ds83 with enc83
  on shippedAriscaImg using shippedAriscaMeta at 83
public theorem abiClean_ds83 : abiClean ds83 = true := by t_kernel_rfl
public theorem noBareRel_ds83 : noBareRelLabelProg ds83 = true := by
  t_kernel_rfl

x64_check_shard_local chk84 := ds84 with enc84
  on shippedAriscaImg using shippedAriscaMeta at 84
public theorem abiClean_ds84 : abiClean ds84 = true := by t_kernel_rfl
public theorem noBareRel_ds84 : noBareRelLabelProg ds84 = true := by
  t_kernel_rfl

x64_check_shard_local chk85 := ds85 with enc85
  on shippedAriscaImg using shippedAriscaMeta at 85
public theorem abiClean_ds85 : abiClean ds85 = true := by t_kernel_rfl
public theorem noBareRel_ds85 : noBareRelLabelProg ds85 = true := by
  t_kernel_rfl

x64_check_shard_local chk86 := ds86 with enc86
  on shippedAriscaImg using shippedAriscaMeta at 86
public theorem abiClean_ds86 : abiClean ds86 = true := by t_kernel_rfl
public theorem noBareRel_ds86 : noBareRelLabelProg ds86 = true := by
  t_kernel_rfl

x64_check_shard_local chk87 := ds87 with enc87
  on shippedAriscaImg using shippedAriscaMeta at 87
public theorem abiClean_ds87 : abiClean ds87 = true := by t_kernel_rfl
public theorem noBareRel_ds87 : noBareRelLabelProg ds87 = true := by
  t_kernel_rfl

x64_check_shard_local chk88 := ds88 with enc88
  on shippedAriscaImg using shippedAriscaMeta at 88
public theorem abiClean_ds88 : abiClean ds88 = true := by t_kernel_rfl
public theorem noBareRel_ds88 : noBareRelLabelProg ds88 = true := by
  t_kernel_rfl

x64_check_shard_local chk89 := ds89 with enc89
  on shippedAriscaImg using shippedAriscaMeta at 89
public theorem abiClean_ds89 : abiClean ds89 = true := by t_kernel_rfl
public theorem noBareRel_ds89 : noBareRelLabelProg ds89 = true := by
  t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
