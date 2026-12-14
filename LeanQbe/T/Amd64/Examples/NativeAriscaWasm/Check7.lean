/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheckElab
public import LeanQbe.T.Amd64.Native.AbiClean
public import LeanQbe.T.Amd64.Native.ByteSemDecode
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG3
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksH
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc7
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG3
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksH
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc7
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit

/-! # Pass-3 Kernel Validation Shard 7/8 for Amd64 `NativeAriscaWasm` (`ds130..ds150`) -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheck

x64_check_shard_local chk130 := ds130 with enc130
  on shippedAriscaImg using shippedAriscaMeta at 130
public theorem abiClean_ds130 : abiClean ds130 = true := by t_kernel_rfl
public theorem noBareRel_ds130 : noBareRelLabelProg ds130 = true := by
  t_kernel_rfl

x64_check_shard_local chk131 := ds131 with enc131
  on shippedAriscaImg using shippedAriscaMeta at 131
public theorem abiClean_ds131 : abiClean ds131 = true := by t_kernel_rfl
public theorem noBareRel_ds131 : noBareRelLabelProg ds131 = true := by
  t_kernel_rfl

x64_check_shard_local chk132 := ds132 with enc132
  on shippedAriscaImg using shippedAriscaMeta at 132
public theorem abiClean_ds132 : abiClean ds132 = true := by t_kernel_rfl
public theorem noBareRel_ds132 : noBareRelLabelProg ds132 = true := by
  t_kernel_rfl

x64_check_shard_local chk133 := ds133 with enc133
  on shippedAriscaImg using shippedAriscaMeta at 133
public theorem abiClean_ds133 : abiClean ds133 = true := by t_kernel_rfl
public theorem noBareRel_ds133 : noBareRelLabelProg ds133 = true := by
  t_kernel_rfl

x64_check_shard_local chk134 := ds134 with enc134
  on shippedAriscaImg using shippedAriscaMeta at 134
public theorem abiClean_ds134 : abiClean ds134 = true := by t_kernel_rfl
public theorem noBareRel_ds134 : noBareRelLabelProg ds134 = true := by
  t_kernel_rfl

x64_check_shard_local chk135 := ds135 with enc135
  on shippedAriscaImg using shippedAriscaMeta at 135
public theorem abiClean_ds135 : abiClean ds135 = true := by t_kernel_rfl
public theorem noBareRel_ds135 : noBareRelLabelProg ds135 = true := by
  t_kernel_rfl

x64_check_shard_local chk136 := ds136 with enc136
  on shippedAriscaImg using shippedAriscaMeta at 136
public theorem abiClean_ds136 : abiClean ds136 = true := by t_kernel_rfl
public theorem noBareRel_ds136 : noBareRelLabelProg ds136 = true := by
  t_kernel_rfl

x64_check_shard_local chk137 := ds137 with enc137
  on shippedAriscaImg using shippedAriscaMeta at 137
public theorem abiClean_ds137 : abiClean ds137 = true := by t_kernel_rfl
public theorem noBareRel_ds137 : noBareRelLabelProg ds137 = true := by
  t_kernel_rfl

x64_check_shard_local chk138 := ds138 with enc138
  on shippedAriscaImg using shippedAriscaMeta at 138
public theorem abiClean_ds138 : abiClean ds138 = true := by t_kernel_rfl
public theorem noBareRel_ds138 : noBareRelLabelProg ds138 = true := by
  t_kernel_rfl

x64_check_shard_local chk139 := ds139 with enc139
  on shippedAriscaImg using shippedAriscaMeta at 139
public theorem abiClean_ds139 : abiClean ds139 = true := by t_kernel_rfl
public theorem noBareRel_ds139 : noBareRelLabelProg ds139 = true := by
  t_kernel_rfl

x64_check_shard_local chk140 := ds140 with enc140
  on shippedAriscaImg using shippedAriscaMeta at 140
public theorem abiClean_ds140 : abiClean ds140 = true := by t_kernel_rfl
public theorem noBareRel_ds140 : noBareRelLabelProg ds140 = true := by
  t_kernel_rfl

x64_check_shard_local chk141 := ds141 with enc141
  on shippedAriscaImg using shippedAriscaMeta at 141
public theorem abiClean_ds141 : abiClean ds141 = true := by t_kernel_rfl
public theorem noBareRel_ds141 : noBareRelLabelProg ds141 = true := by
  t_kernel_rfl

x64_check_shard_local chk142 := ds142 with enc142
  on shippedAriscaImg using shippedAriscaMeta at 142
public theorem abiClean_ds142 : abiClean ds142 = true := by t_kernel_rfl
public theorem noBareRel_ds142 : noBareRelLabelProg ds142 = true := by
  t_kernel_rfl

x64_check_shard_local chk143 := ds143 with enc143
  on shippedAriscaImg using shippedAriscaMeta at 143
public theorem abiClean_ds143 : abiClean ds143 = true := by t_kernel_rfl
public theorem noBareRel_ds143 : noBareRelLabelProg ds143 = true := by
  t_kernel_rfl

x64_check_shard_local chk144 := ds144 with enc144
  on shippedAriscaImg using shippedAriscaMeta at 144
public theorem abiClean_ds144 : abiClean ds144 = true := by t_kernel_rfl
public theorem noBareRel_ds144 : noBareRelLabelProg ds144 = true := by
  t_kernel_rfl

x64_check_shard_local chk145 := ds145 with enc145
  on shippedAriscaImg using shippedAriscaMeta at 145
public theorem abiClean_ds145 : abiClean ds145 = true := by t_kernel_rfl
public theorem noBareRel_ds145 : noBareRelLabelProg ds145 = true := by
  t_kernel_rfl

x64_check_shard_local chk146 := ds146 with enc146
  on shippedAriscaImg using shippedAriscaMeta at 146
public theorem abiClean_ds146 : abiClean ds146 = true := by t_kernel_rfl
public theorem noBareRel_ds146 : noBareRelLabelProg ds146 = true := by
  t_kernel_rfl

x64_check_shard_local chk147 := ds147 with enc147
  on shippedAriscaImg using shippedAriscaMeta at 147
public theorem abiClean_ds147 : abiClean ds147 = true := by t_kernel_rfl
public theorem noBareRel_ds147 : noBareRelLabelProg ds147 = true := by
  t_kernel_rfl

x64_check_shard_local chk148 := ds148 with enc148
  on shippedAriscaImg using shippedAriscaMeta at 148
public theorem abiClean_ds148 : abiClean ds148 = true := by t_kernel_rfl
public theorem noBareRel_ds148 : noBareRelLabelProg ds148 = true := by
  t_kernel_rfl

x64_check_shard_local chk149 := ds149 with enc149
  on shippedAriscaImg using shippedAriscaMeta at 149
public theorem abiClean_ds149 : abiClean ds149 = true := by t_kernel_rfl
public theorem noBareRel_ds149 : noBareRelLabelProg ds149 = true := by
  t_kernel_rfl

x64_check_shard_local chk150 := ds150 with enc150
  on shippedAriscaImg using shippedAriscaMeta at 150
public theorem abiClean_ds150 : abiClean ds150 = true := by t_kernel_rfl
public theorem noBareRel_ds150 : noBareRelLabelProg ds150 = true := by
  t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
