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
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc6
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG3
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc6
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit

/-! # Pass-3 Kernel Validation Shard 6/8 for Amd64 `NativeAriscaWasm` (`ds110..ds129`) -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheck

x64_check_shard_local chk110 := ds110 with enc110
  on shippedAriscaImg using shippedAriscaMeta at 110
public theorem abiClean_ds110 : abiClean ds110 = true := by t_kernel_rfl
public theorem noBareRel_ds110 : noBareRelLabelProg ds110 = true := by
  t_kernel_rfl

x64_check_shard_local chk111 := ds111 with enc111
  on shippedAriscaImg using shippedAriscaMeta at 111
public theorem abiClean_ds111 : abiClean ds111 = true := by t_kernel_rfl
public theorem noBareRel_ds111 : noBareRelLabelProg ds111 = true := by
  t_kernel_rfl

x64_check_shard_local chk112 := ds112 with enc112
  on shippedAriscaImg using shippedAriscaMeta at 112
public theorem abiClean_ds112 : abiClean ds112 = true := by t_kernel_rfl
public theorem noBareRel_ds112 : noBareRelLabelProg ds112 = true := by
  t_kernel_rfl

x64_check_shard_local chk113 := ds113 with enc113
  on shippedAriscaImg using shippedAriscaMeta at 113
public theorem abiClean_ds113 : abiClean ds113 = true := by t_kernel_rfl
public theorem noBareRel_ds113 : noBareRelLabelProg ds113 = true := by
  t_kernel_rfl

x64_check_shard_local chk114 := ds114 with enc114
  on shippedAriscaImg using shippedAriscaMeta at 114
public theorem abiClean_ds114 : abiClean ds114 = true := by t_kernel_rfl
public theorem noBareRel_ds114 : noBareRelLabelProg ds114 = true := by
  t_kernel_rfl

x64_check_shard_local chk115 := ds115 with enc115
  on shippedAriscaImg using shippedAriscaMeta at 115
public theorem abiClean_ds115 : abiClean ds115 = true := by t_kernel_rfl
public theorem noBareRel_ds115 : noBareRelLabelProg ds115 = true := by
  t_kernel_rfl

x64_check_shard_local chk116 := ds116 with enc116
  on shippedAriscaImg using shippedAriscaMeta at 116
public theorem abiClean_ds116 : abiClean ds116 = true := by t_kernel_rfl
public theorem noBareRel_ds116 : noBareRelLabelProg ds116 = true := by
  t_kernel_rfl

x64_check_shard_local chk117 := ds117 with enc117
  on shippedAriscaImg using shippedAriscaMeta at 117
public theorem abiClean_ds117 : abiClean ds117 = true := by t_kernel_rfl
public theorem noBareRel_ds117 : noBareRelLabelProg ds117 = true := by
  t_kernel_rfl

x64_check_shard_local chk118 := ds118 with enc118
  on shippedAriscaImg using shippedAriscaMeta at 118
public theorem abiClean_ds118 : abiClean ds118 = true := by t_kernel_rfl
public theorem noBareRel_ds118 : noBareRelLabelProg ds118 = true := by
  t_kernel_rfl

x64_check_shard_local chk119 := ds119 with enc119
  on shippedAriscaImg using shippedAriscaMeta at 119
public theorem abiClean_ds119 : abiClean ds119 = true := by t_kernel_rfl
public theorem noBareRel_ds119 : noBareRelLabelProg ds119 = true := by
  t_kernel_rfl

x64_check_shard_local chk120 := ds120 with enc120
  on shippedAriscaImg using shippedAriscaMeta at 120
public theorem abiClean_ds120 : abiClean ds120 = true := by t_kernel_rfl
public theorem noBareRel_ds120 : noBareRelLabelProg ds120 = true := by
  t_kernel_rfl

x64_check_shard_local chk121 := ds121 with enc121
  on shippedAriscaImg using shippedAriscaMeta at 121
public theorem abiClean_ds121 : abiClean ds121 = true := by t_kernel_rfl
public theorem noBareRel_ds121 : noBareRelLabelProg ds121 = true := by
  t_kernel_rfl

x64_check_shard_local chk122 := ds122 with enc122
  on shippedAriscaImg using shippedAriscaMeta at 122
public theorem abiClean_ds122 : abiClean ds122 = true := by t_kernel_rfl
public theorem noBareRel_ds122 : noBareRelLabelProg ds122 = true := by
  t_kernel_rfl

x64_check_shard_local chk123 := ds123 with enc123
  on shippedAriscaImg using shippedAriscaMeta at 123
public theorem abiClean_ds123 : abiClean ds123 = true := by t_kernel_rfl
public theorem noBareRel_ds123 : noBareRelLabelProg ds123 = true := by
  t_kernel_rfl

x64_check_shard_local chk124 := ds124 with enc124
  on shippedAriscaImg using shippedAriscaMeta at 124
public theorem abiClean_ds124 : abiClean ds124 = true := by t_kernel_rfl
public theorem noBareRel_ds124 : noBareRelLabelProg ds124 = true := by
  t_kernel_rfl

x64_check_shard_local chk125 := ds125 with enc125
  on shippedAriscaImg using shippedAriscaMeta at 125
public theorem abiClean_ds125 : abiClean ds125 = true := by t_kernel_rfl
public theorem noBareRel_ds125 : noBareRelLabelProg ds125 = true := by
  t_kernel_rfl

x64_check_shard_local chk126 := ds126 with enc126
  on shippedAriscaImg using shippedAriscaMeta at 126
public theorem abiClean_ds126 : abiClean ds126 = true := by t_kernel_rfl
public theorem noBareRel_ds126 : noBareRelLabelProg ds126 = true := by
  t_kernel_rfl

x64_check_shard_local chk127 := ds127 with enc127
  on shippedAriscaImg using shippedAriscaMeta at 127
public theorem abiClean_ds127 : abiClean ds127 = true := by t_kernel_rfl
public theorem noBareRel_ds127 : noBareRelLabelProg ds127 = true := by
  t_kernel_rfl

x64_check_shard_local chk128 := ds128 with enc128
  on shippedAriscaImg using shippedAriscaMeta at 128
public theorem abiClean_ds128 : abiClean ds128 = true := by t_kernel_rfl
public theorem noBareRel_ds128 : noBareRelLabelProg ds128 = true := by
  t_kernel_rfl

x64_check_shard_local chk129 := ds129 with enc129
  on shippedAriscaImg using shippedAriscaMeta at 129
public theorem abiClean_ds129 : abiClean ds129 = true := by t_kernel_rfl
public theorem noBareRel_ds129 : noBareRelLabelProg ds129 = true := by
  t_kernel_rfl

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
