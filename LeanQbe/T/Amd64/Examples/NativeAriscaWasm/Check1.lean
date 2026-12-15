/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheckElab
public import LeanQbe.T.Amd64.Native.AbiClean
public import LeanQbe.T.Amd64.Native.ByteSemDecode
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Chunks
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc1
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit
import LeanQbe.T.FlatLemmas
meta import Lean
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Chunks
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Enc1
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Lit

/-! # Pass-3 Kernel Validation Shard 1/2 for Amd64 `NativeAriscaWasm` (`ds75..ds150`) -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.LocalCheck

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

x64_check_shard_local chk90 := ds90 with enc90
  on shippedAriscaImg using shippedAriscaMeta at 90
public theorem abiClean_ds90 : abiClean ds90 = true := by t_kernel_rfl
public theorem noBareRel_ds90 : noBareRelLabelProg ds90 = true := by
  t_kernel_rfl

x64_check_shard_local chk91 := ds91 with enc91
  on shippedAriscaImg using shippedAriscaMeta at 91
public theorem abiClean_ds91 : abiClean ds91 = true := by t_kernel_rfl
public theorem noBareRel_ds91 : noBareRelLabelProg ds91 = true := by
  t_kernel_rfl

x64_check_shard_local chk92 := ds92 with enc92
  on shippedAriscaImg using shippedAriscaMeta at 92
public theorem abiClean_ds92 : abiClean ds92 = true := by t_kernel_rfl
public theorem noBareRel_ds92 : noBareRelLabelProg ds92 = true := by
  t_kernel_rfl

x64_check_shard_local chk93 := ds93 with enc93
  on shippedAriscaImg using shippedAriscaMeta at 93
public theorem abiClean_ds93 : abiClean ds93 = true := by t_kernel_rfl
public theorem noBareRel_ds93 : noBareRelLabelProg ds93 = true := by
  t_kernel_rfl

x64_check_shard_local chk94 := ds94 with enc94
  on shippedAriscaImg using shippedAriscaMeta at 94
public theorem abiClean_ds94 : abiClean ds94 = true := by t_kernel_rfl
public theorem noBareRel_ds94 : noBareRelLabelProg ds94 = true := by
  t_kernel_rfl

x64_check_shard_local chk95 := ds95 with enc95
  on shippedAriscaImg using shippedAriscaMeta at 95
public theorem abiClean_ds95 : abiClean ds95 = true := by t_kernel_rfl
public theorem noBareRel_ds95 : noBareRelLabelProg ds95 = true := by
  t_kernel_rfl

x64_check_shard_local chk96 := ds96 with enc96
  on shippedAriscaImg using shippedAriscaMeta at 96
public theorem abiClean_ds96 : abiClean ds96 = true := by t_kernel_rfl
public theorem noBareRel_ds96 : noBareRelLabelProg ds96 = true := by
  t_kernel_rfl

x64_check_shard_local chk97 := ds97 with enc97
  on shippedAriscaImg using shippedAriscaMeta at 97
public theorem abiClean_ds97 : abiClean ds97 = true := by t_kernel_rfl
public theorem noBareRel_ds97 : noBareRelLabelProg ds97 = true := by
  t_kernel_rfl

x64_check_shard_local chk98 := ds98 with enc98
  on shippedAriscaImg using shippedAriscaMeta at 98
public theorem abiClean_ds98 : abiClean ds98 = true := by t_kernel_rfl
public theorem noBareRel_ds98 : noBareRelLabelProg ds98 = true := by
  t_kernel_rfl

x64_check_shard_local chk99 := ds99 with enc99
  on shippedAriscaImg using shippedAriscaMeta at 99
public theorem abiClean_ds99 : abiClean ds99 = true := by t_kernel_rfl
public theorem noBareRel_ds99 : noBareRelLabelProg ds99 = true := by
  t_kernel_rfl

x64_check_shard_local chk100 := ds100 with enc100
  on shippedAriscaImg using shippedAriscaMeta at 100
public theorem abiClean_ds100 : abiClean ds100 = true := by t_kernel_rfl
public theorem noBareRel_ds100 : noBareRelLabelProg ds100 = true := by
  t_kernel_rfl

x64_check_shard_local chk101 := ds101 with enc101
  on shippedAriscaImg using shippedAriscaMeta at 101
public theorem abiClean_ds101 : abiClean ds101 = true := by t_kernel_rfl
public theorem noBareRel_ds101 : noBareRelLabelProg ds101 = true := by
  t_kernel_rfl

x64_check_shard_local chk102 := ds102 with enc102
  on shippedAriscaImg using shippedAriscaMeta at 102
public theorem abiClean_ds102 : abiClean ds102 = true := by t_kernel_rfl
public theorem noBareRel_ds102 : noBareRelLabelProg ds102 = true := by
  t_kernel_rfl

x64_check_shard_local chk103 := ds103 with enc103
  on shippedAriscaImg using shippedAriscaMeta at 103
public theorem abiClean_ds103 : abiClean ds103 = true := by t_kernel_rfl
public theorem noBareRel_ds103 : noBareRelLabelProg ds103 = true := by
  t_kernel_rfl

x64_check_shard_local chk104 := ds104 with enc104
  on shippedAriscaImg using shippedAriscaMeta at 104
public theorem abiClean_ds104 : abiClean ds104 = true := by t_kernel_rfl
public theorem noBareRel_ds104 : noBareRelLabelProg ds104 = true := by
  t_kernel_rfl

x64_check_shard_local chk105 := ds105 with enc105
  on shippedAriscaImg using shippedAriscaMeta at 105
public theorem abiClean_ds105 : abiClean ds105 = true := by t_kernel_rfl
public theorem noBareRel_ds105 : noBareRelLabelProg ds105 = true := by
  t_kernel_rfl

x64_check_shard_local chk106 := ds106 with enc106
  on shippedAriscaImg using shippedAriscaMeta at 106
public theorem abiClean_ds106 : abiClean ds106 = true := by t_kernel_rfl
public theorem noBareRel_ds106 : noBareRelLabelProg ds106 = true := by
  t_kernel_rfl

x64_check_shard_local chk107 := ds107 with enc107
  on shippedAriscaImg using shippedAriscaMeta at 107
public theorem abiClean_ds107 : abiClean ds107 = true := by t_kernel_rfl
public theorem noBareRel_ds107 : noBareRelLabelProg ds107 = true := by
  t_kernel_rfl

x64_check_shard_local chk108 := ds108 with enc108
  on shippedAriscaImg using shippedAriscaMeta at 108
public theorem abiClean_ds108 : abiClean ds108 = true := by t_kernel_rfl
public theorem noBareRel_ds108 : noBareRelLabelProg ds108 = true := by
  t_kernel_rfl

x64_check_shard_local chk109 := ds109 with enc109
  on shippedAriscaImg using shippedAriscaMeta at 109
public theorem abiClean_ds109 : abiClean ds109 = true := by t_kernel_rfl
public theorem noBareRel_ds109 : noBareRelLabelProg ds109 = true := by
  t_kernel_rfl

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
