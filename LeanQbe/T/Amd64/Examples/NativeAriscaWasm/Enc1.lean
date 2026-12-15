/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Chunks
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Chunks
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta

/-! # Pass-2 Encode Shard 1/2 for Amd64 `NativeAriscaWasm` (`ds75..ds150`) -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_encode_shard enc75 := ds75 from shippedAriscaMeta at 75
x64_encode_shard enc76 := ds76 from shippedAriscaMeta at 76
x64_encode_shard enc77 := ds77 from shippedAriscaMeta at 77
x64_encode_shard enc78 := ds78 from shippedAriscaMeta at 78
x64_encode_shard enc79 := ds79 from shippedAriscaMeta at 79
x64_encode_shard enc80 := ds80 from shippedAriscaMeta at 80
x64_encode_shard enc81 := ds81 from shippedAriscaMeta at 81
x64_encode_shard enc82 := ds82 from shippedAriscaMeta at 82
x64_encode_shard enc83 := ds83 from shippedAriscaMeta at 83
x64_encode_shard enc84 := ds84 from shippedAriscaMeta at 84
x64_encode_shard enc85 := ds85 from shippedAriscaMeta at 85
x64_encode_shard enc86 := ds86 from shippedAriscaMeta at 86
x64_encode_shard enc87 := ds87 from shippedAriscaMeta at 87
x64_encode_shard enc88 := ds88 from shippedAriscaMeta at 88
x64_encode_shard enc89 := ds89 from shippedAriscaMeta at 89
x64_encode_shard enc90 := ds90 from shippedAriscaMeta at 90
x64_encode_shard enc91 := ds91 from shippedAriscaMeta at 91
x64_encode_shard enc92 := ds92 from shippedAriscaMeta at 92
x64_encode_shard enc93 := ds93 from shippedAriscaMeta at 93
x64_encode_shard enc94 := ds94 from shippedAriscaMeta at 94
x64_encode_shard enc95 := ds95 from shippedAriscaMeta at 95
x64_encode_shard enc96 := ds96 from shippedAriscaMeta at 96
x64_encode_shard enc97 := ds97 from shippedAriscaMeta at 97
x64_encode_shard enc98 := ds98 from shippedAriscaMeta at 98
x64_encode_shard enc99 := ds99 from shippedAriscaMeta at 99
x64_encode_shard enc100 := ds100 from shippedAriscaMeta at 100
x64_encode_shard enc101 := ds101 from shippedAriscaMeta at 101
x64_encode_shard enc102 := ds102 from shippedAriscaMeta at 102
x64_encode_shard enc103 := ds103 from shippedAriscaMeta at 103
x64_encode_shard enc104 := ds104 from shippedAriscaMeta at 104
x64_encode_shard enc105 := ds105 from shippedAriscaMeta at 105
x64_encode_shard enc106 := ds106 from shippedAriscaMeta at 106
x64_encode_shard enc107 := ds107 from shippedAriscaMeta at 107
x64_encode_shard enc108 := ds108 from shippedAriscaMeta at 108
x64_encode_shard enc109 := ds109 from shippedAriscaMeta at 109
x64_encode_shard enc110 := ds110 from shippedAriscaMeta at 110
x64_encode_shard enc111 := ds111 from shippedAriscaMeta at 111
x64_encode_shard enc112 := ds112 from shippedAriscaMeta at 112
x64_encode_shard enc113 := ds113 from shippedAriscaMeta at 113
x64_encode_shard enc114 := ds114 from shippedAriscaMeta at 114
x64_encode_shard enc115 := ds115 from shippedAriscaMeta at 115
x64_encode_shard enc116 := ds116 from shippedAriscaMeta at 116
x64_encode_shard enc117 := ds117 from shippedAriscaMeta at 117
x64_encode_shard enc118 := ds118 from shippedAriscaMeta at 118
x64_encode_shard enc119 := ds119 from shippedAriscaMeta at 119
x64_encode_shard enc120 := ds120 from shippedAriscaMeta at 120
x64_encode_shard enc121 := ds121 from shippedAriscaMeta at 121
x64_encode_shard enc122 := ds122 from shippedAriscaMeta at 122
x64_encode_shard enc123 := ds123 from shippedAriscaMeta at 123
x64_encode_shard enc124 := ds124 from shippedAriscaMeta at 124
x64_encode_shard enc125 := ds125 from shippedAriscaMeta at 125
x64_encode_shard enc126 := ds126 from shippedAriscaMeta at 126
x64_encode_shard enc127 := ds127 from shippedAriscaMeta at 127
x64_encode_shard enc128 := ds128 from shippedAriscaMeta at 128
x64_encode_shard enc129 := ds129 from shippedAriscaMeta at 129
x64_encode_shard enc130 := ds130 from shippedAriscaMeta at 130
x64_encode_shard enc131 := ds131 from shippedAriscaMeta at 131
x64_encode_shard enc132 := ds132 from shippedAriscaMeta at 132
x64_encode_shard enc133 := ds133 from shippedAriscaMeta at 133
x64_encode_shard enc134 := ds134 from shippedAriscaMeta at 134
x64_encode_shard enc135 := ds135 from shippedAriscaMeta at 135
x64_encode_shard enc136 := ds136 from shippedAriscaMeta at 136
x64_encode_shard enc137 := ds137 from shippedAriscaMeta at 137
x64_encode_shard enc138 := ds138 from shippedAriscaMeta at 138
x64_encode_shard enc139 := ds139 from shippedAriscaMeta at 139
x64_encode_shard enc140 := ds140 from shippedAriscaMeta at 140
x64_encode_shard enc141 := ds141 from shippedAriscaMeta at 141
x64_encode_shard enc142 := ds142 from shippedAriscaMeta at 142
x64_encode_shard enc143 := ds143 from shippedAriscaMeta at 143
x64_encode_shard enc144 := ds144 from shippedAriscaMeta at 144
x64_encode_shard enc145 := ds145 from shippedAriscaMeta at 145
x64_encode_shard enc146 := ds146 from shippedAriscaMeta at 146
x64_encode_shard enc147 := ds147 from shippedAriscaMeta at 147
x64_encode_shard enc148 := ds148 from shippedAriscaMeta at 148
x64_encode_shard enc149 := ds149 from shippedAriscaMeta at 149
x64_encode_shard enc150 := ds150 from shippedAriscaMeta at 150

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
