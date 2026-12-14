/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG2
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG3
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksH
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG2
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG3
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksH

/-! # Pass-1 Sketch Shard 1/2 for Amd64 `NativeAriscaWasm` (`ds71..ds150`) -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_sketch_shard sk71 := ds71
x64_sketch_shard sk72 := ds72
x64_sketch_shard sk73 := ds73
x64_sketch_shard sk74 := ds74
x64_sketch_shard sk75 := ds75
x64_sketch_shard sk76 := ds76
x64_sketch_shard sk77 := ds77
x64_sketch_shard sk78 := ds78
x64_sketch_shard sk79 := ds79
x64_sketch_shard sk80 := ds80
x64_sketch_shard sk81 := ds81
x64_sketch_shard sk82 := ds82
x64_sketch_shard sk83 := ds83
x64_sketch_shard sk84 := ds84
x64_sketch_shard sk85 := ds85
x64_sketch_shard sk86 := ds86
x64_sketch_shard sk87 := ds87
x64_sketch_shard sk88 := ds88
x64_sketch_shard sk89 := ds89
x64_sketch_shard sk90 := ds90
x64_sketch_shard sk91 := ds91
x64_sketch_shard sk92 := ds92
x64_sketch_shard sk93 := ds93
x64_sketch_shard sk94 := ds94
x64_sketch_shard sk95 := ds95
x64_sketch_shard sk96 := ds96
x64_sketch_shard sk97 := ds97
x64_sketch_shard sk98 := ds98
x64_sketch_shard sk99 := ds99
x64_sketch_shard sk100 := ds100
x64_sketch_shard sk101 := ds101
x64_sketch_shard sk102 := ds102
x64_sketch_shard sk103 := ds103
x64_sketch_shard sk104 := ds104
x64_sketch_shard sk105 := ds105
x64_sketch_shard sk106 := ds106
x64_sketch_shard sk107 := ds107
x64_sketch_shard sk108 := ds108
x64_sketch_shard sk109 := ds109
x64_sketch_shard sk110 := ds110
x64_sketch_shard sk111 := ds111
x64_sketch_shard sk112 := ds112
x64_sketch_shard sk113 := ds113
x64_sketch_shard sk114 := ds114
x64_sketch_shard sk115 := ds115
x64_sketch_shard sk116 := ds116
x64_sketch_shard sk117 := ds117
x64_sketch_shard sk118 := ds118
x64_sketch_shard sk119 := ds119
x64_sketch_shard sk120 := ds120
x64_sketch_shard sk121 := ds121
x64_sketch_shard sk122 := ds122
x64_sketch_shard sk123 := ds123
x64_sketch_shard sk124 := ds124
x64_sketch_shard sk125 := ds125
x64_sketch_shard sk126 := ds126
x64_sketch_shard sk127 := ds127
x64_sketch_shard sk128 := ds128
x64_sketch_shard sk129 := ds129
x64_sketch_shard sk130 := ds130
x64_sketch_shard sk131 := ds131
x64_sketch_shard sk132 := ds132
x64_sketch_shard sk133 := ds133
x64_sketch_shard sk134 := ds134
x64_sketch_shard sk135 := ds135
x64_sketch_shard sk136 := ds136
x64_sketch_shard sk137 := ds137
x64_sketch_shard sk138 := ds138
x64_sketch_shard sk139 := ds139
x64_sketch_shard sk140 := ds140
x64_sketch_shard sk141 := ds141
x64_sketch_shard sk142 := ds142
x64_sketch_shard sk143 := ds143
x64_sketch_shard sk144 := ds144
x64_sketch_shard sk145 := ds145
x64_sketch_shard sk146 := ds146
x64_sketch_shard sk147 := ds147
x64_sketch_shard sk148 := ds148
x64_sketch_shard sk149 := ds149
x64_sketch_shard sk150 := ds150

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
