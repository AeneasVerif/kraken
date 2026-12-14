/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG3
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksH
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG3
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksH
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta

/-! # Pass-2 Encode Shard 7/8 for Amd64 `NativeAriscaWasm` (`ds130..ds150`) -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck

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
