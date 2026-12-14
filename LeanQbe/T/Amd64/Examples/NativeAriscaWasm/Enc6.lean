/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG3
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG3
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta

/-! # Pass-2 Encode Shard 6/8 for Amd64 `NativeAriscaWasm` (`ds110..ds129`) -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck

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

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
