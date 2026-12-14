/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG2
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG2
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta

/-! # Pass-2 Encode Shard 4/8 for Amd64 `NativeAriscaWasm` (`ds71..ds89`) -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_encode_shard enc71 := ds71 from shippedAriscaMeta at 71
x64_encode_shard enc72 := ds72 from shippedAriscaMeta at 72
x64_encode_shard enc73 := ds73 from shippedAriscaMeta at 73
x64_encode_shard enc74 := ds74 from shippedAriscaMeta at 74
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

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
