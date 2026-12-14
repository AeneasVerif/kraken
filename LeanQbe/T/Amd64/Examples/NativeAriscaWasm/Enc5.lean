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

/-! # Pass-2 Encode Shard 5/8 for Amd64 `NativeAriscaWasm` (`ds90..ds109`) -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck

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

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
