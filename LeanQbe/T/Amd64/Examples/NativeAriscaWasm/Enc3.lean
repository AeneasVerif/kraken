/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG1
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG1
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta

/-! # Pass-2 Encode Shard 3/8 for Amd64 `NativeAriscaWasm` (`ds54..ds70`) -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_encode_shard enc54 := ds54 from shippedAriscaMeta at 54
x64_encode_shard enc55 := ds55 from shippedAriscaMeta at 55
x64_encode_shard enc56 := ds56 from shippedAriscaMeta at 56
x64_encode_shard enc57 := ds57 from shippedAriscaMeta at 57
x64_encode_shard enc58 := ds58 from shippedAriscaMeta at 58
x64_encode_shard enc59 := ds59 from shippedAriscaMeta at 59
x64_encode_shard enc60 := ds60 from shippedAriscaMeta at 60
x64_encode_shard enc61 := ds61 from shippedAriscaMeta at 61
x64_encode_shard enc62 := ds62 from shippedAriscaMeta at 62
x64_encode_shard enc63 := ds63 from shippedAriscaMeta at 63
x64_encode_shard enc64 := ds64 from shippedAriscaMeta at 64
x64_encode_shard enc65 := ds65 from shippedAriscaMeta at 65
x64_encode_shard enc66 := ds66 from shippedAriscaMeta at 66
x64_encode_shard enc67 := ds67 from shippedAriscaMeta at 67
x64_encode_shard enc68 := ds68 from shippedAriscaMeta at 68
x64_encode_shard enc69 := ds69 from shippedAriscaMeta at 69
x64_encode_shard enc70 := ds70 from shippedAriscaMeta at 70

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
