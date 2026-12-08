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

/-! # Pass-2 Encode Shard 26/40 for Amd64 `NativeAriscaWasm` -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_encode_shard enc99 := ds99 from shippedAriscaMeta at 99
x64_encode_shard enc100 := ds100 from shippedAriscaMeta at 100
x64_encode_shard enc101 := ds101 from shippedAriscaMeta at 101
x64_encode_shard enc102 := ds102 from shippedAriscaMeta at 102

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
