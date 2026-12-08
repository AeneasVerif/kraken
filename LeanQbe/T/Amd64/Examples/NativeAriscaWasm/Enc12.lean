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

/-! # Pass-2 Encode Shard 12/40 for Amd64 `NativeAriscaWasm` -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_encode_shard enc45 := ds45 from shippedAriscaMeta at 45
x64_encode_shard enc46 := ds46 from shippedAriscaMeta at 46
x64_encode_shard enc47 := ds47 from shippedAriscaMeta at 47
x64_encode_shard enc48 := ds48 from shippedAriscaMeta at 48

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
