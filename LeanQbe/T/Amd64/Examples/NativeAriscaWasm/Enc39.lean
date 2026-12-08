/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksH
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksH
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta

/-! # Pass-2 Encode Shard 39/40 for Amd64 `NativeAriscaWasm` -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_encode_shard enc148 := ds148 from shippedAriscaMeta at 148
x64_encode_shard enc149 := ds149 from shippedAriscaMeta at 149
x64_encode_shard enc150 := ds150 from shippedAriscaMeta at 150

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
