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

/-! # Pass-2 Encode Shard 2/8 for Amd64 `NativeAriscaWasm` (`ds37..ds53`) -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_encode_shard enc37 := ds37 from shippedAriscaMeta at 37
x64_encode_shard enc38 := ds38 from shippedAriscaMeta at 38
x64_encode_shard enc39 := ds39 from shippedAriscaMeta at 39
x64_encode_shard enc40 := ds40 from shippedAriscaMeta at 40
x64_encode_shard enc41 := ds41 from shippedAriscaMeta at 41
x64_encode_shard enc42 := ds42 from shippedAriscaMeta at 42
x64_encode_shard enc43 := ds43 from shippedAriscaMeta at 43
x64_encode_shard enc44 := ds44 from shippedAriscaMeta at 44
x64_encode_shard enc45 := ds45 from shippedAriscaMeta at 45
x64_encode_shard enc46 := ds46 from shippedAriscaMeta at 46
x64_encode_shard enc47 := ds47 from shippedAriscaMeta at 47
x64_encode_shard enc48 := ds48 from shippedAriscaMeta at 48
x64_encode_shard enc49 := ds49 from shippedAriscaMeta at 49
x64_encode_shard enc50 := ds50 from shippedAriscaMeta at 50
x64_encode_shard enc51 := ds51 from shippedAriscaMeta at 51
x64_encode_shard enc52 := ds52 from shippedAriscaMeta at 52
x64_encode_shard enc53 := ds53 from shippedAriscaMeta at 53

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
