/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG0
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG0
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta

/-! # Pass-2 Encode Shard 1/8 for Amd64 `NativeAriscaWasm` (`ds19..ds36`) -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_encode_shard enc19 := ds19 from shippedAriscaMeta at 19
x64_encode_shard enc20 := ds20 from shippedAriscaMeta at 20
x64_encode_shard enc21 := ds21 from shippedAriscaMeta at 21
x64_encode_shard enc22 := ds22 from shippedAriscaMeta at 22
x64_encode_shard enc23 := ds23 from shippedAriscaMeta at 23
x64_encode_shard enc24 := ds24 from shippedAriscaMeta at 24
x64_encode_shard enc25 := ds25 from shippedAriscaMeta at 25
x64_encode_shard enc26 := ds26 from shippedAriscaMeta at 26
x64_encode_shard enc27 := ds27 from shippedAriscaMeta at 27
x64_encode_shard enc28 := ds28 from shippedAriscaMeta at 28
x64_encode_shard enc29 := ds29 from shippedAriscaMeta at 29
x64_encode_shard enc30 := ds30 from shippedAriscaMeta at 30
x64_encode_shard enc31 := ds31 from shippedAriscaMeta at 31
x64_encode_shard enc32 := ds32 from shippedAriscaMeta at 32
x64_encode_shard enc33 := ds33 from shippedAriscaMeta at 33
x64_encode_shard enc34 := ds34 from shippedAriscaMeta at 34
x64_encode_shard enc35 := ds35 from shippedAriscaMeta at 35
x64_encode_shard enc36 := ds36 from shippedAriscaMeta at 36

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
