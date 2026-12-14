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

/-! # Pass-2 Encode Shard 0/8 for Amd64 `NativeAriscaWasm` (`ds0..ds18`) -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_encode_shard enc0 := ds0 from shippedAriscaMeta at 0
x64_encode_shard enc1 := ds1 from shippedAriscaMeta at 1
x64_encode_shard enc2 := ds2 from shippedAriscaMeta at 2
x64_encode_shard enc3 := ds3 from shippedAriscaMeta at 3
x64_encode_shard enc4 := ds4 from shippedAriscaMeta at 4
x64_encode_shard enc5 := ds5 from shippedAriscaMeta at 5
x64_encode_shard enc6 := ds6 from shippedAriscaMeta at 6
x64_encode_shard enc7 := ds7 from shippedAriscaMeta at 7
x64_encode_shard enc8 := ds8 from shippedAriscaMeta at 8
x64_encode_shard enc9 := ds9 from shippedAriscaMeta at 9
x64_encode_shard enc10 := ds10 from shippedAriscaMeta at 10
x64_encode_shard enc11 := ds11 from shippedAriscaMeta at 11
x64_encode_shard enc12 := ds12 from shippedAriscaMeta at 12
x64_encode_shard enc13 := ds13 from shippedAriscaMeta at 13
x64_encode_shard enc14 := ds14 from shippedAriscaMeta at 14
x64_encode_shard enc15 := ds15 from shippedAriscaMeta at 15
x64_encode_shard enc16 := ds16 from shippedAriscaMeta at 16
x64_encode_shard enc17 := ds17 from shippedAriscaMeta at 17
x64_encode_shard enc18 := ds18 from shippedAriscaMeta at 18

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
