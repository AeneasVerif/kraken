/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG1
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG1

/-! # Pass-1 Sketch Shard 8/19 for Amd64 `NativeAriscaWasm` -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_sketch_shard sk64 := ds64
x64_sketch_shard sk65 := ds65
x64_sketch_shard sk66 := ds66
x64_sketch_shard sk67 := ds67
x64_sketch_shard sk68 := ds68
x64_sketch_shard sk69 := ds69
x64_sketch_shard sk70 := ds70

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
