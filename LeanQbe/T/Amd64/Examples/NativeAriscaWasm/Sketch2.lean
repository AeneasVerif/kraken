/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG0
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG0

/-! # Pass-1 Sketch Shard 2/19 for Amd64 `NativeAriscaWasm` -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_sketch_shard sk18 := ds18
x64_sketch_shard sk19 := ds19
x64_sketch_shard sk20 := ds20
x64_sketch_shard sk21 := ds21
x64_sketch_shard sk22 := ds22
x64_sketch_shard sk23 := ds23
x64_sketch_shard sk24 := ds24
x64_sketch_shard sk25 := ds25
x64_sketch_shard sk26 := ds26

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
