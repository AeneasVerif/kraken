/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG2
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG2

/-! # Pass-1 Sketch Shard 10/19 for Amd64 `NativeAriscaWasm` -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_sketch_shard sk80 := ds80
x64_sketch_shard sk81 := ds81
x64_sketch_shard sk82 := ds82
x64_sketch_shard sk83 := ds83
x64_sketch_shard sk84 := ds84
x64_sketch_shard sk85 := ds85
x64_sketch_shard sk86 := ds86
x64_sketch_shard sk87 := ds87
x64_sketch_shard sk88 := ds88

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
