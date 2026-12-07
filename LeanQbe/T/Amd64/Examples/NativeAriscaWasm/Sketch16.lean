/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG3
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.ChunksG3

/-! # Pass-1 Sketch Shard 16/19 for Amd64 `NativeAriscaWasm` -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_sketch_shard sk128 := ds128
x64_sketch_shard sk129 := ds129
x64_sketch_shard sk130 := ds130
x64_sketch_shard sk131 := ds131
x64_sketch_shard sk132 := ds132
x64_sketch_shard sk133 := ds133
x64_sketch_shard sk134 := ds134
x64_sketch_shard sk135 := ds135
x64_sketch_shard sk136 := ds136

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
