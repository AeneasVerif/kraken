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

/-! # Pass-1 Sketch Shard 1/19 for Amd64 `NativeAriscaWasm` -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_sketch_shard sk9 := ds9
x64_sketch_shard sk10 := ds10
x64_sketch_shard sk11 := ds11
x64_sketch_shard sk12 := ds12
x64_sketch_shard sk13 := ds13
x64_sketch_shard sk14 := ds14
x64_sketch_shard sk15 := ds15
x64_sketch_shard sk16 := ds16
x64_sketch_shard sk17 := ds17

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
