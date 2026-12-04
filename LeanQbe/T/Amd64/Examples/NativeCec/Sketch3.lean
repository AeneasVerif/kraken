/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCec.Chunks

/-!
# Pass-1 Sketch Shard 3/8 for Amd64 `NativeCec`
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCec

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_sketch_shard sk21 := ds21
x64_sketch_shard sk22 := ds22
x64_sketch_shard sk23 := ds23
x64_sketch_shard sk24 := ds24
x64_sketch_shard sk25 := ds25
x64_sketch_shard sk26 := ds26
x64_sketch_shard sk27 := ds27

end LeanQbe.T.Amd64.Examples.NativeCec
