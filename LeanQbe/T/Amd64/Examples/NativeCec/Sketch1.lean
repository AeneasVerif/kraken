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
# Pass-1 Sketch Shard 1/8 for Amd64 `NativeCec`
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCec

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_sketch_shard sk7 := ds7
x64_sketch_shard sk8 := ds8
x64_sketch_shard sk9 := ds9
x64_sketch_shard sk10 := ds10
x64_sketch_shard sk11 := ds11
x64_sketch_shard sk12 := ds12
x64_sketch_shard sk13 := ds13

end LeanQbe.T.Amd64.Examples.NativeCec
