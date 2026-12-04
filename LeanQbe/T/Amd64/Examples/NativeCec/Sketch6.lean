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
# Pass-1 Sketch Shard 6/8 for Amd64 `NativeCec`
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCec

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_sketch_shard sk42 := ds42
x64_sketch_shard sk43 := ds43
x64_sketch_shard sk44 := ds44
x64_sketch_shard sk45 := ds45
x64_sketch_shard sk46 := ds46
x64_sketch_shard sk47 := ds47

end LeanQbe.T.Amd64.Examples.NativeCec
