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
# Pass-1 Sketch Shard 4/8 for Amd64 `NativeCec`
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCec

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_sketch_shard sk28 := ds28
x64_sketch_shard sk29 := ds29
x64_sketch_shard sk30 := ds30
x64_sketch_shard sk31 := ds31
x64_sketch_shard sk32 := ds32
x64_sketch_shard sk33 := ds33
x64_sketch_shard sk34 := ds34

end LeanQbe.T.Amd64.Examples.NativeCec
