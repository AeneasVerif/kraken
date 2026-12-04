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
# Pass-1 Sketch Shard 2/8 for Amd64 `NativeCec`
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCec

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_sketch_shard sk14 := ds14
x64_sketch_shard sk15 := ds15
x64_sketch_shard sk16 := ds16
x64_sketch_shard sk17 := ds17
x64_sketch_shard sk18 := ds18
x64_sketch_shard sk19 := ds19
x64_sketch_shard sk20 := ds20

end LeanQbe.T.Amd64.Examples.NativeCec
