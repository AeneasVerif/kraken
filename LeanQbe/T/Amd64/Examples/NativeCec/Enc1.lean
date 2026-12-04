/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
public import LeanQbe.T.Amd64.Examples.NativeCec.Meta
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Amd64.Examples.NativeCec.Meta

/-!
# Pass-2 Encode Shard 1/16 for Amd64 `NativeCec`
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCec

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_encode_shard enc4 := ds4 from cecMeta at 4
x64_encode_shard enc5 := ds5 from cecMeta at 5
x64_encode_shard enc6 := ds6 from cecMeta at 6
x64_encode_shard enc7 := ds7 from cecMeta at 7

end LeanQbe.T.Amd64.Examples.NativeCec
