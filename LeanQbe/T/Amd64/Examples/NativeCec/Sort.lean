/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public import LeanQbe.T.Amd64.Examples.NativeCec.Meta
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCec.Meta

/-!
# Sorted-Label Shards (`sort0..sort3`) for X64 `NativeCec`
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCec

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_sorted_shard sort0 := cecMeta at 0 of 4
x64_sorted_shard sort1 := cecMeta at 1 of 4
x64_sorted_shard sort2 := cecMeta at 2 of 4
x64_sorted_shard sort3 := cecMeta at 3 of 4

end LeanQbe.T.Amd64.Examples.NativeCec
