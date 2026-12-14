/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.Meta

/-! # Sorted-Label Shard 0/2 for X64 `NativeAriscaWasm` (`sort0..sort5`) -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_sorted_shard sort0 := shippedAriscaMeta at 0 of 12
x64_sorted_shard sort1 := shippedAriscaMeta at 1 of 12
x64_sorted_shard sort2 := shippedAriscaMeta at 2 of 12
x64_sorted_shard sort3 := shippedAriscaMeta at 3 of 12
x64_sorted_shard sort4 := shippedAriscaMeta at 4 of 12
x64_sorted_shard sort5 := shippedAriscaMeta at 5 of 12

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
