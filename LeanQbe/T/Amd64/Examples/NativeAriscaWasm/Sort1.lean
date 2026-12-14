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

/-! # Sorted-Label Shard 1/2 for X64 `NativeAriscaWasm` (`sort6..sort11`) -/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm

open LeanQbe.T.Amd64.AsmV2.ImageCheck

x64_sorted_shard sort6 := shippedAriscaMeta at 6 of 12
x64_sorted_shard sort7 := shippedAriscaMeta at 7 of 12
x64_sorted_shard sort8 := shippedAriscaMeta at 8 of 12
x64_sorted_shard sort9 := shippedAriscaMeta at 9 of 12
x64_sorted_shard sort10 := shippedAriscaMeta at 10 of 12
x64_sorted_shard sort11 := shippedAriscaMeta at 11 of 12

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm
