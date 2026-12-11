/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Build.GuestWmWasmS02
public import LeanQbe.T.Examples.Native.AriscaWasmCallees.Base
import LeanQbe.T.FlatLemmas

/-! # Sharded `guestWm` Callee Table S02 (`wf_69..wf_106`) -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Native.AriscaWasmCallees.S02

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Native.AriscaWasmCallees

/-- Deduplicated direct `.call` target lists for `GuestWmWasmS02.funcsS02`. -/
@[expose] public def calleesS02 : List (List Nat) :=
  [ [303], [303], [289, 303, 292], [73, 74, 292], [79, 292], [75, 73, 292], [], [68, 70],
    [292, 78, 69, 74, 79], [79], [292, 289], [74, 78, 292], [], [83, 84, 292, 303],
    [292, 289], [85, 86, 292], [101, 102, 292, 303], [83, 100, 103, 292, 303], [292, 84],
    [289, 292, 89, 90], [289, 292], [289, 292], [289, 292], [], [91, 94], [292, 289],
    [292, 92], [91, 97], [94], [], [], [289, 292], [], [95, 292], [93, 104, 292, 303],
    [303], [292, 289], [71, 107, 292] ]

/-- Kernel-checked boolean callee check for shard `S02`. -/
public theorem shardCalleesS02 :
    checkFuncsCallees GuestWmWasmS02.funcsS02 calleesS02 = true := by
  t_kernel_rfl

end LeanQbe.T.Examples.Native.AriscaWasmCallees.S02
