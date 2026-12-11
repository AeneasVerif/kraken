/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Build.GuestWmWasmS01
public import LeanQbe.T.Examples.Native.AriscaWasmCallees.Base
import LeanQbe.T.FlatLemmas

/-! # Sharded `guestWm` Callee Table S01 (`wf_36..wf_68`) -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Native.AriscaWasmCallees.S01

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Native.AriscaWasmCallees

/-- Deduplicated direct `.call` target lists for `GuestWmWasmS01.funcsS01`. -/
@[expose] public def calleesS01 : List (List Nat) :=
  [ [], [292, 49, 50, 289], [303, 292, 43, 44, 289], [292, 289], [292, 289], [], [46, 47],
    [45], [], [], [], [303], [52, 292, 45, 51, 53, 54, 55], [292, 43, 58, 59], [60],
    [303, 289, 292], [], [56], [57], [303], [303], [292, 289], [303], [303, 289, 292],
    [289, 292, 46, 303], [64, 289, 292, 303], [303], [2, 65, 66], [], [2, 303], [2], [289],
    [] ]

/-- Kernel-checked boolean callee check for shard `S01`. -/
public theorem shardCalleesS01 :
    checkFuncsCallees GuestWmWasmS01.funcsS01 calleesS01 = true := by
  t_kernel_rfl

end LeanQbe.T.Examples.Native.AriscaWasmCallees.S01
