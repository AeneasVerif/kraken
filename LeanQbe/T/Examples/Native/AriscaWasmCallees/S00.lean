/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Build.GuestWmWasmS00
public import LeanQbe.T.Examples.Native.AriscaWasmCallees.Base
import LeanQbe.T.FlatLemmas

/-! # Sharded `guestWm` Callee Table S00 (`wf_0..wf_35`) -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Native.AriscaWasmCallees.S00

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Native.AriscaWasmCallees

/-- Deduplicated direct `.call` target lists for `GuestWmWasmS00.funcsS00`. -/
@[expose] public def calleesS00 : List (List Nat) :=
  [ [], [303], [303, 3], [303], [289, 303, 292], [303, 2, 1, 6, 289, 292], [303],
    [303, 2, 289, 292], [289], [303, 292, 10, 11, 289], [13, 12, 14], [303], [22], [],
    [23], [292, 289, 8, 9, 303], [292, 18, 17, 19], [289], [20, 21, 17], [292],
    [292, 289, 4, 15, 24, 25, 26], [292, 289, 27, 28], [303], [], [292, 30, 31, 29],
    [292, 36, 32, 33, 34, 35, 37], [292, 289, 303, 28], [292, 15, 38, 289, 303],
    [292, 303, 289, 1, 61, 62, 63], [292, 38, 39, 40, 289], [41, 303], [42],
    [292, 48, 289], [289], [303, 289, 292], [303] ]

/-- Kernel-checked boolean callee check for shard `S00`. -/
public theorem shardCalleesS00 :
    checkFuncsCallees GuestWmWasmS00.funcsS00 calleesS00 = true := by
  t_kernel_rfl

end LeanQbe.T.Examples.Native.AriscaWasmCallees.S00
