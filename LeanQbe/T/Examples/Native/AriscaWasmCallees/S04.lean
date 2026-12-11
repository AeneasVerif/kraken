/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Build.GuestWmWasmS04
public import LeanQbe.T.Examples.Native.AriscaWasmCallees.Base
import LeanQbe.T.FlatLemmas

/-! # Sharded `guestWm` Callee Table S04 (`wf_139..wf_170`) -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Native.AriscaWasmCallees.S04

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Native.AriscaWasmCallees

/-- Deduplicated direct `.call` target lists for `GuestWmWasmS04.funcsS04`. -/
@[expose] public def calleesS04 : List (List Nat) :=
  [ [130, 132, 133, 303], [292, 289, 138, 139], [292, 142, 303], [292, 289],
    [303, 289, 292], [292, 141, 143, 160, 289], [292, 303], [124, 303],
    [292, 303, 127, 140, 144, 145, 146, 289], [], [122], [122, 148, 149], [152, 153, 154],
    [134, 303], [134, 155, 303], [156, 155, 303], [303, 292, 158, 159], [], [158, 159],
    [303], [156, 303], [303], [162], [292, 123, 163, 164, 165, 166, 167, 168, 297, 303],
    [292, 72, 169, 170], [4, 168, 171, 172, 173, 289], [167, 174, 175], [304, 176],
    [292, 168], [292], [177, 297], [67, 297, 78, 177, 292] ]

/-- Kernel-checked boolean callee check for shard `S04`. -/
public theorem shardCalleesS04 :
    checkFuncsCallees GuestWmWasmS04.funcsS04 calleesS04 = true := by
  t_kernel_rfl

end LeanQbe.T.Examples.Native.AriscaWasmCallees.S04
