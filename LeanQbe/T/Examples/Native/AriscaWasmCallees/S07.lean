/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Build.GuestWmWasmS07
public import LeanQbe.T.Examples.Native.AriscaWasmCallees.Base
import LeanQbe.T.FlatLemmas

/-! # Sharded `guestWm` Callee Table S07 (`wf_239..wf_271`) -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Native.AriscaWasmCallees.S07

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Native.AriscaWasmCallees

/-- Deduplicated direct `.call` target lists for `GuestWmWasmS07.funcsS07`. -/
@[expose] public def calleesS07 : List (List Nat) :=
  [ [98, 241, 243], [239, 292, 244, 245], [303], [], [292, 76, 246, 98], [98, 250],
    [219, 194, 241, 251], [292, 303, 76, 120, 247, 248, 249], [77, 80, 186], [292],
    [111, 112, 303], [292, 110, 76, 247, 252], [303], [303, 88, 120, 249, 289, 292],
    [52, 203, 289, 292], [292, 303, 289], [81, 88, 194, 223, 224], [259, 289, 292, 303],
    [68, 303, 70, 289, 292], [289, 292, 303], [303, 292], [167, 174, 175, 264],
    [292, 82, 186, 265, 289], [292, 81, 194, 266, 289], [292, 147, 218, 228],
    [167, 174, 175], [268, 254, 256, 267], [235, 270, 271], [292, 269, 303, 289], [289],
    [303], [], [272, 273] ]

/-- Kernel-checked boolean callee check for shard `S07`. -/
public theorem shardCalleesS07 :
    checkFuncsCallees GuestWmWasmS07.funcsS07 calleesS07 = true := by
  t_kernel_rfl

end LeanQbe.T.Examples.Native.AriscaWasmCallees.S07
