/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Build.GuestWmWasmS03
public import LeanQbe.T.Examples.Native.AriscaWasmCallees.Base
import LeanQbe.T.FlatLemmas

/-! # Sharded `guestWm` Callee Table S03 (`wf_107..wf_138`) -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Native.AriscaWasmCallees.S03

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Native.AriscaWasmCallees

/-- Deduplicated direct `.call` target lists for `GuestWmWasmS03.funcsS03`. -/
@[expose] public def calleesS03 : List (List Nat) :=
  [ [108], [292, 289], [], [292, 105, 106, 108, 109], [69, 292], [292, 113, 69, 114, 289],
    [292, 289], [84, 292], [292, 91, 100], [71, 84, 292], [101, 102, 118, 119, 292, 303],
    [292, 289], [118], [292, 96, 95, 115, 116, 117], [74, 78, 79, 289, 292], [],
    [303, 292, 289, 124], [303], [289], [289], [125, 126, 128, 292], [303, 129, 289],
    [303], [303], [303, 130, 132, 133], [134], [136, 289, 135], [], [148, 149],
    [150, 151, 292], [303], [131, 137] ]

/-- Kernel-checked boolean callee check for shard `S03`. -/
public theorem shardCalleesS03 :
    checkFuncsCallees GuestWmWasmS03.funcsS03 calleesS03 = true := by
  t_kernel_rfl

end LeanQbe.T.Examples.Native.AriscaWasmCallees.S03
