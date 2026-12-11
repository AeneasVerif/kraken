/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Build.GuestWmWasmS08
public import LeanQbe.T.Examples.Native.AriscaWasmCallees.Base
import LeanQbe.T.FlatLemmas

/-! # Sharded `guestWm` Callee Table S08 (`wf_272..wf_309`) -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Native.AriscaWasmCallees.S08

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Native.AriscaWasmCallees

/-- Deduplicated direct `.call` target lists for `GuestWmWasmS08.funcsS08`. -/
@[expose] public def calleesS08 : List (List Nat) :=
  [ [194, 219, 81, 98, 213, 241, 243, 246, 251, 292], [272, 292, 245, 274], [98, 250, 275],
    [292, 303, 194, 213, 219, 249, 276, 277, 289], [292, 76, 88, 120, 247, 248],
    [251, 303], [279, 280, 281, 292, 297], [289], [], [297], [284, 123, 278, 283], [],
    [292, 285, 304], [292, 7, 5, 16, 19, 161, 287, 288], [287, 288], [289], [289],
    [290, 291], [291, 302], [302], [293], [], [290, 291], [293], [], [], [294], [294, 295],
    [], [291, 293, 300], [], [294, 295, 298, 299, 301], [302], [0],
    [309, 302, 307, 308, 0, 282, 296], [293, 303], [293, 303], [293] ]

/-- Kernel-checked boolean callee check for shard `S08`. -/
public theorem shardCalleesS08 :
    checkFuncsCallees GuestWmWasmS08.funcsS08 calleesS08 = true := by
  t_kernel_rfl

end LeanQbe.T.Examples.Native.AriscaWasmCallees.S08
