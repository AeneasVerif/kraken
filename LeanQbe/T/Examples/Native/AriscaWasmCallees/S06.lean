/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Build.GuestWmWasmS06
public import LeanQbe.T.Examples.Native.AriscaWasmCallees.Base
import LeanQbe.T.FlatLemmas

/-! # Sharded `guestWm` Callee Table S06 (`wf_205..wf_238`) -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Native.AriscaWasmCallees.S06

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Native.AriscaWasmCallees

/-- Deduplicated direct `.call` target lists for `GuestWmWasmS06.funcsS06`. -/
@[expose] public def calleesS06 : List (List Nat) :=
  [ [68, 303], [303], [303, 52, 209, 289, 292], [194, 292, 213, 214, 215], [210],
    [303, 292, 211], [303, 212], [], [194, 217, 218, 221, 222],
    [292, 219, 81, 182, 194, 203], [292, 121, 182, 203, 219, 220, 303], [221, 222], [],
    [292, 194], [292], [292, 289], [303, 223, 224], [292, 218, 225, 226, 227, 228],
    [218, 229, 230, 231], [292, 194], [292, 198, 253], [218, 255, 292, 228, 254, 256],
    [223, 224], [292, 189, 219], [232], [292, 81, 194, 233, 289], [218, 234], [289],
    [235, 236], [], [237, 238, 289, 292, 303], [239, 240], [98, 241, 292, 303],
    [242, 303, 99, 292] ]

/-- Kernel-checked boolean callee check for shard `S06`. -/
public theorem shardCalleesS06 :
    checkFuncsCallees GuestWmWasmS06.funcsS06 calleesS06 = true := by
  t_kernel_rfl

end LeanQbe.T.Examples.Native.AriscaWasmCallees.S06
