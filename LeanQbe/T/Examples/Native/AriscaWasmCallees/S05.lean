/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Build.GuestWmWasmS05
public import LeanQbe.T.Examples.Native.AriscaWasmCallees.Base
import LeanQbe.T.FlatLemmas

/-! # Sharded `guestWm` Callee Table S05 (`wf_171..wf_204`) -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Native.AriscaWasmCallees.S05

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Native.AriscaWasmCallees

/-- Deduplicated direct `.call` target lists for `GuestWmWasmS05.funcsS05`. -/
@[expose] public def calleesS05 : List (List Nat) :=
  [ [292, 178, 303, 289], [179, 289], [292], [292, 289, 167, 168, 186, 187, 188],
    [292, 167, 173, 189, 190], [218, 167, 260, 261, 262, 263], [78, 292], [303, 289, 292],
    [292, 181, 182, 180], [183, 184, 185], [292, 78, 67, 72, 79], [292], [68], [], [184],
    [289, 292], [292, 81, 191, 192, 193, 194, 195], [196, 197, 198], [292], [],
    [292, 57, 289, 199, 200], [289], [201], [292], [292], [203], [303, 292, 289, 76],
    [257, 258], [289, 292, 303], [303, 289, 292], [292, 203, 303, 182, 202, 204],
    [289, 205, 206, 207], [303, 70], [292, 87, 186, 208] ]

/-- Kernel-checked boolean callee check for shard `S05`. -/
public theorem shardCalleesS05 :
    checkFuncsCallees GuestWmWasmS05.funcsS05 calleesS05 = true := by
  t_kernel_rfl

end LeanQbe.T.Examples.Native.AriscaWasmCallees.S05
