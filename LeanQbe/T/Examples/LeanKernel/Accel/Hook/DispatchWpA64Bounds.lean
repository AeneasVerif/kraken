/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWp

/-!
# AAPCS64 AArch64 Callee Stack-Bound Table for Sharded `lkWpHookUnit` (`Hook.DispatchWpA64Bounds`)

Exact per-function AAPCS64 AArch64 stack bounds (`<= 752` B) for all `71` functions of
`lkWpHookMod`, enabling parallel zero-dependency compilation of `DispatchWpA64SegS0..S5`
(`0` Amd64 imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpA64

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWp

public section

@[expose] def lkWpHookA64BoundList : List Nat :=
  [ 0, 0, 0, 0, 0, 0, 0, 0, 48, 48, 144, 0, 272, 336, 464,
    0, 0, 0, 16, 0, 0, 0, 16, 48, 48, 32, 0, 48, 96,
    16, 80, 128, 176, 32, 48, 224, 288, 80, 352, 480,
    176, 32, 160, 192, 240, 288, 528, 544, 608, 672,
    32, 224, 720, 752,
    48, 80, 80, 96, 112, 176, 224, 272, 288, 336, 64, 128, 336, 464,
    112, 208, 720 ]

@[expose] def lkWpHookA64AllExt : List (SigEntry × Nat) :=
  (lkWpHookMod.fns.zip lkWpHookA64BoundList).map fun (f, b) =>
    ((f.name, armLegalTarget.legalSig f.as, armLegalTarget.legalSig f.rs), b)

end

end LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpA64
