/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FlatLemmas
public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpCert
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpA64SegS0
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpA64SegS1
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpA64SegS2
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpA64SegS3
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpA64SegS4
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpA64SegS5

/-!
# Assembled AAPCS64 AArch64 `LinkedCert` for `lkWpHookUnit` (`Hook.DispatchWpA64SegCert`)

Combines the `6` parallel shards `lkWpHookA64SegS0..S5` (`71` functions, `0` externs, `0` exits,
`maxBound = 2048`, `0` Amd64 imports) via `LinkedCert.ofSegs`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpA64

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpCert

public section

@[expose] noncomputable def lkWpHookA64AllSegs :
    List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [ lkWpHookA64SegS0, lkWpHookA64SegS1, lkWpHookA64SegS2,
    lkWpHookA64SegS3, lkWpHookA64SegS4, lkWpHookA64SegS5 ]

theorem lkWpHookA64_allSegs_fns_eq :
    lkWpHookUnit.mod.fns = SegChunks.allFns lkWpHookA64AllSegs := by
  t_kernel_rfl

theorem lkWpHookA64_link :
    checkLinkList armLayout [] (SegChunks.allChunks lkWpHookA64AllSegs) = true := by
  t_kernel_rfl

/-- Closed AAPCS64 AArch64 `LinkedCert` for all `71` functions of `lkWpHookUnit`. -/
@[expose] noncomputable def lkWpHookA64SegCert :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean
      lkWpHookUnit.mod [] [] 0 2048 :=
  LinkedCert.ofSegs lkWpHookA64AllSegs lkWpHookA64_allSegs_fns_eq lkWpHookA64_link

end

end LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpA64
