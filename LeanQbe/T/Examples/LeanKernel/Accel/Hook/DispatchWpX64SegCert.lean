/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FlatLemmas
public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpCert
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpX64SegS0
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpX64SegS1
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpX64SegS2
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpX64SegS3
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpX64SegS4
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpX64SegS5

/-!
# Assembled SysV x86-64 `LinkedCert` for `lkWpHookUnit` (`Hook.DispatchWpX64SegCert`)

Combines the `6` parallel shards `lkWpHookX64SegS0..S5` (`71` functions, `0` externs, `0` exits,
`maxBound = 1024`, `0` Arm64 imports) via `LinkedCert.ofSegs`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpX64

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpCert

public section

@[expose] noncomputable def lkWpHookX64AllSegs :
    List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [ lkWpHookX64SegS0, lkWpHookX64SegS1, lkWpHookX64SegS2,
    lkWpHookX64SegS3, lkWpHookX64SegS4, lkWpHookX64SegS5 ]

theorem lkWpHookX64_allSegs_fns_eq :
    lkWpHookUnit.mod.fns = SegChunks.allFns lkWpHookX64AllSegs := by
  t_kernel_rfl

theorem lkWpHookX64_link :
    checkLinkList x64Layout [] (SegChunks.allChunks lkWpHookX64AllSegs) = true := by
  t_kernel_rfl

/-- Closed SysV x86-64 `LinkedCert` for all `71` functions of `lkWpHookUnit`. -/
@[expose] noncomputable def lkWpHookX64SegCert :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      lkWpHookUnit.mod [] [] 0 2048 :=
  LinkedCert.ofSegs lkWpHookX64AllSegs lkWpHookX64_allSegs_fns_eq lkWpHookX64_link

end

end LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpX64
