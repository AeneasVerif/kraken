/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FlatLemmas
public import LeanQbe.T.MainSplice
public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertSegApi
import LeanQbe.T.MainCertSegElab
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.EnvPinned
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpA64Bounds
meta import Lean
meta import LeanQbe.T.MainSplice
meta import LeanQbe.T.MainCertSegElab
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Examples.LeanKernel.Accel.Hook.EnvPinned
meta import LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpA64Bounds

/-! # AAPCS64 AArch64 `lkWpHookUnit` Shard S3 (`EnvCore`, `11` fns) -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpA64

open LeanQbe.T LeanQbe.T.Arm64
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.EnvPinned

public section

open scoped LeanQbe.T in
seg_cert! lkWpHookA64SegS3
  armTarget armLayout armLegalTarget armLabelClean
  lkHookEnvCore_fns (hints := live)
  (ext := (lkWpHookA64AllExt.take 29).reverse) (chunkSize := 1) (pruneExt := true)

end

end LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpA64
