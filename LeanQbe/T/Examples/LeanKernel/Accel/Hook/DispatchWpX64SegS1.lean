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
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.Program
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpX64Bounds
meta import Lean
meta import LeanQbe.T.MainSplice
meta import LeanQbe.T.MainCertSegElab
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.Program
meta import LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpX64Bounds

/-! # SysV x86-64 `lkWpHookUnit` Shard S1 (`coreVm` `[12, 15)`) -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpX64

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.LeanKernel.Accel.CoreVM

public section

open scoped LeanQbe.T in
seg_cert! lkWpHookX64SegS1
  x64Target x64Layout x64LegalTarget x64LabelClean
  (coreVm_module.fns.drop 12) (hints := live)
  (ext := (lkWpHookX64AllExt.take 12).reverse) (chunkSize := 1) (pruneExt := true)

end

end LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpX64
