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
meta import Lean
meta import LeanQbe.T.MainSplice
meta import LeanQbe.T.MainCertSegElab
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.Program

/-! # SysV x86-64 `lkWpHookUnit` Shard S0 (`coreVm` `[0, 12)`) -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpX64

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.LeanKernel.Accel.CoreVM

public section

open scoped LeanQbe.T in
seg_cert! lkWpHookX64SegS0
  x64Target x64Layout x64LegalTarget x64LabelClean
  (coreVm_module.fns.take 12) (hints := live) (ext := []) (chunkSize := 1) (pruneExt := true)

end

end LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpX64
