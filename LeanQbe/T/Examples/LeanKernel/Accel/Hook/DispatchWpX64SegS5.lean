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
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGate
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWp
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpX64Bounds
meta import Lean
meta import LeanQbe.T.MainSplice
meta import LeanQbe.T.MainCertSegElab
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGate
meta import LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWp
meta import LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpX64Bounds

/-! # SysV x86-64 `lkWpHookUnit` Shard S5 (`ProofGate + DispatchWp`, `17` fns) -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpX64

open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGate
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWp

public section

open scoped LeanQbe.T in
seg_cert! lkWpHookX64SegS5
  x64Target x64Layout x64LegalTarget x64LabelClean
  (lkHookProofGate_fns ++ lkHookDispatchWp_fns) (hints := live)
  (ext := (lkWpHookX64AllExt.take 54).reverse) (chunkSize := 1) (pruneExt := true)

end

end LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpX64
