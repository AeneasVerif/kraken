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
public import LeanQbe.T.Native.Std3Guard
public import LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64.EmitC0Bridge
meta import Lean
meta import LeanQbe.T.MainSplice
meta import LeanQbe.T.MainCertSegElab
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64.EmitC0Bridge

/-!
# Staged SysV x86-64 `LinkedCert` for `jitWpX64EmitUnit` (`JitWpX64.EmitC0X64SegCert`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Amd64

public section

open scoped LeanQbe.T in
linked_seg_cert! jitWpX64EmitX64SegCert
  x64Target x64Layout x64LegalTarget x64LabelClean
  jitWpX64EmitUnit.mod (hints := live) (chunkSize := 1) (staged := true)

end

end LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64
