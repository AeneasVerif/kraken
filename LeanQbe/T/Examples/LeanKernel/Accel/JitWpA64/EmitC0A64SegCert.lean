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
public import LeanQbe.T.Native.Std3Guard
public import LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64.EmitC0Cert
meta import Lean
meta import LeanQbe.T.MainSplice
meta import LeanQbe.T.MainCertSegElab
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64.EmitC0Cert

/-!
# Staged AAPCS64 AArch64 `LinkedCert` for `jitWpA64EmitUnit` (`JitWpA64.EmitC0A64SegCert`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Arm64

public section

open scoped LeanQbe.T in
linked_seg_cert! jitWpA64EmitA64SegCert
  armTarget armLayout armLegalTarget armLabelClean
  jitWpA64EmitUnit.mod (hints := live) (chunkSize := 1) (pruneExt := true)

end

end LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64
