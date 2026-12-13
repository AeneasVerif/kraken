/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FlatLemmas
public import LeanQbe.T.MainSplice
public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Arm64.AsmV2.ImageCheck
public import LeanQbe.T.Arm64.Native.Realize
import LeanQbe.T.Arm64.Native.RealizeElab
import LeanQbe.T.Native.Std3Guard
public import LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64.EmitC0Cert
public import LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64.EmitC0A64SegCert
meta import Lean
meta import LeanQbe.T.MainSplice
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbe.T.Arm64.Native.RealizeElab
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64.EmitC0Cert
meta import LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64.EmitC0A64SegCert

/-!
# Closed Host-Free AAPCS64 AArch64 `qbe_realize` Artifact (`JitWpA64.EmitC0A64Real`)

Assembles the sharded AAPCS64 AArch64 `ImageLit` (`jitWpA64EmitA64Img`) and closed
`Realization Arm64.Native.byteSem jitWpA64EmitUnit` (`jitWpA64EmitA64Real`) from cached
`jitWpA64EmitA64SegCert` (`0` Amd64 imports, `<= std3` guarded directly via `#assert_std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Arm64 LeanQbe.T.Arm64.Native
open LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.ImageCheck

public section

qbe_realize jitWpA64EmitUnit exports ["jitwpa64_emit"] (name := jitWpA64EmitA64)
  (cert := jitWpA64EmitA64SegCert) (imageShards := 6)

end

#assert_std3 jitWpA64EmitA64Real

end LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64
