/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FlatLemmas
public import LeanQbe.T.MainSplice
public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Amd64.Native.Realize
import LeanQbe.T.Amd64.Native.RealizeElab
public import LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64.EmitC0Bridge
public import LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64.EmitC0X64SegCert
meta import Lean
meta import LeanQbe.T.MainSplice
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Amd64.AsmV2.NativeBridge
meta import LeanQbe.T.Amd64.Native.RealizeElab
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64.EmitC0Bridge
meta import LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64.EmitC0X64SegCert

/-!
# Closed Host-Free SysV x86-64 `qbe_realize` Artifact (`JitWpX64.EmitC0X64Real`)

Assembles the sharded SysV x86-64 `CodeImage` (`jitWpX64EmitX64Img`) and closed
`Realization Amd64.Native.byteSem jitWpX64EmitUnit` (`jitWpX64EmitX64Real`) from cached
`jitWpX64EmitX64SegCert` (`0` Arm64 imports, `<= std3` audited via `EmitC0Cert`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck

public section

qbe_realize jitWpX64EmitUnit exports ["jitwpx64_emit"] (name := jitWpX64EmitX64)
  (cert := jitWpX64EmitX64SegCert) (imageShards := 6)

end

end LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64
