/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Bitblast.Build.Flat
public import LeanQbeTest.T.BitblastCertCommon
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Bitblast.Build.Flat
meta import LeanQbeTest.T.BitblastCertCommon
meta import LeanQbe.T.MainHints

/-!
# Bitblast AAPCS64 Arm64 Certificate Slice 0/6 (`[0, 11)`)

Kernel-checked native `(flat := true)` certificate (`bitblastCertArm64S0`) for functions `[0, 11)`
of `bitblastFlatMod` on `armTarget` against `kissatStubArm64Cert.exportedExt`, exporting
`bitblastCertArm64S0.exportedExt` for Slice 1.
-/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.BitblastCertArm64S0

open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Bitblast.Build
open LeanQbeTest.T.BitblastCertCommon

open scoped LeanQbe.T in
linked_seg_cert! kissatStubArm64Cert
  armTarget armLayout armLegalTarget armLabelClean
  kissatUnsatStubMod (hints := live) (chunkSize := 1) (maxDirs := 256) (compileExt := true)

/-- Slice 0 sub-module (`[0, 11)`, `11` functions). -/
@[expose] noncomputable def bitblastSlice0ModArm64 : Module :=
  { fns := bitblastFlatMod.fns.take 11 }

open scoped LeanQbe.T in
linked_seg_cert! bitblastCertArm64S0
  armTarget armLayout armLegalTarget armLabelClean
  bitblastSlice0ModArm64 (hints := live) (ext := kissatStubArm64Cert.exportedExt)
  (chunkSize := 4) (maxDirs := 2500) (compileExt := true)

end LeanQbeTest.T.BitblastCertArm64S0
